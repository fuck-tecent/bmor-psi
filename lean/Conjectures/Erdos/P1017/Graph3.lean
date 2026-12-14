import Conjectures.Erdos.P1017.Graph2
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.
-- Graphon portions copyright (c) 2026 Cameron Freer. Apache-2.0. Adapted.

-- Regularity
section
open MeasureTheory Set Filter Finset
open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
namespace Graphon
section Energy
variable [IsProbabilityMeasure μ]
noncomputable def defect (W : Graphon α μ) (P : MeasurablePartition α μ) : ℝ :=
  P.parts.sum fun S =>
    P.parts.sum fun T =>
      ∫ p in S ×ˢ T, (W.toAEEqFun p - rectAverage W S T) ^ 2 ∂(μ.prod μ)
theorem defect_nonneg (W : Graphon α μ) (P : MeasurablePartition α μ) :
    0 ≤ defect W P := by
  unfold defect
  apply Finset.sum_nonneg
  intro S _
  apply Finset.sum_nonneg
  intro T _
  apply setIntegral_nonneg_of_ae_restrict
  exact ae_of_all _ (fun _ => sq_nonneg _)
theorem defect_rect_symm (W : Graphon α μ) (S T : Set α)
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    ∫ p in S ×ˢ T, (W.toAEEqFun p - rectAverage W S T) ^ 2 ∂(μ.prod μ) =
    ∫ p in T ×ˢ S, (W.toAEEqFun p - rectAverage W T S) ^ 2 ∂(μ.prod μ) := by
  rw [← setIntegral_prod_swap S T (fun p => (W.toAEEqFun p - rectAverage W S T) ^ 2)]
  rw [rectAverage_symm W S T hS hT]
  apply setIntegral_congr_ae (hT.prod hS)
  filter_upwards [W.symm_ae] with p hp _
  rw [hp]
theorem variance_decomposition_rect (W : Graphon α μ) (S T : Set α)
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hμS : μ S ≠ 0) (hμT : μ T ≠ 0) :
    ∫ p in S ×ˢ T, (W.toAEEqFun p) ^ 2 ∂(μ.prod μ) =
      ∫ p in S ×ˢ T, (W.toAEEqFun p - rectAverage W S T) ^ 2 ∂(μ.prod μ) +
      (rectAverage W S T) ^ 2 * (μ S).toReal * (μ T).toReal := by
  set c := rectAverage W S T with hc_def
  have h_int_eq : ∫ p in S ×ˢ T, W.toAEEqFun p ∂(μ.prod μ) = c * (μ S).toReal * (μ T).toReal := by
    simp only [rectAverage, hμS, hμT, dif_neg, not_false_eq_true] at hc_def
    have hS_pos : 0 < (μ S).toReal := ENNReal.toReal_pos hμS (measure_lt_top μ S).ne
    have hT_pos : 0 < (μ T).toReal := ENNReal.toReal_pos hμT (measure_lt_top μ T).ne
    rw [hc_def]
    field_simp
  have h_meas_rect : MeasurableSet (S ×ˢ T) := hS.prod hT
  have h_measure_rect : ((μ.prod μ) (S ×ˢ T)).toReal = (μ S).toReal * (μ T).toReal := by
    rw [Measure.prod_prod]; simp only [ENNReal.toReal_mul]
  have h_int_W : IntegrableOn (fun p => W.toAEEqFun p) (S ×ˢ T) (μ.prod μ) :=
    (SymmKernel.graphon_integrable W).integrableOn
  have h_int_W_sq : IntegrableOn (fun p => (W.toAEEqFun p) ^ 2) (S ×ˢ T) (μ.prod μ) := by
    apply Measure.integrableOn_of_bounded (measure_lt_top _ _).ne
    · exact (continuous_pow 2).comp_aestronglyMeasurable W.toAEEqFun.aestronglyMeasurable
    · filter_upwards [ae_restrict_of_ae W.ae_mem_Icc] with p hp
      simp only [Real.norm_eq_abs]
      have h1 : 0 ≤ W.toAEEqFun p := hp.1
      have h2 : W.toAEEqFun p ≤ 1 := hp.2
      calc |W.toAEEqFun p ^ 2|
          = W.toAEEqFun p ^ 2 := abs_of_nonneg (sq_nonneg _)
        _ ≤ 1 := by nlinarith
  have h_int_diff_sq : IntegrableOn (fun p => (W.toAEEqFun p - c) ^ 2) (S ×ˢ T) (μ.prod μ) := by
    apply Measure.integrableOn_of_bounded (measure_lt_top _ _).ne
    · have hc_mem := rectAverage_mem_Icc W S T hS hT
      exact (continuous_sub_right c |>.comp_aestronglyMeasurable
        W.toAEEqFun.aestronglyMeasurable |> (continuous_pow 2).comp_aestronglyMeasurable)
    · filter_upwards [ae_restrict_of_ae W.ae_mem_Icc] with p hp
      simp only [Real.norm_eq_abs]
      have h1 : 0 ≤ W.toAEEqFun p := hp.1
      have h2 : W.toAEEqFun p ≤ 1 := hp.2
      have hc_mem := rectAverage_mem_Icc W S T hS hT
      have hc1 : 0 ≤ c := hc_mem.1
      have hc2 : c ≤ 1 := hc_mem.2
      have h_diff_bound : |W.toAEEqFun p - c| ≤ 1 := by
        rw [abs_sub_le_iff]; constructor <;> linarith
      calc |(W.toAEEqFun p - c) ^ 2|
          = (W.toAEEqFun p - c) ^ 2 := abs_of_nonneg (sq_nonneg _)
        _ = |W.toAEEqFun p - c| ^ 2 := by rw [sq_abs]
        _ ≤ 1 ^ 2 := by
            apply sq_le_sq'
            · have : |W.toAEEqFun p - c| ≥ 0 := abs_nonneg _
              linarith
            · exact h_diff_bound
        _ = 1 := one_pow 2
  have h_int_const : IntegrableOn (fun _ => c ^ 2) (S ×ˢ T) (μ.prod μ) :=
    integrableOn_const (measure_lt_top _ _).ne
  have h_int_cW : IntegrableOn (fun p => 2 * c * W.toAEEqFun p) (S ×ˢ T) (μ.prod μ) :=
    h_int_W.const_mul (2 * c)
  have h_expand : ∀ p, (W.toAEEqFun p - c) ^ 2 = (W.toAEEqFun p) ^ 2 - 2 * c * W.toAEEqFun p + c ^ 2 := by
    intro p; ring
  have h_diff_sq_expand : ∫ p in S ×ˢ T, (W.toAEEqFun p - c) ^ 2 ∂(μ.prod μ) =
      ∫ p in S ×ˢ T, (W.toAEEqFun p) ^ 2 ∂(μ.prod μ) -
      2 * c * ∫ p in S ×ˢ T, W.toAEEqFun p ∂(μ.prod μ) +
      c ^ 2 * ((μ.prod μ) (S ×ˢ T)).toReal := by
    have h1 : ∫ p in S ×ˢ T, (W.toAEEqFun p - c) ^ 2 ∂(μ.prod μ) =
        ∫ p in S ×ˢ T, ((W.toAEEqFun p) ^ 2 - 2 * c * W.toAEEqFun p + c ^ 2) ∂(μ.prod μ) := by
      congr 1; funext p; exact h_expand p
    rw [h1]
    have h_step1 : ∫ p in S ×ˢ T, (W.toAEEqFun p ^ 2 - 2 * c * W.toAEEqFun p + c ^ 2) ∂(μ.prod μ) =
        ∫ p in S ×ˢ T, (W.toAEEqFun p ^ 2 - 2 * c * W.toAEEqFun p) ∂(μ.prod μ) +
        ∫ _ in S ×ˢ T, c ^ 2 ∂(μ.prod μ) := by
      have h_eq : (fun p => W.toAEEqFun p ^ 2 - 2 * c * W.toAEEqFun p + c ^ 2) =
          (fun p => W.toAEEqFun p ^ 2 - 2 * c * W.toAEEqFun p) + (fun _ => c ^ 2) := by
        ext p; simp only [Pi.add_apply]
      rw [h_eq]
      exact integral_add (h_int_W_sq.sub h_int_cW) h_int_const
    rw [h_step1]
    have h_step2 : ∫ p in S ×ˢ T, (W.toAEEqFun p ^ 2 - 2 * c * W.toAEEqFun p) ∂(μ.prod μ) =
        ∫ p in S ×ˢ T, W.toAEEqFun p ^ 2 ∂(μ.prod μ) -
        ∫ p in S ×ˢ T, (2 * c * W.toAEEqFun p) ∂(μ.prod μ) := by
      have : (fun p => W.toAEEqFun p ^ 2 - 2 * c * W.toAEEqFun p) =
          (fun p => W.toAEEqFun p ^ 2) - (fun p => 2 * c * W.toAEEqFun p) := by
        funext p; simp only [Pi.sub_apply]
      rw [this]
      exact integral_sub h_int_W_sq h_int_cW
    rw [h_step2]
    rw [integral_const_mul]
    rw [setIntegral_const, smul_eq_mul]
    simp only [Measure.real]
    ring
  rw [h_measure_rect] at h_diff_sq_expand
  rw [h_int_eq] at h_diff_sq_expand
  linarith
theorem l2_norm_eq_energy_add_defect (W : Graphon α μ) (P : MeasurablePartition α μ) :
    ∫ p, (W.toAEEqFun p) ^ 2 ∂(μ.prod μ) = energy W P + defect W P := by
  unfold energy defect
  rw [← Finset.sum_add_distrib]
  conv_rhs =>
    arg 2
    ext S
    rw [← Finset.sum_add_distrib]
  conv_rhs =>
    arg 2
    ext S
    arg 2
    ext T
    rw [add_comm]
  have h_rect : ∀ S ∈ P.parts, ∀ T ∈ P.parts,
      ∫ p in S ×ˢ T, (W.toAEEqFun p - rectAverage W S T) ^ 2 ∂(μ.prod μ) +
      (μ S).toReal * (μ T).toReal * (rectAverage W S T) ^ 2 =
      ∫ p in S ×ˢ T, (W.toAEEqFun p) ^ 2 ∂(μ.prod μ) := by
    intro S hS T hT
    by_cases hμS : μ S = 0
    ·
      have h_prod_zero : (μ.prod μ) (S ×ˢ T) = 0 := by
        rw [Measure.prod_prod, hμS, zero_mul]
      simp only [hμS, ENNReal.toReal_zero, zero_mul]
      rw [setIntegral_measure_zero _ h_prod_zero, setIntegral_measure_zero _ h_prod_zero]
      ring
    · by_cases hμT : μ T = 0
      ·
        have h_prod_zero : (μ.prod μ) (S ×ˢ T) = 0 := by
          rw [Measure.prod_prod, hμT, mul_zero]
        simp only [hμT, ENNReal.toReal_zero, mul_zero]
        rw [setIntegral_measure_zero _ h_prod_zero, setIntegral_measure_zero _ h_prod_zero]
        ring
      ·
        have h_var := variance_decomposition_rect W S T
              (P.measurableSet_part hS) (P.measurableSet_part hT) hμS hμT
        linarith
  have h_sum_eq : ∑ S ∈ P.parts, ∑ T ∈ P.parts,
      (∫ p in S ×ˢ T, (W.toAEEqFun p - rectAverage W S T) ^ 2 ∂(μ.prod μ) +
       (μ S).toReal * (μ T).toReal * (rectAverage W S T) ^ 2) =
      ∑ S ∈ P.parts, ∑ T ∈ P.parts, ∫ p in S ×ˢ T, (W.toAEEqFun p) ^ 2 ∂(μ.prod μ) := by
    apply Finset.sum_congr rfl
    intro S hS
    apply Finset.sum_congr rfl
    intro T hT
    exact h_rect S hS T hT
  rw [h_sum_eq]
  symm
  have h_ae_covers : ∀ᵐ p ∂(μ.prod μ), ∃ S ∈ P.parts, ∃ T ∈ P.parts, p ∈ S ×ˢ T := by
    have h_meas : MeasurableSet {p : α × α | ∃ S ∈ P.parts, ∃ T ∈ P.parts, p ∈ S ×ˢ T} := by
      have h_eq : {p : α × α | ∃ S ∈ P.parts, ∃ T ∈ P.parts, p ∈ S ×ˢ T} =
          ⋃ S ∈ P.parts, ⋃ T ∈ P.parts, S ×ˢ T := by
        ext p
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
      rw [h_eq]
      apply MeasurableSet.biUnion P.parts.countable_toSet
      intro S hS
      apply MeasurableSet.biUnion P.parts.countable_toSet
      intro T hT
      exact (P.measurableSet_part hS).prod (P.measurableSet_part hT)
    rw [Measure.ae_prod_iff_ae_ae h_meas]
    filter_upwards [P.ae_covers] with x hx
    filter_upwards [P.ae_covers] with y hy
    obtain ⟨S, hS_mem, hxS⟩ := hx
    obtain ⟨T, hT_mem, hyT⟩ := hy
    exact ⟨S, hS_mem, T, hT_mem, ⟨hxS, hyT⟩⟩
  let rectUnion := ⋃ S ∈ P.parts, ⋃ T ∈ P.parts, S ×ˢ T
  have h_meas_union : MeasurableSet rectUnion := by
    apply MeasurableSet.biUnion P.parts.countable_toSet
    intro S hS
    apply MeasurableSet.biUnion P.parts.countable_toSet
    intro T hT
    exact (P.measurableSet_part hS).prod (P.measurableSet_part hT)
  have h_int : Integrable (fun p => (W.toAEEqFun p) ^ 2) (μ.prod μ) := by
    have h_int_on : IntegrableOn (fun p => (W.toAEEqFun p) ^ 2) Set.univ (μ.prod μ) := by
      apply Measure.integrableOn_of_bounded (measure_lt_top _ _).ne
      · exact (continuous_pow 2).comp_aestronglyMeasurable W.toAEEqFun.aestronglyMeasurable
      · filter_upwards [ae_restrict_of_ae W.ae_mem_Icc] with p hp
        simp only [Real.norm_eq_abs]
        calc |W.toAEEqFun p ^ 2| = W.toAEEqFun p ^ 2 := abs_of_nonneg (sq_nonneg _)
          _ ≤ 1 := by nlinarith [hp.1, hp.2]
    rwa [integrableOn_univ] at h_int_on
  have h_int_eq : ∫ p in rectUnion, (W.toAEEqFun p) ^ 2 ∂(μ.prod μ) =
      ∫ p, (W.toAEEqFun p) ^ 2 ∂(μ.prod μ) := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [h_ae_covers] with p hp h_not_in
    simp only [rectUnion, Set.mem_iUnion, not_exists] at h_not_in
    obtain ⟨S, hS, T, hT, hp_mem⟩ := hp
    exact absurd hp_mem (h_not_in S hS T hT)
  rw [← h_int_eq]
  have h_union_eq : rectUnion = ⋃ (st : Set α × Set α), ⋃ (_ : st ∈ P.parts ×ˢ P.parts), st.1 ×ˢ st.2 := by
    simp only [rectUnion]
    ext p
    simp only [Set.mem_iUnion, Finset.mem_product, exists_prop, Prod.exists]
    constructor
    · rintro ⟨S, hS, T, hT, hp⟩
      exact ⟨S, T, ⟨hS, hT⟩, hp⟩
    · rintro ⟨S, T, ⟨hS, hT⟩, hp⟩
      exact ⟨S, hS, T, hT, hp⟩
  have h_disj : (↑(P.parts ×ˢ P.parts) : Set (Set α × Set α)).Pairwise
      (Function.onFun Disjoint fun st => st.1 ×ˢ st.2) := by
    intro ⟨S₁, T₁⟩ h₁ ⟨S₂, T₂⟩ h₂ hne
    simp only [Function.onFun, Set.disjoint_iff_inter_eq_empty, Set.prod_inter_prod]
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h₁ h₂
    by_cases hS : S₁ = S₂
    · subst hS
      have hT : T₁ ≠ T₂ := fun h => hne (Prod.ext rfl h)
      have h_disj_T : Disjoint T₁ T₂ := P.pairwiseDisjoint h₁.2 h₂.2 hT
      simp only [Set.inter_self, Set.disjoint_iff_inter_eq_empty.mp h_disj_T, Set.prod_empty]
    · have h_disj_S : Disjoint S₁ S₂ := P.pairwiseDisjoint h₁.1 h₂.1 hS
      simp only [Set.disjoint_iff_inter_eq_empty.mp h_disj_S, Set.empty_prod]
  have h_meas_rect : ∀ st ∈ P.parts ×ˢ P.parts, MeasurableSet (st.1 ×ˢ st.2) := by
    intro ⟨S, T⟩ hst
    simp only [Finset.mem_product] at hst
    exact (P.measurableSet_part hst.1).prod (P.measurableSet_part hst.2)
  have h_int_rect : ∀ st ∈ P.parts ×ˢ P.parts,
      IntegrableOn (fun p => (W.toAEEqFun p) ^ 2) (st.1 ×ˢ st.2) (μ.prod μ) := fun _ _ =>
    h_int.integrableOn
  have h_sum_eq_union : ∫ p in rectUnion, (W.toAEEqFun p) ^ 2 ∂(μ.prod μ) =
      ∑ st ∈ P.parts ×ˢ P.parts, ∫ p in st.1 ×ˢ st.2, (W.toAEEqFun p) ^ 2 ∂(μ.prod μ) := by
    conv_lhs => rw [h_union_eq]
    exact integral_biUnion_finset (P.parts ×ˢ P.parts) h_meas_rect h_disj h_int_rect
  rw [h_sum_eq_union]
  rw [Finset.sum_product]
noncomputable def energyRect (W : Graphon α μ) (S T : Set α) : ℝ :=
  (μ S).toReal * (μ T).toReal * (rectAverage W S T) ^ 2
lemma energy_rect_split (W : Graphon α μ) (S T S₁ : Set α)
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hS₁ : MeasurableSet S₁) (hS₁_sub : S₁ ⊆ S)
    (hμS : μ S ≠ 0) (hμT : μ T ≠ 0) (hμS₁ : μ S₁ ≠ 0) (hμS₂ : μ (S \ S₁) ≠ 0) :
    energyRect W S₁ T + energyRect W (S \ S₁) T - energyRect W S T =
      (μ T).toReal * (μ S₁).toReal * (μ (S \ S₁)).toReal / (μ S).toReal *
        (rectAverage W S₁ T - rectAverage W (S \ S₁) T) ^ 2 := by
  set S₂ := S \ S₁ with hS₂_def
  set c := rectAverage W S T with hc_def
  set c₁ := rectAverage W S₁ T with hc₁_def
  set c₂ := rectAverage W S₂ T with hc₂_def
  have hS₂_meas : MeasurableSet S₂ := hS.diff hS₁
  have hμS_top : μ S ≠ ⊤ := (measure_lt_top μ S).ne
  have hμS₁_top : μ S₁ ≠ ⊤ := (measure_lt_top μ S₁).ne
  have hμS₂_top : μ S₂ ≠ ⊤ := (measure_lt_top μ S₂).ne
  have hμS_pos : 0 < (μ S).toReal := ENNReal.toReal_pos hμS hμS_top
  have hμS₁_pos : 0 < (μ S₁).toReal := ENNReal.toReal_pos hμS₁ hμS₁_top
  have hμS₂_pos : 0 < (μ S₂).toReal := ENNReal.toReal_pos hμS₂ hμS₂_top
  have h_disj : Disjoint S₁ S₂ := Set.disjoint_sdiff_right
  have h_union : S = S₁ ∪ S₂ := (Set.union_sdiff_cancel hS₁_sub).symm
  have hμ_add : (μ S).toReal = (μ S₁).toReal + (μ S₂).toReal := by
    rw [h_union, measure_union h_disj hS₂_meas]
    exact ENNReal.toReal_add hμS₁_top hμS₂_top
  have hc_weighted : c = ((μ S₁).toReal * c₁ + (μ S₂).toReal * c₂) / (μ S).toReal := by
    rw [hc_def, hc₁_def, hc₂_def]
    unfold rectAverage
    simp only [hμS, hμT, hμS₁, hμS₂, dif_neg, not_false_eq_true]
    have h_int : IntegrableOn (fun p => W.toAEEqFun p) (S ×ˢ T) (μ.prod μ) :=
      (SymmKernel.graphon_integrable W).integrableOn
    have h_prod_eq : (μ.prod μ).restrict (S ×ˢ T) = (μ.restrict S).prod (μ.restrict T) :=
      (Measure.prod_restrict S T).symm
    have h_int_full : Integrable (fun p => W.toAEEqFun p) ((μ.restrict S).prod (μ.restrict T)) := by
      rw [← h_prod_eq]; exact h_int
    have h_fubini := setIntegral_prod (f := fun p => W.toAEEqFun p) h_int
    have h_int_S₁ : IntegrableOn (fun p => W.toAEEqFun p) (S₁ ×ˢ T) (μ.prod μ) := h_int.mono
      (Set.prod_mono hS₁_sub Subset.rfl) le_rfl
    have h_int_S₂ : IntegrableOn (fun p => W.toAEEqFun p) (S₂ ×ˢ T) (μ.prod μ) := h_int.mono
      (Set.prod_mono Set.sdiff_subset Subset.rfl) le_rfl
    have h_rect_union : S ×ˢ T = (S₁ ×ˢ T) ∪ (S₂ ×ˢ T) := by
      rw [← Set.union_prod, h_union]
    have h_rect_disj : Disjoint (S₁ ×ˢ T) (S₂ ×ˢ T) := by
      rw [Set.disjoint_iff]
      intro ⟨x, y⟩ ⟨⟨hx1, _⟩, ⟨hx2, _⟩⟩
      exact Set.disjoint_sdiff_right.ne_of_mem hx1 hx2 rfl
    have h_split_int : ∫ p in S ×ˢ T, W.toAEEqFun p ∂μ.prod μ =
        ∫ p in S₁ ×ˢ T, W.toAEEqFun p ∂μ.prod μ + ∫ p in S₂ ×ˢ T, W.toAEEqFun p ∂μ.prod μ := by
      rw [h_rect_union]
      exact setIntegral_union h_rect_disj (hS₂_meas.prod hT) h_int_S₁ h_int_S₂
    field_simp [ne_of_gt hμS_pos, ne_of_gt hμS₁_pos, ne_of_gt hμS₂_pos]
    rw [h_split_int]
  have h_c_eq : c = ((μ S₁).toReal * c₁ + (μ S₂).toReal * c₂) /
      ((μ S₁).toReal + (μ S₂).toReal) := by rw [hc_weighted, hμ_add]
  have h_ws := weighted_sq_diff (μ S₁).toReal (μ S₂).toReal c₁ c₂ hμS₁_pos hμS₂_pos
  simp only at h_ws
  unfold energyRect
  have h_key : (μ S₁).toReal * c₁ ^ 2 + (μ S₂).toReal * c₂ ^ 2 -
      ((μ S₁).toReal + (μ S₂).toReal) * c ^ 2 =
      (μ S₁).toReal * (μ S₂).toReal / ((μ S₁).toReal + (μ S₂).toReal) * (c₁ - c₂) ^ 2 := by
    rw [h_c_eq]
    exact h_ws
  calc (μ S₁).toReal * (μ T).toReal * c₁ ^ 2 + (μ S₂).toReal * (μ T).toReal * c₂ ^ 2 -
        (μ S).toReal * (μ T).toReal * c ^ 2
      = (μ T).toReal * ((μ S₁).toReal * c₁ ^ 2 + (μ S₂).toReal * c₂ ^ 2 -
          (μ S).toReal * c ^ 2) := by ring
    _ = (μ T).toReal * ((μ S₁).toReal * c₁ ^ 2 + (μ S₂).toReal * c₂ ^ 2 -
          ((μ S₁).toReal + (μ S₂).toReal) * c ^ 2) := by rw [hμ_add]
    _ = (μ T).toReal * ((μ S₁).toReal * (μ S₂).toReal /
          ((μ S₁).toReal + (μ S₂).toReal) * (c₁ - c₂) ^ 2) := by rw [h_key]
    _ = (μ T).toReal * (μ S₁).toReal * (μ S₂).toReal / (μ S).toReal * (c₁ - c₂) ^ 2 := by
          rw [hμ_add]; ring
theorem energy_splitPart_ge (W : Graphon α μ) (P : MeasurablePartition α μ)
    (S : Set α) (hS_mem : S ∈ P.parts) (S₁ : Set α) (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ S) (hμS₁ : μ S₁ ≠ 0) (hμS₂ : μ (S \ S₁) ≠ 0) :
    let Q := MeasurablePartition.splitPart P S hS_mem S₁ hS₁_meas hS₁_sub hμS₁ hμS₂
    energy W Q ≥ energy W P +
      P.parts.sum fun T =>
        (μ T).toReal * (μ S₁).toReal * (μ (S \ S₁)).toReal / (μ S).toReal *
          (rectAverage W S₁ T - rectAverage W (S \ S₁) T) ^ 2 := by
  classical
  intro Q
  set S₂ := S \ S₁ with hS₂_def
  set E := P.parts.erase S with hE_def
  have hS_meas : MeasurableSet S := P.measurableSet_part hS_mem
  have hS₂_meas : MeasurableSet S₂ := hS_meas.diff hS₁_meas
  have hμS : μ S ≠ 0 := fun h => hμS₁ (measure_mono_null hS₁_sub h)
  set δ : Set α → ℝ := fun T =>
    (μ T).toReal * (μ S₁).toReal * (μ S₂).toReal / (μ S).toReal *
      (rectAverage W S₁ T - rectAverage W S₂ T) ^ 2 with hδ_def
  have hδ_nonneg : ∀ T, 0 ≤ δ T := by
    intro T; simp only [hδ_def]
    apply mul_nonneg
    · apply div_nonneg
      · exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          ENNReal.toReal_nonneg
      · exact ENNReal.toReal_nonneg
    · exact sq_nonneg _
  have h_split : ∀ T, MeasurableSet T → μ T ≠ 0 →
      energyRect W S₁ T + energyRect W S₂ T - energyRect W S T = δ T := by
    intro T hT_meas hμT
    exact energy_rect_split W S T S₁ hS_meas hT_meas hS₁_meas hS₁_sub hμS hμT hμS₁ hμS₂
  have h_split_zero : ∀ T, μ T = 0 →
      energyRect W S₁ T + energyRect W S₂ T - energyRect W S T = δ T := by
    intro T hμT
    simp only [energyRect, show (μ T).toReal = 0 from by simp [hμT], zero_mul, mul_zero, add_zero, sub_zero, hδ_def, zero_div]
  have h_split_all : ∀ T, MeasurableSet T →
      energyRect W S₁ T + energyRect W S₂ T - energyRect W S T = δ T := by
    intro T hT_meas
    by_cases hμT : μ T = 0
    · exact h_split_zero T hμT
    · exact h_split T hT_meas hμT
  have h_eR_symm : ∀ A B : Set α, MeasurableSet A → MeasurableSet B →
      energyRect W A B = energyRect W B A := by
    intro A B hA hB
    unfold energyRect
    rw [rectAverage_symm W A B hA hB]
    ring
  have hQ_parts : Q.parts = E ∪ ({S₁, S₂} : Finset (Set α)) := by
    simp only [Q, MeasurablePartition.splitPart, hE_def, hS₂_def]
  have hP_parts : P.parts = insert S E := by
    rw [hE_def]; exact (Finset.insert_erase hS_mem).symm
  have hS_notin_E : S ∉ E := by rw [hE_def]; simp
  have hE_sub : E ⊆ P.parts := by rw [hE_def]; exact Finset.erase_subset S P.parts
  have hE_meas : ∀ T ∈ E, MeasurableSet T := fun T hT => P.measurableSet_part (hE_sub hT)
  have hQ_meas : ∀ T ∈ Q.parts, MeasurableSet T := Q.measurable_parts
  have hS₁_ne_S₂ : S₁ ≠ S₂ := by
    intro h; rw [hS₂_def] at h
    have : S₁ ⊆ S \ S₁ := h ▸ Subset.rfl
    exact hμS₁ (measure_mono_null (fun x hx => ((this hx).2 hx).elim) (measure_empty))
  have hS₁_notin_E : S₁ ∉ E := by
    intro h
    have h1 := (Finset.mem_erase.mp h).1
    have h2 := (Finset.mem_erase.mp h).2
    have := P.pairwiseDisjoint h2 hS_mem h1
    exact hμS₁ (measure_mono_null (Set.disjoint_iff_inter_eq_empty.mp this ▸
      Set.subset_inter Subset.rfl hS₁_sub) (measure_empty))
  have hS₂_notin_E : S₂ ∉ E := by
    intro h
    have h1 := (Finset.mem_erase.mp h).1
    have h2 := (Finset.mem_erase.mp h).2
    have := P.pairwiseDisjoint h2 hS_mem h1
    exact hμS₂ (measure_mono_null (Set.disjoint_iff_inter_eq_empty.mp this ▸
      Set.subset_inter Subset.rfl Set.sdiff_subset) (measure_empty))
  have hE_disj_S : Disjoint E ({S₁, S₂} : Finset (Set α)) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
    rcases hx2 with rfl | rfl
    · exact hS₁_notin_E hx
    · exact hS₂_notin_E hx
  have hE_disj_S_single : Disjoint E ({S} : Finset (Set α)) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    simp only [Finset.mem_singleton] at hx2
    rw [hx2] at hx; exact hS_notin_E hx
  have h_inner : ∀ T ∈ P.parts,
      Q.parts.sum (fun U => energyRect W U T) =
      P.parts.sum (fun U => energyRect W U T) + δ T := by
    intro T hT
    have hT_meas := P.measurableSet_part hT
    rw [hQ_parts, Finset.sum_union hE_disj_S]
    rw [show P.parts = E ∪ {S} from by rw [hP_parts, Finset.insert_eq]; exact Finset.union_comm _ _]
    rw [Finset.sum_union hE_disj_S_single]
    have h1 : ({S₁, S₂} : Finset (Set α)).sum (fun U => energyRect W U T) =
        energyRect W S₁ T + energyRect W S₂ T := by
      rw [Finset.sum_pair hS₁_ne_S₂]
    have h2 : ({S} : Finset (Set α)).sum (fun U => energyRect W U T) = energyRect W S T := by
      simp [Finset.sum_singleton]
    rw [h1, h2]
    linarith [h_split_all T hT_meas]
  have h_energy_comm : energy W P = P.parts.sum (fun T =>
      P.parts.sum (fun U => energyRect W U T)) := by
    unfold energy energyRect; exact Finset.sum_comm
  have h_step_B : P.parts.sum (fun T => Q.parts.sum (fun U => energyRect W U T)) =
      energy W P + P.parts.sum δ := by
    rw [h_energy_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun T hT => h_inner T hT)
  have h_second_arg_split : ∀ U, MeasurableSet U →
      energyRect W U S₁ + energyRect W U S₂ - energyRect W U S ≥ 0 := by
    intro U hU_meas
    have h1 := h_split_all U hU_meas
    rw [h_eR_symm U S₁ hU_meas hS₁_meas, h_eR_symm U S₂ hU_meas hS₂_meas,
      h_eR_symm U S hU_meas hS_meas]
    linarith [hδ_nonneg U]
  have h_step_C : energy W Q ≥ P.parts.sum (fun T => Q.parts.sum (fun U =>
      energyRect W U T)) := by
    have h_energy_Q_comm : energy W Q = Q.parts.sum (fun T =>
        Q.parts.sum (fun U => energyRect W U T)) := by
      unfold energy energyRect; exact Finset.sum_comm
    rw [h_energy_Q_comm]
    set g : Set α → ℝ := fun T => Q.parts.sum (fun U => energyRect W U T) with hg_def
    rw [hQ_parts, Finset.sum_union hE_disj_S, Finset.sum_pair hS₁_ne_S₂]
    have hP_eq_E_union_S : P.parts = E ∪ {S} := by
      rw [hP_parts, Finset.insert_eq]; exact Finset.union_comm _ _
    rw [hP_eq_E_union_S, Finset.sum_union hE_disj_S_single, Finset.sum_singleton]
    suffices h : g S₁ + g S₂ ≥ g S by linarith
    simp only [hg_def]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro U hU
    linarith [h_second_arg_split U (hQ_meas U hU)]
  linarith
private theorem energy_increment_of_between_variance
    (W : Graphon α μ) (P : MeasurablePartition α μ) (ε : ℝ) (hε : ε > 0)
    (A : Set α) (hA_mem : A ∈ P.parts)
    (V : Set α) (hV_mem : V ∈ P.parts)
    (hA_meas : MeasurableSet A) (hV_meas : MeasurableSet V)
    (hμA : μ A ≠ 0) (hμV : μ V ≠ 0)
    (h_var : ∫ x in A, (tAverage W V x - rectAverage W A V) ^ 2 ∂μ ≥
        ε ^ 2 / 2 * (μ A).toReal) :
    ∃ Q : MeasurablePartition α μ,
      Refines Q P ∧ Q.parts.card ≤ 2 * P.parts.card ∧
      energy W Q > energy W P := by
  have hμA_top : μ A ≠ ⊤ := (measure_lt_top μ A).ne
  have hμV_top : μ V ≠ ⊤ := (measure_lt_top μ V).ne
  have hμA_real_pos : (0 : ℝ) < (μ A).toReal := ENNReal.toReal_pos hμA hμA_top
  have hμV_real_pos : (0 : ℝ) < (μ V).toReal := ENNReal.toReal_pos hμV hμV_top
  set f := tAverage W V with hf_def
  have hf_meas : Measurable f := tAverage_measurable W V hV_meas
  set c := rectAverage W A V with hc_def
  have hc_mean : c = (μ A).toReal⁻¹ * ∫ x in A, f x ∂μ := by
    rw [hc_def, hf_def, tAverage_integral_eq_rectAverage W A V hA_meas hV_meas hμA hμV]
  have hf_int : IntegrableOn f A μ := by
    apply Measure.integrableOn_of_bounded (M := 1) hμA_top
    · exact hf_meas.aestronglyMeasurable
    · filter_upwards [ae_restrict_of_ae (tAverage_ae_mem_Icc W V hV_meas)] with x hx
      simp only [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set ε' := ε / Real.sqrt 2 with hε'_def
  have hε'_pos : ε' > 0 := div_pos hε (Real.sqrt_pos.mpr (by norm_num))
  have h_var' : ∫ x in A, (f x - c) ^ 2 ∂μ ≥ ε' ^ 2 * (μ A).toReal := by
    have h_eq : ε' ^ 2 = ε ^ 2 / 2 := by
      rw [hε'_def, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h_eq]; exact h_var
  obtain ⟨A₁, hA₁_meas, hA₁_sub, hμA₁, hμA₂, h_avg_diff⟩ :=
    exists_variance_cut f A hA_meas hf_meas hf_int hμA c hc_mean ε' hε'_pos h_var'
  let Q := MeasurablePartition.splitPart P A hA_mem A₁ hA₁_meas hA₁_sub hμA₁ hμA₂
  use Q
  refine ⟨?_, ?_, ?_⟩
  · exact MeasurablePartition.splitPart_refines P A hA_mem A₁ hA₁_meas hA₁_sub hμA₁ hμA₂
  · have h_card := MeasurablePartition.splitPart_card P A hA_mem A₁ hA₁_meas hA₁_sub hμA₁ hμA₂
    have h_P_nonempty : 1 ≤ P.parts.card := Finset.one_le_card.mpr ⟨A, hA_mem⟩
    calc Q.parts.card ≤ P.parts.card + 1 := h_card
      _ ≤ P.parts.card + P.parts.card := by omega
      _ = 2 * P.parts.card := by ring
  · set A₂ := A \ A₁ with hA₂_def
    have hA₂_meas : MeasurableSet A₂ := hA_meas.diff hA₁_meas
    have hμA₁_top : μ A₁ ≠ ⊤ := (measure_lt_top μ A₁).ne
    have hμA₂_top : μ A₂ ≠ ⊤ := (measure_lt_top μ A₂).ne
    have hμA₁_real_pos : 0 < (μ A₁).toReal := ENNReal.toReal_pos hμA₁ hμA₁_top
    have hμA₂_real_pos : 0 < (μ A₂).toReal := ENNReal.toReal_pos hμA₂ hμA₂_top
    set c₁ := (μ A₁).toReal⁻¹ * ∫ x in A₁, f x ∂μ with hc₁_def
    set c₂ := (μ A₂).toReal⁻¹ * ∫ x in A₂, f x ∂μ with hc₂_def
    have hc₁_rect : c₁ = rectAverage W A₁ V := by
      rw [hc₁_def, hf_def]
      exact tAverage_integral_eq_rectAverage W A₁ V hA₁_meas hV_meas hμA₁ hμV
    have hc₂_rect : c₂ = rectAverage W A₂ V := by
      rw [hc₂_def, hf_def]
      exact tAverage_integral_eq_rectAverage W A₂ V hA₂_meas hV_meas hμA₂ hμV
    have h_A_union : A = A₁ ∪ A₂ := by
      rw [hA₂_def, Set.union_sdiff_cancel hA₁_sub]
    have h_disj : Disjoint A₁ A₂ := by
      rw [hA₂_def]; exact Set.disjoint_sdiff_right
    have hμ_add : (μ A).toReal = (μ A₁).toReal + (μ A₂).toReal := by
      rw [h_A_union, measure_union h_disj hA₂_meas]
      exact ENNReal.toReal_add hμA₁_top hμA₂_top
    have h_int_add : ∫ x in A, f x ∂μ = ∫ x in A₁, f x ∂μ + ∫ x in A₂, f x ∂μ := by
      rw [h_A_union]
      exact setIntegral_union h_disj hA₂_meas (hf_int.mono hA₁_sub le_rfl)
        (hf_int.mono (Set.sdiff_subset) le_rfl)
    have hc_weighted : c = ((μ A₁).toReal * c₁ + (μ A₂).toReal * c₂) / (μ A).toReal := by
      rw [hc_mean, h_int_add, hc₁_def, hc₂_def]
      field_simp [ne_of_gt hμA₁_real_pos, ne_of_gt hμA₂_real_pos, ne_of_gt hμA_real_pos]
    have h_c1_c : c₁ - c = (μ A₂).toReal / (μ A).toReal * (c₁ - c₂) := by
      rw [hc_weighted, hμ_add]
      field_simp [ne_of_gt hμA_real_pos]
      ring
    have h_c2_c : c₂ - c = -(μ A₁).toReal / (μ A).toReal * (c₁ - c₂) := by
      rw [hc_weighted, hμ_add]
      field_simp [ne_of_gt hμA_real_pos]
      ring
    have h_diff_bound : |c₁ - c₂| ≥ ε' / 2 := by
      rcases h_avg_diff with h1 | h2
      · rw [h_c1_c] at h1
        have h_ratio_le_one : (μ A₂).toReal / (μ A).toReal ≤ 1 := by
          rw [div_le_one hμA_real_pos, hμ_add]; linarith
        have h_ratio_pos : 0 < (μ A₂).toReal / (μ A).toReal :=
          div_pos hμA₂_real_pos hμA_real_pos
        rw [abs_mul, abs_of_pos h_ratio_pos] at h1
        calc |c₁ - c₂| ≥ (μ A₂).toReal / (μ A).toReal * |c₁ - c₂| := by
              nlinarith [abs_nonneg (c₁ - c₂)]
          _ ≥ ε' / 2 := h1
      · rw [h_c2_c] at h2
        have h_ratio_le_one : (μ A₁).toReal / (μ A).toReal ≤ 1 := by
          rw [div_le_one hμA_real_pos, hμ_add]; linarith
        have h_ratio_pos : 0 < (μ A₁).toReal / (μ A).toReal :=
          div_pos hμA₁_real_pos hμA_real_pos
        have h_abs_eq : |-(μ A₁).toReal / (μ A).toReal * (c₁ - c₂)| =
            (μ A₁).toReal / (μ A).toReal * |c₁ - c₂| := by
          rw [neg_div, neg_mul, abs_neg, abs_mul, abs_of_pos h_ratio_pos]
        rw [h_abs_eq] at h2
        calc |c₁ - c₂| ≥ (μ A₁).toReal / (μ A).toReal * |c₁ - c₂| := by
              nlinarith [abs_nonneg (c₁ - c₂)]
          _ ≥ ε' / 2 := h2
    have h_sq_diff_bound : (c₁ - c₂) ^ 2 ≥ (ε' / 2) ^ 2 := by
      calc (c₁ - c₂) ^ 2 = |c₁ - c₂| ^ 2 := by rw [sq_abs]
        _ ≥ (ε' / 2) ^ 2 := by
          apply sq_le_sq'
          · linarith [abs_nonneg (c₁ - c₂), hε'_pos]
          · exact h_diff_bound
    have h_ge := energy_splitPart_ge W P A hA_mem A₁ hA₁_meas hA₁_sub hμA₁ hμA₂
    have h_rect_avg_eq₁ : rectAverage W A₁ V = c₁ := hc₁_rect.symm
    have h_rect_avg_eq₂ : rectAverage W (A \ A₁) V = c₂ := hc₂_rect.symm
    have h_V_term_pos : (μ V).toReal * (μ A₁).toReal * (μ (A \ A₁)).toReal / (μ A).toReal *
        (rectAverage W A₁ V - rectAverage W (A \ A₁) V) ^ 2 > 0 := by
      rw [h_rect_avg_eq₁, h_rect_avg_eq₂]
      apply mul_pos
      · apply div_pos
        · apply mul_pos (mul_pos hμV_real_pos hμA₁_real_pos) hμA₂_real_pos
        · exact hμA_real_pos
      · linarith [sq_nonneg (ε' / 2), sq_pos_of_pos hε'_pos]
    have h_sum_pos : P.parts.sum (fun U => (μ U).toReal * (μ A₁).toReal *
        (μ (A \ A₁)).toReal / (μ A).toReal *
        (rectAverage W A₁ U - rectAverage W (A \ A₁) U) ^ 2) > 0 := by
      have h_nonneg : ∀ U ∈ P.parts, 0 ≤ (μ U).toReal * (μ A₁).toReal *
          (μ (A \ A₁)).toReal / (μ A).toReal *
          (rectAverage W A₁ U - rectAverage W (A \ A₁) U) ^ 2 := by
        intro U _
        apply mul_nonneg
        · apply div_nonneg
          · apply mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              ENNReal.toReal_nonneg
          · exact ENNReal.toReal_nonneg
        · exact sq_nonneg _
      exact (Finset.sum_pos_iff_of_nonneg h_nonneg).mpr ⟨V, hV_mem, h_V_term_pos⟩
    linarith [h_ge]
set_option maxHeartbeats 1600000 in
private theorem energy_increment_of_within_variance
    (W : Graphon α μ) (P : MeasurablePartition α μ) (ε : ℝ) (hε : ε > 0)
    (S : Set α) (hS_mem : S ∈ P.parts)
    (T : Set α) (hT_mem : T ∈ P.parts)
    (hS_meas : MeasurableSet S) (hT_meas : MeasurableSet T)
    (hμS : μ S ≠ 0) (hμT : μ T ≠ 0)
    (h_within_T_large : ∫ x in S, (∫ y in T,
        (W.toAEEqFun (x, y) - tAverage W T x) ^ 2 ∂μ) ∂μ ≥
        ε ^ 2 / 2 * (μ S).toReal * (μ T).toReal) :
    ∃ Q : MeasurablePartition α μ,
      Refines Q P ∧ Q.parts.card ≤ 2 * P.parts.card ∧
      energy W Q > energy W P := by
  have hμS_top : μ S ≠ ⊤ := (measure_lt_top μ S).ne
  have hμT_top : μ T ≠ ⊤ := (measure_lt_top μ T).ne
  have hμS_real_pos : (0 : ℝ) < (μ S).toReal := ENNReal.toReal_pos hμS hμS_top
  have hμT_real_pos : (0 : ℝ) < (μ T).toReal := ENNReal.toReal_pos hμT hμT_top
  set c := rectAverage W S T with hc_def
  set B_T := ∫ x in S, (tAverage W T x - c) ^ 2 ∂μ with hB_T_def
  by_cases hB_T_pos : B_T > 0
  ·
    set ε' := Real.sqrt (2 * B_T / (μ S).toReal) with hε'_def
    have hε'_pos : ε' > 0 := Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hB_T_pos) hμS_real_pos)
    have h_var : ∫ x in S, (tAverage W T x - rectAverage W S T) ^ 2 ∂μ ≥
        ε' ^ 2 / 2 * (μ S).toReal := by
      rw [hε'_def, Real.sq_sqrt (le_of_lt (div_pos (mul_pos two_pos hB_T_pos) hμS_real_pos))]
      rw [← hc_def, ← hB_T_def]
      rw [ge_iff_le, ← sub_nonneg]
      have : (μ S).toReal ≠ 0 := ne_of_gt hμS_real_pos
      field_simp
      linarith [hB_T_pos, hμS_real_pos]
    exact energy_increment_of_between_variance W P ε' hε'_pos
      S hS_mem T hT_mem hS_meas hT_meas hμS hμT h_var
  ·
    push Not at hB_T_pos
    have hB_T_nonneg : B_T ≥ 0 :=
      setIntegral_nonneg_of_ae_restrict (ae_of_all _ (fun _ => sq_nonneg _))
    have hB_T_zero : B_T = 0 := le_antisymm hB_T_pos hB_T_nonneg
    set c' := rectAverage W T S with hc'_def
    set B_S := ∫ y in T, (tAverage W S y - c') ^ 2 ∂μ with hB_S_def
    by_cases hB_S_pos : B_S > 0
    · set ε' := Real.sqrt (2 * B_S / (μ T).toReal) with hε'_def
      have hε'_pos : ε' > 0 := Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hB_S_pos) hμT_real_pos)
      have h_var : ∫ y in T, (tAverage W S y - rectAverage W T S) ^ 2 ∂μ ≥
          ε' ^ 2 / 2 * (μ T).toReal := by
        rw [hε'_def, Real.sq_sqrt (le_of_lt (div_pos (mul_pos two_pos hB_S_pos) hμT_real_pos))]
        rw [← hc'_def, ← hB_S_def]
        rw [ge_iff_le, ← sub_nonneg]
        have : (μ T).toReal ≠ 0 := ne_of_gt hμT_real_pos
        field_simp
        linarith [hB_S_pos, hμT_real_pos]
      exact energy_increment_of_between_variance W P ε' hε'_pos
        T hT_mem S hS_mem hT_meas hS_meas hμT hμS h_var
    ·
      push Not at hB_S_pos
      have hB_S_nonneg : B_S ≥ 0 :=
        setIntegral_nonneg_of_ae_restrict (ae_of_all _ (fun _ => sq_nonneg _))
      have hB_S_zero : B_S = 0 := le_antisymm hB_S_pos hB_S_nonneg
      have h_tAvg_T_ae : tAverage W T =ᵐ[μ.restrict S] fun _ => c := by
        have h_sq_zero := hB_T_zero
        rw [hB_T_def] at h_sq_zero
        have h_nonneg : 0 ≤ᵐ[μ.restrict S] fun x => (tAverage W T x - c) ^ 2 :=
          ae_of_all _ (fun _ => sq_nonneg _)
        have h_int : IntegrableOn (fun x => (tAverage W T x - c) ^ 2) S μ := by
          apply Measure.integrableOn_of_bounded (measure_lt_top μ S).ne
          · exact ((tAverage_measurable W T hT_meas).sub measurable_const).pow_const 2
              |>.aestronglyMeasurable
          · filter_upwards [ae_restrict_of_ae (tAverage_ae_mem_Icc W T hT_meas)] with x hx
            simp only [Real.norm_eq_abs]
            have hc_mem := rectAverage_mem_Icc W S T hS_meas hT_meas
            calc |((tAverage W T x) - c) ^ 2|
                = ((tAverage W T x) - c) ^ 2 := abs_of_nonneg (sq_nonneg _)
              _ ≤ 1 := by nlinarith [hx.1, hx.2, hc_mem.1, hc_mem.2]
        have h_ae_zero := (setIntegral_eq_zero_iff_of_nonneg_ae h_nonneg h_int).mp h_sq_zero
        filter_upwards [h_ae_zero] with x hx
        simp only [Pi.zero_apply] at hx
        linarith [sq_eq_zero_iff.mp hx]
      have hc'_eq_c : c' = c := by
        rw [hc'_def, hc_def]
        exact rectAverage_symm W T S hT_meas hS_meas
      have h_tAvg_S_ae : tAverage W S =ᵐ[μ.restrict T] fun _ => c := by
        have h_sq_zero := hB_S_zero
        rw [hB_S_def] at h_sq_zero
        have h_nonneg : 0 ≤ᵐ[μ.restrict T] fun y => (tAverage W S y - c') ^ 2 :=
          ae_of_all _ (fun _ => sq_nonneg _)
        have h_int : IntegrableOn (fun y => (tAverage W S y - c') ^ 2) T μ := by
          apply Measure.integrableOn_of_bounded (measure_lt_top μ T).ne
          · exact ((tAverage_measurable W S hS_meas).sub measurable_const).pow_const 2
              |>.aestronglyMeasurable
          · filter_upwards [ae_restrict_of_ae (tAverage_ae_mem_Icc W S hS_meas)] with y hy
            simp only [Real.norm_eq_abs]
            have hc'_mem := rectAverage_mem_Icc W T S hT_meas hS_meas
            calc |((tAverage W S y) - c') ^ 2|
                = ((tAverage W S y) - c') ^ 2 := abs_of_nonneg (sq_nonneg _)
              _ ≤ 1 := by nlinarith [hy.1, hy.2, hc'_mem.1, hc'_mem.2]
        have h_ae_zero := (setIntegral_eq_zero_iff_of_nonneg_ae h_nonneg h_int).mp h_sq_zero
        filter_upwards [h_ae_zero] with y hy
        simp only [Pi.zero_apply] at hy
        have := sq_eq_zero_iff.mp hy
        linarith [this, hc'_eq_c]
      have h_within_c : ∫ x in S, (∫ y in T,
          (W.toAEEqFun (x, y) - c) ^ 2 ∂μ) ∂μ ≥
          ε ^ 2 / 2 * (μ S).toReal * (μ T).toReal := by
        calc ε ^ 2 / 2 * (μ S).toReal * (μ T).toReal
            ≤ ∫ x in S, (∫ y in T,
              (W.toAEEqFun (x, y) - tAverage W T x) ^ 2 ∂μ) ∂μ := h_within_T_large
          _ = ∫ x in S, (∫ y in T,
              (W.toAEEqFun (x, y) - c) ^ 2 ∂μ) ∂μ := by
            apply setIntegral_congr_ae hS_meas
            have := (ae_restrict_iff' hS_meas).mp h_tAvg_T_ae
            filter_upwards [this] with x hx hxS
            have hx' := hx hxS
            simp only [hx']
      have h_within_pos : (0 : ℝ) < ∫ x in S, (∫ y in T,
          (W.toAEEqFun (x, y) - c) ^ 2 ∂μ) ∂μ :=
        lt_of_lt_of_le (by positivity) h_within_c
      by_cases hST : S = T
      ·
        subst hST
        have h_good_cut : ∃ B : Set α, MeasurableSet B ∧ B ⊆ S ∧ μ B ≠ 0 ∧ μ (S \ B) ≠ 0 ∧
            rectAverage W B B ≠ c := by
          by_contra h_neg
          push Not at h_neg
          exfalso
          set ν := (μ.restrict S).prod (μ.restrict S) with hν_def
          have h_Wc_int_prod : ∀ A B : Set α, MeasurableSet A → MeasurableSet B →
              IntegrableOn (fun p => W.toAEEqFun p - c) (A ×ˢ B) (μ.prod μ) := by
            intro A B hA_meas hB_meas
            apply Measure.integrableOn_of_bounded (M := 1)
            · rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top (measure_lt_top μ A)
                  (measure_lt_top μ B)).ne
            · exact (W.toAEEqFun.measurable.sub measurable_const).aestronglyMeasurable
            · filter_upwards [ae_restrict_of_ae W.ae_mem_Icc] with p hp
              simp only [Real.norm_eq_abs, abs_le]
              have hc_mem := rectAverage_mem_Icc W S S hS_meas hS_meas
              constructor <;> nlinarith [hp.1, hp.2, hc_mem.1, hc_mem.2]
          have h_diag_zero : ∀ B' : Set α, MeasurableSet B' → B' ⊆ S →
              μ B' ≠ 0 → μ (S \ B') ≠ 0 →
              ∫ p in B' ×ˢ B', (W.toAEEqFun p - c) ∂(μ.prod μ) = 0 := by
            intro B' hB'_meas hB'_sub hμB' hμSB'
            have h_ra := h_neg B' hB'_meas hB'_sub hμB' hμSB'
            unfold rectAverage at h_ra
            simp only [hμB', dif_neg, not_false_eq_true] at h_ra
            have hμB'_pos : (0 : ℝ) < (μ B').toReal :=
              ENNReal.toReal_pos hμB' (measure_lt_top μ B').ne
            have h_eq : ∫ p in B' ×ˢ B', W.toAEEqFun p ∂(μ.prod μ) =
                c * (μ B').toReal * (μ B').toReal := by
              field_simp [ne_of_gt hμB'_pos] at h_ra ⊢; linarith
            have h_int_W : IntegrableOn (fun p => W.toAEEqFun p) (B' ×ˢ B') (μ.prod μ) :=
              (SymmKernel.graphon_integrable W).integrableOn
            have h_int_c : IntegrableOn (fun (_ : α × α) => c) (B' ×ˢ B') (μ.prod μ) :=
              integrableOn_const
            have h_split : ∫ p in B' ×ˢ B', (W.toAEEqFun p - c) ∂(μ.prod μ) =
                ∫ p in B' ×ˢ B', W.toAEEqFun p ∂(μ.prod μ) -
                ∫ p in B' ×ˢ B', c ∂(μ.prod μ) :=
              integral_sub h_int_W h_int_c
            have h_const : ∫ (_ : α × α) in B' ×ˢ B', c ∂(μ.prod μ) =
                c * (μ B').toReal * (μ B').toReal := by
              rw [setIntegral_const c, smul_eq_mul, Measure.real, Measure.prod_prod,
                ENNReal.toReal_mul]; ring
            linarith
          have h_W_ae_ae := Measure.ae_ae_of_ae_prod W.ae_mem_Icc
          have h_slice_int : ∀ᵐ x ∂μ, ∀ B' : Set α, MeasurableSet B' →
              IntegrableOn (fun y => W.toAEEqFun (x, y)) B' μ := by
            filter_upwards [h_W_ae_ae,
              AEStronglyMeasurable.prodMk_left W.toAEEqFun.aestronglyMeasurable]
              with x hx hx_meas
            intro B' hB'_meas
            exact Measure.integrableOn_of_bounded (M := 1) (measure_lt_top μ B').ne hx_meas
              (by filter_upwards [ae_restrict_of_ae hx] with y hy
                  simp only [Real.norm_eq_abs, abs_le]
                  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
          have h_row_S_zero : ∀ A : Set α, MeasurableSet A → A ⊆ S →
              ∫ p in A ×ˢ S, (W.toAEEqFun p - c) ∂(μ.prod μ) = 0 := by
            intro A hA_meas hA_sub
            rw [setIntegral_prod _ (h_Wc_int_prod A S hA_meas hS_meas)]
            have h_inner : (fun x => ∫ y in S, (W.toAEEqFun (x, y) - c) ∂μ)
                =ᵐ[μ.restrict S] 0 := by
              filter_upwards [h_tAvg_T_ae, ae_restrict_of_ae h_slice_int] with x hx hx_int
              simp only [Pi.zero_apply]
              unfold tAverage at hx
              simp only [hμS, dif_neg, not_false_eq_true] at hx
              have h1 : ∫ y in S, W.toAEEqFun (x, y) ∂μ = c * (μ S).toReal := by
                field_simp [ne_of_gt hμS_real_pos] at hx ⊢; linarith
              rw [integral_sub (hx_int S hS_meas)
                  (integrableOn_const (measure_lt_top μ S).ne)]
              rw [h1, setIntegral_const]; simp [Measure.real]; ring
            have h_ae_A : (fun x => ∫ y in S, (W.toAEEqFun (x, y) - c) ∂μ)
                =ᵐ[μ.restrict A] 0 :=
              h_inner.filter_mono (ae_mono (Measure.restrict_mono hA_sub le_rfl))
            exact integral_eq_zero_of_ae h_ae_A
          have h_rect_zero : ∀ A B : Set α, MeasurableSet A → MeasurableSet B →
              A ⊆ S → B ⊆ S →
              ∫ p in A ×ˢ B, (W.toAEEqFun p - c) ∂(μ.prod μ) = 0 := by
            intro A B hA_meas hB_meas hA_sub hB_sub
            have hAB := hA_meas.inter hB_meas
            have hAdB := hA_meas.diff hB_meas
            have hBdA := hB_meas.diff hA_meas
            have h_disj_zero : ∀ C D : Set α, MeasurableSet C → MeasurableSet D →
                C ⊆ S → D ⊆ S → Disjoint C D → μ C ≠ 0 → μ D ≠ 0 →
                ∫ p in C ×ˢ D, (W.toAEEqFun p - c) ∂(μ.prod μ) = 0 := by
              intro C D hC_meas hD_meas hC_sub hD_sub hCD_disj hμC hμD
              by_cases hμSC : μ (S \ C) = 0
              ·
                have : μ D = 0 := by
                  apply measure_mono_null (fun x hxD => _)
                  · exact hμSC
                  · intro x hxD
                    exact ⟨hD_sub hxD, fun hxC => Set.disjoint_iff.mp hCD_disj ⟨hxC, hxD⟩⟩
                exact absurd this hμD
              ·
                by_cases hμSD : μ (S \ D) = 0
                ·
                  have : μ C = 0 := by
                    apply measure_mono_null (fun x hxC => _)
                    · exact hμSD
                    · intro x hxC
                      exact ⟨hC_sub hxC, fun hxD => Set.disjoint_iff.mp hCD_disj ⟨hxC, hxD⟩⟩
                  exact absurd this hμC
                ·
                  have h1 := h_row_S_zero C hC_meas hC_sub
                  have h2 := h_diag_zero C hC_meas hC_sub hμC hμSC
                  have h_union : C ×ˢ S = (C ×ˢ C) ∪ (C ×ˢ (S \ C)) := by
                    rw [← Set.prod_union, Set.union_sdiff_cancel hC_sub]
                  have h_disj_prod : Disjoint (C ×ˢ C) (C ×ˢ (S \ C)) := by
                    rw [Set.disjoint_iff]; intro ⟨x, y⟩ ⟨⟨_, hy1⟩, ⟨_, hy2⟩⟩
                    exact hy2.2 hy1
                  have h3 : ∫ p in C ×ˢ (S \ C), (W.toAEEqFun p - c) ∂(μ.prod μ) = 0 := by
                    have := setIntegral_union h_disj_prod (hC_meas.prod (hS_meas.diff hC_meas))
                      (h_Wc_int_prod C C hC_meas hC_meas)
                      (h_Wc_int_prod C (S \ C) hC_meas (hS_meas.diff hC_meas))
                    rw [h_union] at h1; linarith
                  have hD_sub_SC : D ⊆ S \ C := by
                    intro x hxD
                    exact ⟨hD_sub hxD, fun hxC => Set.disjoint_iff.mp hCD_disj ⟨hxC, hxD⟩⟩
                  have h_union2 : C ×ˢ (S \ C) = (C ×ˢ D) ∪ (C ×ˢ ((S \ C) \ D)) := by
                    rw [← Set.prod_union, Set.union_sdiff_cancel hD_sub_SC]
                  by_cases hμSCUD : μ (S \ (C ∪ D)) = 0
                  ·
                    have h_rest_zero : ∫ p in C ×ˢ (S \ (C ∪ D)),
                        (W.toAEEqFun p - c) ∂(μ.prod μ) = 0 :=
                      setIntegral_measure_zero _ (by
                        rw [Measure.prod_prod]; simp [hμSCUD])
                    have h_eq_SC_D : (S \ C) \ D = S \ (C ∪ D) := by
                      ext x; simp [Set.mem_sdiff, Set.mem_union]; tauto
                    rw [h_eq_SC_D] at h_union2
                    have h_disj3 : Disjoint (C ×ˢ D) (C ×ˢ (S \ (C ∪ D))) := by
                      rw [Set.disjoint_iff]; intro ⟨_, y⟩ ⟨hy1, hy2⟩
                      exact hy2.2.2 (Or.inr hy1.2)
                    have := setIntegral_union h_disj3
                      (hC_meas.prod (hS_meas.diff (hC_meas.union hD_meas)))
                      (h_Wc_int_prod C D hC_meas hD_meas)
                      (h_Wc_int_prod C (S \ (C ∪ D)) hC_meas (hS_meas.diff (hC_meas.union hD_meas)))
                    rw [h_union2] at h3; linarith
                  ·
                    have hμCUD : μ (C ∪ D) ≠ 0 := by
                      intro h; exact hμC (measure_mono_null Set.subset_union_left h)
                    have hμSCUD' : μ (S \ (C ∪ D)) ≠ 0 := hμSCUD
                    have hCUD_sub : C ∪ D ⊆ S := Set.union_subset hC_sub hD_sub
                    have h_CUD := h_diag_zero (C ∪ D)
                      (hC_meas.union hD_meas) hCUD_sub hμCUD hμSCUD'
                    have h_expand : (C ∪ D) ×ˢ (C ∪ D) =
                        (C ×ˢ C) ∪ (C ×ˢ D) ∪ (D ×ˢ C) ∪ (D ×ˢ D) := by
                      ext ⟨x, y⟩; simp [Set.mem_prod, Set.mem_union]; tauto
                    have h_CC_int := h_Wc_int_prod C C hC_meas hC_meas
                    have h_CD_int := h_Wc_int_prod C D hC_meas hD_meas
                    have h_DC_int := h_Wc_int_prod D C hD_meas hC_meas
                    have h_DD_int := h_Wc_int_prod D D hD_meas hD_meas
                    have h_sum : ∫ p in (C ∪ D) ×ˢ (C ∪ D), (W.toAEEqFun p - c) ∂(μ.prod μ) =
                        ∫ p in C ×ˢ C, (W.toAEEqFun p - c) ∂(μ.prod μ) +
                        ∫ p in C ×ˢ D, (W.toAEEqFun p - c) ∂(μ.prod μ) +
                        ∫ p in D ×ˢ C, (W.toAEEqFun p - c) ∂(μ.prod μ) +
                        ∫ p in D ×ˢ D, (W.toAEEqFun p - c) ∂(μ.prod μ) := by
                      rw [h_expand]
                      have d1 : Disjoint (C ×ˢ C) (C ×ˢ D) := by
                        rw [Set.disjoint_iff]; intro ⟨_, y⟩ ⟨⟨_, hy1⟩, ⟨_, hy2⟩⟩
                        exact Set.disjoint_iff.mp hCD_disj ⟨hy1, hy2⟩
                      have d2 : Disjoint (C ×ˢ C ∪ C ×ˢ D) (D ×ˢ C) := by
                        rw [Set.disjoint_iff]; intro ⟨x, _⟩ ⟨hx1, hx2⟩
                        rcases hx1 with ⟨hxC, _⟩ | ⟨hxC, _⟩ <;>
                          exact Set.disjoint_iff.mp hCD_disj ⟨hxC, hx2.1⟩
                      have d3 : Disjoint (C ×ˢ C ∪ C ×ˢ D ∪ D ×ˢ C) (D ×ˢ D) := by
                        rw [Set.disjoint_iff]; intro ⟨x, y⟩ ⟨hx1, hx2⟩
                        rcases hx1 with (⟨hxC, _⟩ | ⟨hxC, _⟩) | ⟨_, hyC⟩
                        · exact Set.disjoint_iff.mp hCD_disj ⟨hxC, hx2.1⟩
                        · exact Set.disjoint_iff.mp hCD_disj ⟨hxC, hx2.1⟩
                        · exact Set.disjoint_iff.mp hCD_disj ⟨hyC, hx2.2⟩
                      conv_lhs => rw [setIntegral_union d3 (hD_meas.prod hD_meas)
                        ((h_CC_int.union h_CD_int).union h_DC_int) h_DD_int]
                      conv_lhs => rw [setIntegral_union d2 (hD_meas.prod hC_meas)
                        (h_CC_int.union h_CD_int) h_DC_int]
                      conv_lhs => rw [setIntegral_union d1 (hC_meas.prod hD_meas) h_CC_int h_CD_int]
                    have h_swap : ∫ p in D ×ˢ C, (W.toAEEqFun p - c) ∂(μ.prod μ) =
                        ∫ p in C ×ˢ D, (W.toAEEqFun p - c) ∂(μ.prod μ) := by
                      rw [← setIntegral_prod_swap]
                      refine setIntegral_congr_ae (hC_meas.prod hD_meas) ?_
                      filter_upwards [W.symm_ae] with p hp _
                      rw [hp]
                    have h_CC := h2
                    have hμSD : μ (S \ D) ≠ 0 := by
                      intro h; exact hμC (measure_mono_null (show C ⊆ S \ D from
                        fun x hx => ⟨hC_sub hx,
                        fun hxD => Set.disjoint_iff.mp hCD_disj ⟨hx, hxD⟩⟩) h)
                    have h_DD := h_diag_zero D hD_meas hD_sub hμD hμSD
                    rw [h_CC, h_DD, h_swap] at h_sum
                    linarith [h_CUD]
            set AB := A ∩ B with hAB_def_local
            set AdB := A \ B with hAdB_def_local
            set BdA := B \ A with hBdA_def_local
            have hAB_sub : AB ⊆ S := fun x hx => hA_sub hx.1
            have hAdB_sub : AdB ⊆ S := fun x hx => hA_sub hx.1
            have hBdA_sub : BdA ⊆ S := fun x hx => hB_sub hx.1
            have h_AB_BdA_disj : Disjoint AB BdA := by
              rw [Set.disjoint_iff]; intro x ⟨hx1, hx2⟩; exact hx2.2 hx1.1
            have h_AdB_AB_disj : Disjoint AdB AB := by
              rw [Set.disjoint_iff]; intro x ⟨hx1, hx2⟩; exact hx1.2 hx2.2
            have h_AdB_BdA_disj : Disjoint AdB BdA := by
              rw [Set.disjoint_iff]; intro x ⟨hx1, hx2⟩; exact hx2.2 hx1.1
            have h_decomp : A ×ˢ B = (AB ×ˢ AB) ∪ (AB ×ˢ BdA) ∪ (AdB ×ˢ AB) ∪ (AdB ×ˢ BdA) := by
              ext ⟨x, y⟩
              simp only [Set.mem_prod, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
              constructor
              · intro ⟨hxA, hyB⟩
                by_cases hxB : x ∈ B
                · by_cases hyA : y ∈ A
                  · exact Or.inl (Or.inl (Or.inl ⟨⟨hxA, hxB⟩, hyA, hyB⟩))
                  · exact Or.inl (Or.inl (Or.inr ⟨⟨hxA, hxB⟩, hyB, hyA⟩))
                · by_cases hyA : y ∈ A
                  · exact Or.inl (Or.inr ⟨⟨hxA, hxB⟩, hyA, hyB⟩)
                  · exact Or.inr ⟨⟨hxA, hxB⟩, hyB, hyA⟩
              · intro h
                rcases h with ((⟨⟨hxA, _⟩, _, hyB⟩ | ⟨⟨hxA, _⟩, hyB, _⟩) |
                    ⟨⟨hxA, _⟩, _, hyB⟩) | ⟨⟨hxA, _⟩, hyB, _⟩ <;> exact ⟨hxA, hyB⟩
            have h_piece_zero : ∀ C D : Set α, MeasurableSet C → MeasurableSet D →
                C ⊆ S → D ⊆ S → Disjoint C D →
                ∫ p in C ×ˢ D, (W.toAEEqFun p - c) ∂(μ.prod μ) = 0 := by
              intro C D hC_meas hD_meas hC_sub hD_sub hCD_disj
              by_cases hμC : μ C = 0
              · exact setIntegral_measure_zero _ (by rw [Measure.prod_prod]; simp [hμC])
              · by_cases hμD : μ D = 0
                · exact setIntegral_measure_zero _ (by rw [Measure.prod_prod]; simp [hμD])
                · exact h_disj_zero C D hC_meas hD_meas hC_sub hD_sub hCD_disj hμC hμD
            have h_self_zero : ∀ C : Set α, MeasurableSet C → C ⊆ S →
                ∫ p in C ×ˢ C, (W.toAEEqFun p - c) ∂(μ.prod μ) = 0 := by
              intro C hC_meas hC_sub
              by_cases hμC : μ C = 0
              · exact setIntegral_measure_zero _ (by rw [Measure.prod_prod]; simp [hμC])
              · by_cases hμSC : μ (S \ C) = 0
                ·
                  have hC_ae_S : C =ᵐ[μ] S :=
                    ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr hC_sub], hμSC⟩
                  have h_ae : C ×ˢ C =ᵐ[μ.prod μ] S ×ˢ S :=
                    Measure.set_prod_ae_eq hC_ae_S hC_ae_S
                  rw [setIntegral_congr_set h_ae]
                  exact h_row_S_zero S hS_meas Subset.rfl
                · exact h_diag_zero C hC_meas hC_sub hμC hμSC
            have d1 : Disjoint (AB ×ˢ AB) (AB ×ˢ BdA) := by
              rw [Set.disjoint_iff]; intro ⟨_, y⟩ ⟨⟨_, hy1⟩, ⟨_, hy2⟩⟩
              exact hy2.2 hy1.1
            have d2 : Disjoint (AB ×ˢ AB ∪ AB ×ˢ BdA) (AdB ×ˢ AB) := by
              rw [Set.disjoint_iff]; intro ⟨x, _⟩ ⟨hx1, hx2⟩
              rcases hx1 with ⟨hxAB, _⟩ | ⟨hxAB, _⟩ <;> exact hx2.1.2 hxAB.2
            have d3 : Disjoint (AB ×ˢ AB ∪ AB ×ˢ BdA ∪ AdB ×ˢ AB) (AdB ×ˢ BdA) := by
              rw [Set.disjoint_iff]; intro ⟨x, y⟩ ⟨hx1, hx2⟩
              rcases hx1 with (⟨hxAB, _⟩ | ⟨hxAB, _⟩) | ⟨_, hyAB⟩
              · exact hx2.1.2 hxAB.2
              · exact hx2.1.2 hxAB.2
              · exact hx2.2.2 hyAB.1
            rw [h_decomp]
            rw [setIntegral_union d3 (hAdB.prod hBdA)
              (((h_Wc_int_prod AB AB hAB hAB).union
                (h_Wc_int_prod AB BdA hAB hBdA)).union
                (h_Wc_int_prod AdB AB hAdB hAB))
              (h_Wc_int_prod AdB BdA hAdB hBdA)]
            rw [setIntegral_union d2 (hAdB.prod hAB)
              ((h_Wc_int_prod AB AB hAB hAB).union
                (h_Wc_int_prod AB BdA hAB hBdA))
              (h_Wc_int_prod AdB AB hAdB hAB)]
            rw [setIntegral_union d1 (hAB.prod hBdA)
              (h_Wc_int_prod AB AB hAB hAB) (h_Wc_int_prod AB BdA hAB hBdA)]
            rw [h_self_zero AB hAB hAB_sub,
                h_piece_zero AB BdA hAB hBdA hAB_sub hBdA_sub h_AB_BdA_disj,
                h_piece_zero AdB AB hAdB hAB hAdB_sub hAB_sub h_AdB_AB_disj,
                h_piece_zero AdB BdA hAdB hBdA hAdB_sub hBdA_sub h_AdB_BdA_disj]
            ring
          have h_rect_bochner_zero : ∀ A B : Set α, MeasurableSet A → MeasurableSet B →
              ∫ p in A ×ˢ B, (W.toAEEqFun p - c) ∂ν = 0 := by
            intro A B hA_meas hB_meas
            rw [hν_def, Measure.prod_restrict]
            rw [Measure.restrict_restrict (hA_meas.prod hB_meas)]
            rw [Set.prod_inter_prod]
            exact h_rect_zero (A ∩ S) (B ∩ S) (hA_meas.inter hS_meas) (hB_meas.inter hS_meas)
              Set.inter_subset_right Set.inter_subset_right
          have h_ae_zero : (fun p => W.toAEEqFun p - c) =ᵐ[ν] 0 := by
            have h_f_int : Integrable (fun p => W.toAEEqFun p - c) ν := by
              rw [hν_def, Measure.prod_restrict]
              apply Measure.integrableOn_of_bounded (M := 1)
              · rw [Measure.prod_prod S S]
                exact (ENNReal.mul_lt_top (measure_lt_top μ S) (measure_lt_top μ S)).ne
              · exact (W.toAEEqFun.measurable.sub measurable_const).aestronglyMeasurable
              · filter_upwards [ae_restrict_of_ae W.ae_mem_Icc] with p hp
                simp only [Real.norm_eq_abs, abs_le]
                have hc_mem := rectAverage_mem_Icc W S S hS_meas hS_meas
                constructor <;> nlinarith [hp.1, hp.2, hc_mem.1, hc_mem.2]
            apply h_f_int.ae_eq_zero_of_forall_setIntegral_eq_zero
            intro E hE _
            set C := {s : Set α | MeasurableSet s}
            have h_gen : (inferInstance : MeasurableSpace (α × α)) =
                MeasurableSpace.generateFrom (Set.image2 (· ×ˢ ·) C C) :=
              (generateFrom_eq_prod
                MeasurableSpace.generateFrom_measurableSet
                MeasurableSpace.generateFrom_measurableSet
                isCountablySpanning_measurableSet isCountablySpanning_measurableSet).symm
            have h_pi : IsPiSystem (Set.image2 (· ×ˢ ·) C C) :=
              IsPiSystem.prod
                (fun _ ha _ hb _ => MeasurableSet.inter ha hb)
                (fun _ ha _ hb _ => MeasurableSet.inter ha hb)
            exact MeasurableSpace.induction_on_inter h_gen h_pi
              (by simp only [Measure.restrict_empty, integral_zero_measure])
              (fun E' hE' => by
                obtain ⟨A, hA, B, hB, rfl⟩ := Set.mem_image2.mp hE'
                exact h_rect_bochner_zero A B hA hB)
              (fun E' hE'_meas hE'_zero => by
                have h_total : ∫ p, (W.toAEEqFun p - c) ∂ν = 0 := by
                  rw [hν_def, Measure.prod_restrict]
                  exact h_row_S_zero S hS_meas Subset.rfl
                have := integral_add_compl hE'_meas h_f_int; linarith)
              (fun s hs_disj hs_meas hs_zero => by
                rw [integral_iUnion hs_meas hs_disj h_f_int.integrableOn]; simp [hs_zero])
              E hE
          have h_sq_zero : ∫ x in S, (∫ y in S, (W.toAEEqFun (x, y) - c) ^ 2 ∂μ) ∂μ = 0 := by
            have h_sq_ae : (fun p => (W.toAEEqFun p - c) ^ 2) =ᵐ[ν] 0 := by
              filter_upwards [h_ae_zero] with p hp
              simp only [Pi.zero_apply] at hp ⊢; rw [hp]; ring
            have h_int : Integrable (fun p => (W.toAEEqFun p - c) ^ 2) ν := by
              rw [hν_def, Measure.prod_restrict]
              apply Measure.integrableOn_of_bounded (M := 1)
              · rw [Measure.prod_prod S S]
                exact (ENNReal.mul_lt_top (measure_lt_top μ S) (measure_lt_top μ S)).ne
              · exact (W.toAEEqFun.measurable.sub measurable_const).pow_const 2
                  |>.aestronglyMeasurable
              · filter_upwards [ae_restrict_of_ae W.ae_mem_Icc] with p hp
                simp only [Real.norm_eq_abs]
                rw [abs_of_nonneg (sq_nonneg _)]
                have hc_mem := rectAverage_mem_Icc W S S hS_meas hS_meas
                nlinarith [hp.1, hp.2, hc_mem.1, hc_mem.2]
            have h_int_zero : ∫ p, (W.toAEEqFun p - c) ^ 2 ∂ν = 0 :=
              integral_eq_zero_of_ae h_sq_ae
            rw [show ∫ x in S, (∫ y in S, (W.toAEEqFun (x, y) - c) ^ 2 ∂μ) ∂μ =
                ∫ p, (W.toAEEqFun p - c) ^ 2 ∂ν from
              (integral_prod _ h_int).symm]
            exact h_int_zero
          linarith
        obtain ⟨B, hB_meas, hB_sub, hμB, hμSB, h_rectAvg_ne⟩ := h_good_cut
        let Q := MeasurablePartition.splitPart P S hS_mem B hB_meas hB_sub hμB hμSB
        use Q
        refine ⟨?_, ?_, ?_⟩
        · exact MeasurablePartition.splitPart_refines P S hS_mem B hB_meas hB_sub hμB hμSB
        · have h_card : Q.parts.card ≤ P.parts.card + 1 :=
            MeasurablePartition.splitPart_card P S hS_mem B hB_meas hB_sub hμB hμSB
          have h_P_nonempty : 1 ≤ P.parts.card := Finset.one_le_card.mpr ⟨S, hS_mem⟩
          omega
        ·
          have h_ge := energy_splitPart_ge W P S hS_mem B hB_meas hB_sub hμB hμSB
          have h_corr_nonneg : P.parts.sum (fun T =>
              (μ T).toReal * (μ B).toReal * (μ (S \ B)).toReal / (μ S).toReal *
                (rectAverage W B T - rectAverage W (S \ B) T) ^ 2) ≥ 0 := by
            apply Finset.sum_nonneg; intro T _
            apply mul_nonneg
            · exact div_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
                ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
            · exact sq_nonneg _
          set S₂ := S \ B with hS₂_def_local
          have hS₂_meas : MeasurableSet S₂ := hS_meas.diff hB_meas
          have hμS_top_local : μ S ≠ ⊤ := (measure_lt_top μ S).ne
          have hμB_top : μ B ≠ ⊤ := (measure_lt_top μ B).ne
          have hμS₂_top : μ S₂ ≠ ⊤ := (measure_lt_top μ S₂).ne
          have hμB_real_pos : (0 : ℝ) < (μ B).toReal := ENNReal.toReal_pos hμB hμB_top
          have hμS₂_real_pos : (0 : ℝ) < (μ S₂).toReal := ENNReal.toReal_pos hμSB hμS₂_top
          have h_rectAvg_BS : rectAverage W B S = c := by
            rw [show rectAverage W B S = (μ B).toReal⁻¹ * ∫ x in B, tAverage W S x ∂μ from
              (tAverage_integral_eq_rectAverage W B S hB_meas hS_meas hμB hμS).symm]
            have h_ae_B : tAverage W S =ᵐ[μ.restrict B] fun _ => c :=
              h_tAvg_S_ae.filter_mono (ae_mono (Measure.restrict_mono hB_sub le_rfl))
            rw [integral_congr_ae h_ae_B, setIntegral_const, smul_eq_mul]
            simp [Measure.real]; field_simp [ne_of_gt hμB_real_pos]
          have h_ne : rectAverage W B B ≠ rectAverage W B S₂ := by
            intro h_eq
            apply h_rectAvg_ne
            have h_split : (μ S).toReal * rectAverage W B S =
                (μ B).toReal * rectAverage W B B + (μ S₂).toReal * rectAverage W B S₂ := by
              rw [show rectAverage W B S = (μ B).toReal⁻¹ * (μ S).toReal⁻¹ *
                  ∫ p in B ×ˢ S, W.toAEEqFun p ∂(μ.prod μ) from by
                unfold rectAverage; simp [hμB, hμS, dif_neg]]
              rw [show rectAverage W B B = (μ B).toReal⁻¹ * (μ B).toReal⁻¹ *
                  ∫ p in B ×ˢ B, W.toAEEqFun p ∂(μ.prod μ) from by
                unfold rectAverage; simp [hμB, dif_neg]]
              rw [show rectAverage W B S₂ = (μ B).toReal⁻¹ * (μ S₂).toReal⁻¹ *
                  ∫ p in B ×ˢ S₂, W.toAEEqFun p ∂(μ.prod μ) from by
                unfold rectAverage; simp [hμB, hμSB, dif_neg]]
              have h_union : B ×ˢ S = (B ×ˢ B) ∪ (B ×ˢ S₂) := by
                rw [← Set.prod_union, Set.union_sdiff_cancel hB_sub]
              have h_disj : Disjoint (B ×ˢ B) (B ×ˢ S₂) := by
                rw [Set.disjoint_iff]; intro ⟨_, y⟩ ⟨⟨_, hy1⟩, ⟨_, hy2⟩⟩; exact hy2.2 hy1
              rw [h_union, setIntegral_union h_disj (hB_meas.prod hS₂_meas)
                (SymmKernel.graphon_integrable W).integrableOn
                (SymmKernel.graphon_integrable W).integrableOn]
              field_simp [ne_of_gt hμB_real_pos, ne_of_gt hμS₂_real_pos,
                ne_of_gt hμS_real_pos]
            rw [h_rectAvg_BS, ← h_eq] at h_split
            have hμ_add : (μ S).toReal = (μ B).toReal + (μ S₂).toReal := by
              rw [show S = B ∪ S₂ from (Set.union_sdiff_cancel hB_sub).symm]
              rw [measure_union Set.disjoint_sdiff_right hS₂_meas]
              exact ENNReal.toReal_add hμB_top hμS₂_top
            have h_rhs : (μ B).toReal * rectAverage W B B + (μ S₂).toReal * rectAverage W B B =
                (μ S).toReal * rectAverage W B B := by rw [hμ_add]; ring
            have hμS_pos_local : (0 : ℝ) < (μ S).toReal := by rw [hμ_add]; linarith
            have h_eq2 : (μ S).toReal * c = (μ S).toReal * rectAverage W B B := by linarith
            exact (mul_left_cancel₀ (ne_of_gt hμS_pos_local) h_eq2).symm
          have h_ne' : rectAverage W B B ≠ rectAverage W S₂ B := by
            intro h_eq
            apply h_ne
            rw [rectAverage_symm W B S₂ hB_meas hS₂_meas]; exact h_eq
          have h_delta_col_B := energy_rect_split W S B B hS_meas hB_meas hB_meas hB_sub
            hμS hμB hμB hμSB
          have h_delta_col_pos : (μ B).toReal * (μ B).toReal * (μ S₂).toReal /
              (μ S).toReal * (rectAverage W B B - rectAverage W S₂ B) ^ 2 > 0 := by
            apply mul_pos
            · exact div_pos (mul_pos (mul_pos hμB_real_pos hμB_real_pos) hμS₂_real_pos)
                hμS_real_pos
            · exact sq_pos_of_ne_zero (sub_ne_zero.mpr h_ne')
          classical
          set E := P.parts.erase S with hE_def
          have hS_notin_E : S ∉ E := by rw [hE_def]; simp
          have hE_sub : E ⊆ P.parts := by rw [hE_def]; exact Finset.erase_subset S P.parts
          have hP_parts : P.parts = insert S E := by
            rw [hE_def]; exact (Finset.insert_erase hS_mem).symm
          have hP_eq : P.parts = E ∪ {S} := by
            rw [hP_parts, Finset.insert_eq]; exact Finset.union_comm _ _
          have hB_ne_S₂ : B ≠ S₂ := by
            intro h; rw [hS₂_def_local] at h
            have : B ⊆ S \ B := h ▸ Subset.rfl
            exact hμB (measure_mono_null (fun x hx => ((this hx).2 hx).elim) (measure_empty))
          have hB_notin_E : B ∉ E := by
            intro h
            have h1 := (Finset.mem_erase.mp h).1; have h2 := (Finset.mem_erase.mp h).2
            exact hμB (measure_mono_null (Set.disjoint_iff_inter_eq_empty.mp
              (P.pairwiseDisjoint h2 hS_mem h1) ▸ Set.subset_inter Subset.rfl hB_sub)
              (measure_empty))
          have hS₂_notin_E : S₂ ∉ E := by
            intro h
            have h1 := (Finset.mem_erase.mp h).1; have h2 := (Finset.mem_erase.mp h).2
            exact hμSB (measure_mono_null (Set.disjoint_iff_inter_eq_empty.mp
              (P.pairwiseDisjoint h2 hS_mem h1) ▸ Set.subset_inter Subset.rfl Set.sdiff_subset)
              (measure_empty))
          have hE_disj_S : Disjoint E ({B, S₂} : Finset (Set α)) := by
            rw [Finset.disjoint_left]; intro x hx hx2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
            rcases hx2 with rfl | rfl; exact hB_notin_E hx; exact hS₂_notin_E hx
          have hE_disj_S_single : Disjoint E ({S} : Finset (Set α)) := by
            rw [Finset.disjoint_left]; intro x hx hx2
            simp only [Finset.mem_singleton] at hx2; rw [hx2] at hx; exact hS_notin_E hx
          have hQ_parts : Q.parts = E ∪ ({B, S₂} : Finset (Set α)) := by
            simp only [Q, MeasurablePartition.splitPart, hE_def, hS₂_def_local]
          have hQ_meas : ∀ T ∈ Q.parts, MeasurableSet T := Q.measurable_parts
          have h_eR_symm : ∀ A' B' : Set α, MeasurableSet A' → MeasurableSet B' →
              energyRect W A' B' = energyRect W B' A' := by
            intro A' B' hA' hB'; unfold energyRect
            rw [rectAverage_symm W A' B' hA' hB']; ring
          have h_split_all : ∀ T, MeasurableSet T →
              energyRect W B T + energyRect W S₂ T - energyRect W S T =
              (μ T).toReal * (μ B).toReal * (μ S₂).toReal / (μ S).toReal *
                (rectAverage W B T - rectAverage W S₂ T) ^ 2 := by
            intro T hT_meas
            by_cases hμT : μ T = 0
            · simp only [energyRect, show (μ T).toReal = 0 from by simp [hμT], zero_mul,
                mul_zero, add_zero, sub_zero, zero_div]
            · exact energy_rect_split W S T B hS_meas hT_meas hB_meas hB_sub hμS hμT hμB hμSB
          have h_col_nonneg : ∀ U, MeasurableSet U →
              energyRect W U B + energyRect W U S₂ - energyRect W U S ≥ 0 := by
            intro U hU_meas
            rw [h_eR_symm U B hU_meas hB_meas, h_eR_symm U S₂ hU_meas hS₂_meas,
              h_eR_symm U S hU_meas hS_meas]
            have := h_split_all U hU_meas
            linarith [mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg
              (show (0 : ℝ) ≤ (μ U).toReal from ENNReal.toReal_nonneg)
              (show (0 : ℝ) ≤ (μ B).toReal from ENNReal.toReal_nonneg))
              (show (0 : ℝ) ≤ (μ S₂).toReal from ENNReal.toReal_nonneg))
              (show (0 : ℝ) ≤ (μ S).toReal from ENNReal.toReal_nonneg))
              (sq_nonneg (rectAverage W B U - rectAverage W S₂ U))]
          set g : Set α → ℝ := fun T => Q.parts.sum (fun U => energyRect W U T) with hg_def
          have h_energy_Q : energy W Q = Q.parts.sum g := by
            show Q.parts.sum (fun S => Q.parts.sum (fun T =>
              (μ S).toReal * (μ T).toReal * (rectAverage W S T) ^ 2)) =
              Q.parts.sum (fun T => Q.parts.sum (fun U =>
              (μ U).toReal * (μ T).toReal * (rectAverage W U T) ^ 2))
            exact Finset.sum_comm
          have h_energy_P : energy W P = P.parts.sum (fun T =>
              P.parts.sum (fun U => energyRect W U T)) := by
            show P.parts.sum (fun S => P.parts.sum (fun T =>
              (μ S).toReal * (μ T).toReal * (rectAverage W S T) ^ 2)) =
              P.parts.sum (fun T => P.parts.sum (fun U =>
              (μ U).toReal * (μ T).toReal * (rectAverage W U T) ^ 2))
            exact Finset.sum_comm
          have h_inner : ∀ T' ∈ P.parts,
              Q.parts.sum (fun U => energyRect W U T') =
              P.parts.sum (fun U => energyRect W U T') +
              (μ T').toReal * (μ B).toReal * (μ S₂).toReal / (μ S).toReal *
                (rectAverage W B T' - rectAverage W S₂ T') ^ 2 := by
            intro T' hT'
            have hT'_meas := P.measurableSet_part hT'
            rw [hQ_parts, Finset.sum_union hE_disj_S, Finset.sum_insert (show B ∉ ({S₂} : Finset _) by simp [hB_ne_S₂]),
                Finset.sum_singleton]
            rw [hP_eq, Finset.sum_union hE_disj_S_single, Finset.sum_singleton]
            linarith [h_split_all T' hT'_meas]
          have h_step_B : P.parts.sum g = energy W P +
              P.parts.sum (fun T' => (μ T').toReal * (μ B).toReal * (μ S₂).toReal /
                (μ S).toReal * (rectAverage W B T' - rectAverage W S₂ T') ^ 2) := by
            rw [h_energy_P, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun T' hT' => h_inner T' hT')
          have h_energy_decomp : energy W Q = P.parts.sum g + (g B + g S₂ - g S) := by
            rw [h_energy_Q, hQ_parts, Finset.sum_union hE_disj_S, Finset.sum_insert (show B ∉ ({S₂} : Finset _) by simp [hB_ne_S₂]),
                Finset.sum_singleton]
            rw [show P.parts.sum g = (E.sum g) + g S from by
              rw [hP_eq, Finset.sum_union hE_disj_S_single, Finset.sum_singleton]]
            ring
          have h_col_sum : g B + g S₂ - g S =
              Q.parts.sum (fun U => energyRect W U B + energyRect W U S₂ - energyRect W U S) := by
            simp only [hg_def]; rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          have hB_in_Q : B ∈ Q.parts := by
            simp only [Q, MeasurablePartition.splitPart]
            exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
          have h_B_col_term : energyRect W B B + energyRect W B S₂ - energyRect W B S > 0 := by
            rw [h_eR_symm B S₂ hB_meas hS₂_meas, h_eR_symm B S hB_meas hS_meas]
            linarith [h_delta_col_B]
          have h_col_ge : g B + g S₂ - g S > 0 := by
            rw [h_col_sum]
            have h_nonneg : ∀ U ∈ Q.parts,
                0 ≤ energyRect W U B + energyRect W U S₂ - energyRect W U S := by
              intro U hU
              linarith [h_col_nonneg U (hQ_meas U hU)]
            linarith [(Finset.sum_pos_iff_of_nonneg h_nonneg).mpr ⟨B, hB_in_Q, by linarith⟩]
          rw [h_energy_decomp, h_step_B]
          linarith [h_corr_nonneg]
      ·
        have h_good_cut : ∃ B : Set α, MeasurableSet B ∧ B ⊆ T ∧ μ B ≠ 0 ∧ μ (T \ B) ≠ 0 ∧
            ∫ x in S, (tAverage W B x - c) ^ 2 ∂μ > 0 := by
          by_contra h_neg
          push Not at h_neg
          have h_tAvg_eq : ∀ B : Set α, MeasurableSet B → B ⊆ T → μ B ≠ 0 → μ (T \ B) ≠ 0 →
              tAverage W B =ᵐ[μ.restrict S] fun _ => c := by
            intro B hB_meas hB_sub hμB hμTB
            have h_le := h_neg B hB_meas hB_sub hμB hμTB
            have h_ge : ∫ x in S, (tAverage W B x - c) ^ 2 ∂μ ≥ 0 :=
              setIntegral_nonneg_of_ae_restrict (ae_of_all _ (fun _ => sq_nonneg _))
            have h_eq : ∫ x in S, (tAverage W B x - c) ^ 2 ∂μ = 0 := le_antisymm h_le h_ge
            have h_nonneg : 0 ≤ᵐ[μ.restrict S] fun x => (tAverage W B x - c) ^ 2 :=
              ae_of_all _ (fun _ => sq_nonneg _)
            have h_int : IntegrableOn (fun x => (tAverage W B x - c) ^ 2) S μ := by
              apply Measure.integrableOn_of_bounded (measure_lt_top μ S).ne
              · exact ((tAverage_measurable W B hB_meas).sub measurable_const).pow_const 2
                  |>.aestronglyMeasurable
              · filter_upwards [ae_restrict_of_ae (tAverage_ae_mem_Icc W B hB_meas)] with x hx
                simp only [Real.norm_eq_abs]
                have hc_mem := rectAverage_mem_Icc W S T hS_meas hT_meas
                calc |((tAverage W B x) - c) ^ 2|
                    = ((tAverage W B x) - c) ^ 2 := abs_of_nonneg (sq_nonneg _)
                  _ ≤ 1 := by nlinarith [hx.1, hx.2, hc_mem.1, hc_mem.2]
            have h_ae_zero := (setIntegral_eq_zero_iff_of_nonneg_ae h_nonneg h_int).mp h_eq
            filter_upwards [h_ae_zero] with x hx
            simp only [Pi.zero_apply] at hx
            linarith [sq_eq_zero_iff.mp hx]
          have h_W_ae_ae := Measure.ae_ae_of_ae_prod W.ae_mem_Icc
          have h_slice_int : ∀ᵐ x ∂μ, ∀ B' : Set α, MeasurableSet B' →
              IntegrableOn (fun y => W.toAEEqFun (x, y)) B' μ := by
            filter_upwards [h_W_ae_ae,
              AEStronglyMeasurable.prodMk_left W.toAEEqFun.aestronglyMeasurable]
              with x hx hx_meas
            intro B' hB'_meas
            exact Measure.integrableOn_of_bounded (M := 1) (measure_lt_top μ B').ne hx_meas
              (by filter_upwards [ae_restrict_of_ae hx] with y hy
                  simp only [Real.norm_eq_abs, abs_le]
                  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
          have h_T_inner_zero :
              (fun x => ∫ y in T, (W.toAEEqFun (x, y) - c) ∂μ) =ᵐ[μ.restrict S] 0 := by
            filter_upwards [h_tAvg_T_ae, ae_restrict_of_ae h_slice_int] with x hx hx_int
            simp only [Pi.zero_apply]
            unfold tAverage at hx
            simp only [hμT, dif_neg, not_false_eq_true] at hx
            have h1 : ∫ y in T, W.toAEEqFun (x, y) ∂μ = c * (μ T).toReal := by
              field_simp [ne_of_gt hμT_real_pos] at hx ⊢; linarith
            rw [integral_sub (hx_int T hT_meas)
                (integrableOn_const (measure_lt_top μ T).ne)]
            rw [h1, setIntegral_const]; simp [Measure.real]; ring
          have h_inner_zero : ∀ B' : Set α, MeasurableSet B' → B' ⊆ T →
              (fun x => ∫ y in B', (W.toAEEqFun (x, y) - c) ∂μ) =ᵐ[μ.restrict S] 0 := by
            intro B' hB'_meas hB'_sub
            by_cases hμB' : μ B' = 0
            ·
              filter_upwards with x; simp only [Pi.zero_apply]
              exact setIntegral_measure_zero _ hμB'
            · by_cases hμTB' : μ (T \ B') = 0
              ·
                have h_ae_eq : B' =ᵐ[μ] T :=
                  ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr hB'_sub], hμTB'⟩
                filter_upwards [h_T_inner_zero] with x hx
                simp only [Pi.zero_apply] at hx ⊢
                rwa [setIntegral_congr_set h_ae_eq]
              ·
                have h_ae := h_tAvg_eq B' hB'_meas hB'_sub hμB' hμTB'
                have hμB'_pos : (0 : ℝ) < (μ B').toReal :=
                  ENNReal.toReal_pos hμB' (measure_lt_top μ B').ne
                filter_upwards [h_ae, ae_restrict_of_ae h_slice_int] with x hx hx_int
                simp only [Pi.zero_apply]
                unfold tAverage at hx
                simp only [hμB', dif_neg, not_false_eq_true] at hx
                have h1 : ∫ y in B', W.toAEEqFun (x, y) ∂μ = c * (μ B').toReal := by
                  field_simp [ne_of_gt hμB'_pos] at hx ⊢; linarith
                rw [integral_sub (hx_int B' hB'_meas)
                    (integrableOn_const (measure_lt_top μ B').ne)]
                rw [h1, setIntegral_const]; simp [Measure.real]; ring
          set ν := (μ.restrict S).prod (μ.restrict T) with hν_def
          have h_rect_bochner_zero : ∀ A B : Set α, MeasurableSet A → MeasurableSet B →
              ∫ p in A ×ˢ B, (W.toAEEqFun p - c) ∂ν = 0 := by
            intro A B hA_meas hB_meas
            rw [hν_def, Measure.prod_restrict]
            rw [Measure.restrict_restrict (hA_meas.prod hB_meas)]
            rw [Set.prod_inter_prod]
            have h_int : IntegrableOn (fun p => W.toAEEqFun p - c)
                ((A ∩ S) ×ˢ (B ∩ T)) (μ.prod μ) := by
              have h_meas_prod : (μ.prod μ) ((A ∩ S) ×ˢ (B ∩ T)) ≠ ⊤ := by
                rw [Measure.prod_prod (A ∩ S) (B ∩ T)]
                exact (ENNReal.mul_lt_top (measure_lt_top μ (A ∩ S))
                    (measure_lt_top μ (B ∩ T))).ne
              apply Measure.integrableOn_of_bounded (M := 1) h_meas_prod
              · exact (W.toAEEqFun.measurable.sub measurable_const).aestronglyMeasurable
              · filter_upwards [ae_restrict_of_ae W.ae_mem_Icc] with p hp
                simp only [Real.norm_eq_abs, abs_le]
                have hc_mem := rectAverage_mem_Icc W S T hS_meas hT_meas
                constructor <;> nlinarith [hp.1, hp.2, hc_mem.1, hc_mem.2]
            rw [setIntegral_prod _ h_int]
            have h_inner_ae := h_inner_zero (B ∩ T)
              (hB_meas.inter hT_meas) Set.inter_subset_right
            have h_ae_AS : (fun x => ∫ y in B ∩ T, (W.toAEEqFun (x, y) - c) ∂μ)
                =ᵐ[μ.restrict (A ∩ S)] 0 :=
              h_inner_ae.filter_mono (ae_mono (Measure.restrict_mono Set.inter_subset_right le_rfl))
            exact integral_eq_zero_of_ae h_ae_AS
          have h_ae_zero : (fun p => W.toAEEqFun p - c) =ᵐ[ν] 0 := by
            have h_f_int : Integrable (fun p => W.toAEEqFun p - c) ν := by
              rw [hν_def, Measure.prod_restrict]
              apply Measure.integrableOn_of_bounded (M := 1)
              · rw [Measure.prod_prod S T]
                exact (ENNReal.mul_lt_top (measure_lt_top μ S) (measure_lt_top μ T)).ne
              · exact (W.toAEEqFun.measurable.sub measurable_const).aestronglyMeasurable
              · filter_upwards [ae_restrict_of_ae W.ae_mem_Icc] with p hp
                simp only [Real.norm_eq_abs, abs_le]
                have hc_mem := rectAverage_mem_Icc W S T hS_meas hT_meas
                constructor <;> nlinarith [hp.1, hp.2, hc_mem.1, hc_mem.2]
            have h_total : ∫ p, (W.toAEEqFun p - c) ∂ν = 0 := by
              have := h_rect_bochner_zero Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
              simp [Set.univ_prod_univ] at this; exact this
            apply h_f_int.ae_eq_zero_of_forall_setIntegral_eq_zero
            intro E hE _
            set C := {s : Set α | MeasurableSet s}
            have h_gen : (inferInstance : MeasurableSpace (α × α)) =
                MeasurableSpace.generateFrom (Set.image2 (· ×ˢ ·) C C) :=
              (generateFrom_eq_prod
                MeasurableSpace.generateFrom_measurableSet
                MeasurableSpace.generateFrom_measurableSet
                isCountablySpanning_measurableSet isCountablySpanning_measurableSet).symm
            have h_pi : IsPiSystem (Set.image2 (· ×ˢ ·) C C) :=
              IsPiSystem.prod
                (fun _ ha _ hb _ => MeasurableSet.inter ha hb)
                (fun _ ha _ hb _ => MeasurableSet.inter ha hb)
            exact MeasurableSpace.induction_on_inter h_gen h_pi
              (by simp only [Measure.restrict_empty, integral_zero_measure])
              (fun E' hE' => by
                obtain ⟨A, hA, B, hB, rfl⟩ := Set.mem_image2.mp hE'
                exact h_rect_bochner_zero A B hA hB)
              (fun E' hE'_meas hE'_zero => by
                have := integral_add_compl hE'_meas h_f_int; linarith)
              (fun s hs_disj hs_meas hs_zero => by
                rw [integral_iUnion hs_meas hs_disj h_f_int.integrableOn]; simp [hs_zero])
              E hE
          have h_sq_zero : ∫ x in S, (∫ y in T, (W.toAEEqFun (x, y) - c) ^ 2 ∂μ) ∂μ = 0 := by
            have h_sq_ae : (fun p => (W.toAEEqFun p - c) ^ 2) =ᵐ[ν] 0 := by
              filter_upwards [h_ae_zero] with p hp
              simp only [Pi.zero_apply] at hp ⊢; rw [hp]; ring
            have h_int : Integrable (fun p => (W.toAEEqFun p - c) ^ 2) ν := by
              rw [hν_def, Measure.prod_restrict]
              apply Measure.integrableOn_of_bounded (M := 1)
              · rw [Measure.prod_prod S T]
                exact (ENNReal.mul_lt_top (measure_lt_top μ S) (measure_lt_top μ T)).ne
              · exact (W.toAEEqFun.measurable.sub measurable_const).pow_const 2
                  |>.aestronglyMeasurable
              · filter_upwards [ae_restrict_of_ae W.ae_mem_Icc] with p hp
                simp only [Real.norm_eq_abs]
                rw [abs_of_nonneg (sq_nonneg _)]
                have hc_mem := rectAverage_mem_Icc W S T hS_meas hT_meas
                nlinarith [hp.1, hp.2, hc_mem.1, hc_mem.2]
            have h_int_zero : ∫ p, (W.toAEEqFun p - c) ^ 2 ∂ν = 0 :=
              integral_eq_zero_of_ae h_sq_ae
            rw [show ∫ x in S, (∫ y in T, (W.toAEEqFun (x, y) - c) ^ 2 ∂μ) ∂μ =
                ∫ p, (W.toAEEqFun p - c) ^ 2 ∂ν from
              (integral_prod _ h_int).symm]
            exact h_int_zero
          linarith
        obtain ⟨A, hA_meas, hA_sub, hμA, hμTA, hIA_pos⟩ := h_good_cut
        have h_one_pos : ∫ x in S, (tAverage W A x - c) ^ 2 ∂μ > 0 ∨
            ∫ x in S, (tAverage W (T \ A) x - c) ^ 2 ∂μ > 0 := Or.inl hIA_pos
        have h_rectAvg_eq_c : ∀ A' : Set α, MeasurableSet A' → A' ⊆ T → μ A' ≠ 0 →
            rectAverage W S A' = c := by
          intro A' hA'_meas hA'_sub hμA'
          rw [rectAverage_symm W S A' hS_meas hA'_meas]
          have h := tAverage_integral_eq_rectAverage W A' S hA'_meas hS_meas hμA' hμS
          rw [← h]
          have hμA'_top : μ A' ≠ ⊤ := (measure_lt_top μ A').ne
          have hμA'_pos : (0 : ℝ) < (μ A').toReal := ENNReal.toReal_pos hμA' hμA'_top
          have h_int_c : ∫ y in A', tAverage W S y ∂μ = c * (μ A').toReal := by
            have h_ae_c := h_tAvg_S_ae
            have h_ae_A' : tAverage W S =ᵐ[μ.restrict A'] fun _ => c :=
              h_ae_c.filter_mono (ae_mono (Measure.restrict_mono hA'_sub le_rfl))
            calc ∫ y in A', tAverage W S y ∂μ
                = ∫ y in A', c ∂μ := integral_congr_ae h_ae_A'
              _ = c * (μ A').toReal := by
                  rw [setIntegral_const, smul_eq_mul]; simp [Measure.real]; ring
          rw [h_int_c]
          field_simp [ne_of_gt hμA'_pos]
        suffices h_main : ∀ B : Set α, MeasurableSet B → B ⊆ T → μ B ≠ 0 → μ (T \ B) ≠ 0 →
            ∫ x in S, (tAverage W B x - c) ^ 2 ∂μ > 0 →
            ∃ Q : MeasurablePartition α μ,
              Refines Q P ∧ Q.parts.card ≤ 2 * P.parts.card ∧
              energy W Q > energy W P by
          rcases h_one_pos with hIA_pos | hITA_pos
          · exact h_main A hA_meas hA_sub hμA hμTA hIA_pos
          · exact h_main (T \ A) (hT_meas.diff hA_meas) Set.sdiff_subset hμTA
              (by rwa [Set.sdiff_sdiff_cancel_left hA_sub]) hITA_pos
        intro B hB_meas hB_sub hμB hμTB hI_B_pos
        let Q₁ := MeasurablePartition.splitPart P T hT_mem B hB_meas hB_sub hμB hμTB
        have hQ₁_refines : Refines Q₁ P :=
          MeasurablePartition.splitPart_refines P T hT_mem B hB_meas hB_sub hμB hμTB
        have hQ₁_card : Q₁.parts.card ≤ P.parts.card + 1 :=
          MeasurablePartition.splitPart_card P T hT_mem B hB_meas hB_sub hμB hμTB
        have hQ₁_energy : energy W Q₁ ≥ energy W P := by
          have := energy_splitPart_ge W P T hT_mem B hB_meas hB_sub hμB hμTB
          linarith [Finset.sum_nonneg (fun V _ =>
            mul_nonneg (div_nonneg
              (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) (sq_nonneg _) : ∀ V ∈ P.parts,
              (0 : ℝ) ≤ (μ V).toReal * (μ B).toReal * (μ (T \ B)).toReal / (μ T).toReal *
                (rectAverage W B V - rectAverage W (T \ B) V) ^ 2)]
        have hS_in_Q₁ : S ∈ Q₁.parts := by
          classical
          simp only [Q₁, MeasurablePartition.splitPart]
          exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hST, hS_mem⟩)
        have hB_in_Q₁ : B ∈ Q₁.parts := by
          classical
          simp only [Q₁, MeasurablePartition.splitPart]
          exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        set I_B := ∫ x in S, (tAverage W B x - c) ^ 2 ∂μ with hI_B_def
        set ε₁ := Real.sqrt (2 * I_B / (μ S).toReal) with hε₁_def
        have hε₁_pos : ε₁ > 0 :=
          Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hI_B_pos) hμS_real_pos)
        have h_rect_S_B : rectAverage W S B = c := h_rectAvg_eq_c B hB_meas hB_sub hμB
        have h_var_B : ∫ x in S, (tAverage W B x - rectAverage W S B) ^ 2 ∂μ ≥
            ε₁ ^ 2 / 2 * (μ S).toReal := by
          rw [h_rect_S_B, hε₁_def,
            Real.sq_sqrt (le_of_lt (div_pos (mul_pos two_pos hI_B_pos) hμS_real_pos))]
          rw [← hI_B_def, ge_iff_le, ← sub_nonneg]
          have : (μ S).toReal ≠ 0 := ne_of_gt hμS_real_pos
          field_simp; linarith [hI_B_pos, hμS_real_pos]
        set f_B := tAverage W B with hf_B_def
        have hf_B_meas : Measurable f_B := tAverage_measurable W B hB_meas
        have hc_B_mean : rectAverage W S B =
            (μ S).toReal⁻¹ * ∫ x in S, f_B x ∂μ := by
          rw [hf_B_def]
          exact (tAverage_integral_eq_rectAverage W S B hS_meas hB_meas hμS hμB).symm
        have hf_B_int : IntegrableOn f_B S μ := by
          apply Measure.integrableOn_of_bounded (measure_lt_top μ S).ne
          · exact hf_B_meas.aestronglyMeasurable
          · filter_upwards [ae_restrict_of_ae (tAverage_ae_mem_Icc W B hB_meas)] with x hx
            show ‖f_B x‖ ≤ 1
            rw [hf_B_def, Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        set ε₁' := ε₁ / Real.sqrt 2 with hε₁'_def
        have hε₁'_pos : ε₁' > 0 := div_pos hε₁_pos (Real.sqrt_pos.mpr (by norm_num))
        have h_var_B' : ∫ x in S, (f_B x - rectAverage W S B) ^ 2 ∂μ ≥
            ε₁' ^ 2 * (μ S).toReal := by
          have h_eq : ε₁' ^ 2 = ε₁ ^ 2 / 2 := by
            rw [hε₁'_def, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          rw [h_eq]; exact h_var_B
        obtain ⟨S₁, hS₁_meas, hS₁_sub, hμS₁, hμS₂, h_avg_diff⟩ :=
          exists_variance_cut f_B S hS_meas hf_B_meas hf_B_int hμS
            (rectAverage W S B) hc_B_mean ε₁' hε₁'_pos h_var_B'
        let Q₂ := MeasurablePartition.splitPart Q₁ S hS_in_Q₁ S₁ hS₁_meas hS₁_sub hμS₁ hμS₂
        use Q₂
        refine ⟨?_, ?_, ?_⟩
        · exact Refines.trans hQ₁_refines
            (MeasurablePartition.splitPart_refines Q₁ S hS_in_Q₁ S₁ hS₁_meas hS₁_sub hμS₁ hμS₂)
        · have hQ₂_card : Q₂.parts.card ≤ Q₁.parts.card + 1 :=
            MeasurablePartition.splitPart_card Q₁ S hS_in_Q₁ S₁ hS₁_meas hS₁_sub hμS₁ hμS₂
          have hP_card_ge_2 : 2 ≤ P.parts.card :=
            Finset.one_lt_card.mpr ⟨S, hS_mem, T, hT_mem, hST⟩
          omega
        ·
          have h_ge := energy_splitPart_ge W Q₁ S hS_in_Q₁ S₁ hS₁_meas hS₁_sub hμS₁ hμS₂
          set S₂ := S \ S₁ with hS₂_def_local
          have hS₂_meas_local : MeasurableSet S₂ := hS_meas.diff hS₁_meas
          have hμS₁_top : μ S₁ ≠ ⊤ := (measure_lt_top μ S₁).ne
          have hμS₂_top : μ S₂ ≠ ⊤ := (measure_lt_top μ S₂).ne
          have hμS₁_real_pos : 0 < (μ S₁).toReal := ENNReal.toReal_pos hμS₁ hμS₁_top
          have hμS₂_real_pos : 0 < (μ S₂).toReal := ENNReal.toReal_pos hμS₂ hμS₂_top
          have hμB_top : μ B ≠ ⊤ := (measure_lt_top μ B).ne
          have hμB_real_pos : 0 < (μ B).toReal := ENNReal.toReal_pos hμB hμB_top
          set c₁ := (μ S₁).toReal⁻¹ * ∫ x in S₁, f_B x ∂μ with hc₁_def
          set c₂ := (μ S₂).toReal⁻¹ * ∫ x in S₂, f_B x ∂μ with hc₂_def
          have hc₁_rect : c₁ = rectAverage W S₁ B :=
            tAverage_integral_eq_rectAverage W S₁ B hS₁_meas hB_meas hμS₁ hμB
          have hc₂_rect : c₂ = rectAverage W S₂ B :=
            tAverage_integral_eq_rectAverage W S₂ B hS₂_meas_local hB_meas hμS₂ hμB
          have h_S_union : S = S₁ ∪ S₂ := by
            rw [hS₂_def_local, Set.union_sdiff_cancel hS₁_sub]
          have h_disj : Disjoint S₁ S₂ := by
            rw [hS₂_def_local]; exact Set.disjoint_sdiff_right
          have hμ_add : (μ S).toReal = (μ S₁).toReal + (μ S₂).toReal := by
            rw [h_S_union, measure_union h_disj hS₂_meas_local]
            exact ENNReal.toReal_add hμS₁_top hμS₂_top
          have h_int_add : ∫ x in S, f_B x ∂μ =
              ∫ x in S₁, f_B x ∂μ + ∫ x in S₂, f_B x ∂μ := by
            rw [h_S_union]
            exact setIntegral_union h_disj hS₂_meas_local
              (hf_B_int.mono hS₁_sub le_rfl) (hf_B_int.mono Set.sdiff_subset le_rfl)
          have hc_B_weighted : rectAverage W S B =
              ((μ S₁).toReal * c₁ + (μ S₂).toReal * c₂) / (μ S).toReal := by
            rw [hc_B_mean, h_int_add, hc₁_def, hc₂_def]
            field_simp [ne_of_gt hμS₁_real_pos, ne_of_gt hμS₂_real_pos,
              ne_of_gt hμS_real_pos]
          have h_c1_c : c₁ - rectAverage W S B =
              (μ S₂).toReal / (μ S).toReal * (c₁ - c₂) := by
            rw [hc_B_weighted, hμ_add]
            field_simp [ne_of_gt hμS_real_pos]; ring
          have h_c2_c : c₂ - rectAverage W S B =
              -(μ S₁).toReal / (μ S).toReal * (c₁ - c₂) := by
            rw [hc_B_weighted, hμ_add]
            field_simp [ne_of_gt hμS_real_pos]; ring
          have h_diff_bound : |c₁ - c₂| ≥ ε₁' / 2 := by
            rcases h_avg_diff with h1 | h2
            · rw [h_c1_c] at h1
              have h_ratio_le : (μ S₂).toReal / (μ S).toReal ≤ 1 := by
                rw [div_le_one hμS_real_pos, hμ_add]; linarith
              have h_ratio_pos : 0 < (μ S₂).toReal / (μ S).toReal :=
                div_pos hμS₂_real_pos hμS_real_pos
              rw [abs_mul, abs_of_pos h_ratio_pos] at h1
              calc |c₁ - c₂| ≥ (μ S₂).toReal / (μ S).toReal * |c₁ - c₂| := by
                    nlinarith [abs_nonneg (c₁ - c₂)]
                _ ≥ ε₁' / 2 := h1
            · rw [h_c2_c] at h2
              have h_ratio_le : (μ S₁).toReal / (μ S).toReal ≤ 1 := by
                rw [div_le_one hμS_real_pos, hμ_add]; linarith
              have h_ratio_pos : 0 < (μ S₁).toReal / (μ S).toReal :=
                div_pos hμS₁_real_pos hμS_real_pos
              have h_abs_eq : |-(μ S₁).toReal / (μ S).toReal * (c₁ - c₂)| =
                  (μ S₁).toReal / (μ S).toReal * |c₁ - c₂| := by
                rw [neg_div, neg_mul, abs_neg, abs_mul, abs_of_pos h_ratio_pos]
              rw [h_abs_eq] at h2
              calc |c₁ - c₂| ≥ (μ S₁).toReal / (μ S).toReal * |c₁ - c₂| := by
                    nlinarith [abs_nonneg (c₁ - c₂)]
                _ ≥ ε₁' / 2 := h2
          have h_sq_diff : (c₁ - c₂) ^ 2 ≥ (ε₁' / 2) ^ 2 := by
            calc (c₁ - c₂) ^ 2 = |c₁ - c₂| ^ 2 := by rw [sq_abs]
              _ ≥ (ε₁' / 2) ^ 2 := by
                apply sq_le_sq'; · linarith [abs_nonneg (c₁ - c₂), hε₁'_pos]
                · exact h_diff_bound
          have h_rect_eq₁ : rectAverage W S₁ B = c₁ := hc₁_rect.symm
          have h_rect_eq₂ : rectAverage W (S \ S₁) B = c₂ := hc₂_rect.symm
          have h_B_term_pos : (μ B).toReal * (μ S₁).toReal * (μ (S \ S₁)).toReal /
              (μ S).toReal * (rectAverage W S₁ B - rectAverage W (S \ S₁) B) ^ 2 > 0 := by
            rw [h_rect_eq₁, h_rect_eq₂]
            apply mul_pos
            · apply div_pos
              · exact mul_pos (mul_pos hμB_real_pos hμS₁_real_pos) hμS₂_real_pos
              · exact hμS_real_pos
            · linarith [sq_nonneg (ε₁' / 2), sq_pos_of_pos hε₁'_pos]
          have h_sum_pos : Q₁.parts.sum (fun U => (μ U).toReal * (μ S₁).toReal *
              (μ (S \ S₁)).toReal / (μ S).toReal *
              (rectAverage W S₁ U - rectAverage W (S \ S₁) U) ^ 2) > 0 := by
            have h_nonneg : ∀ U ∈ Q₁.parts, 0 ≤ (μ U).toReal * (μ S₁).toReal *
                (μ (S \ S₁)).toReal / (μ S).toReal *
                (rectAverage W S₁ U - rectAverage W (S \ S₁) U) ^ 2 := by
              intro U _
              apply mul_nonneg
              · apply div_nonneg
                · exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                    ENNReal.toReal_nonneg
                · exact ENNReal.toReal_nonneg
              · exact sq_nonneg _
            exact (Finset.sum_pos_iff_of_nonneg h_nonneg).mpr ⟨B, hB_in_Q₁, h_B_term_pos⟩
          linarith [h_ge, hQ₁_energy]
theorem energy_increment (W : Graphon α μ) (P : MeasurablePartition α μ)
    (ε : ℝ) (hε : ε > 0)
    (h_bad : ∃ S ∈ P.parts, ∃ T ∈ P.parts, μ S ≠ 0 ∧ μ T ≠ 0 ∧
      ∫ p in S ×ˢ T, (W.toAEEqFun p - rectAverage W S T) ^ 2 ∂(μ.prod μ) ≥
        ε ^ 2 * (μ S).toReal * (μ T).toReal) :
    ∃ Q : MeasurablePartition α μ,
      Refines Q P ∧ Q.parts.card ≤ 2 * P.parts.card ∧
      energy W Q > energy W P := by
  obtain ⟨S, hS_mem, T, hT_mem, hμS_pos, hμT_pos, h_defect⟩ := h_bad
  have hS_meas : MeasurableSet S := P.measurableSet_part hS_mem
  have hT_meas : MeasurableSet T := P.measurableSet_part hT_mem
  have hμS_top : μ S ≠ ⊤ := (measure_lt_top μ S).ne
  have hμT_top : μ T ≠ ⊤ := (measure_lt_top μ T).ne
  have hμS_real_pos : (0 : ℝ) < (μ S).toReal := ENNReal.toReal_pos hμS_pos hμS_top
  have hμT_real_pos : (0 : ℝ) < (μ T).toReal := ENNReal.toReal_pos hμT_pos hμT_top
  set W_T := tAverage W T with hW_T_def
  set W_S := tAverage W S with hW_S_def
  set c := rectAverage W S T with hc_def
  set A_T := ∫ x in S, (∫ y in T, (W.toAEEqFun (x, y) - W_T x) ^ 2 ∂μ) ∂μ with hA_T_def
  set B_T := ∫ x in S, (W_T x - c) ^ 2 ∂μ with hB_T_def
  set defect := ∫ p in S ×ˢ T, (W.toAEEqFun p - c) ^ 2 ∂(μ.prod μ) with hdefect_def
  have h_decomp : defect = A_T + (μ T).toReal * B_T := by
    rw [hdefect_def, hA_T_def, hB_T_def, hW_T_def, hc_def]
    exact defect_eq_within_plus_between W S T hS_meas hT_meas hμS_pos hμT_pos
  have h_case_split : (μ T).toReal * B_T ≥ ε ^ 2 / 2 * (μ S).toReal * (μ T).toReal ∨
                      A_T ≥ ε ^ 2 / 2 * (μ S).toReal * (μ T).toReal := by
    have h_sum : A_T + (μ T).toReal * B_T ≥ ε ^ 2 * (μ S).toReal * (μ T).toReal := by
      rw [← h_decomp]; exact h_defect
    have hA_T_nonneg : A_T ≥ 0 := by
      apply setIntegral_nonneg_of_ae_restrict
      apply ae_of_all; intro x
      exact setIntegral_nonneg_of_ae_restrict (ae_of_all _ (fun _ => sq_nonneg _))
    have hB_T_nonneg : B_T ≥ 0 := setIntegral_nonneg_of_ae_restrict (ae_of_all _ (fun _ => sq_nonneg _))
    have hμTB_T_nonneg : (μ T).toReal * B_T ≥ 0 := mul_nonneg (le_of_lt hμT_real_pos) hB_T_nonneg
    by_contra h_neg
    push Not at h_neg
    obtain ⟨h1, h2⟩ := h_neg
    have h_upper : A_T + (μ T).toReal * B_T <
        ε ^ 2 / 2 * (μ S).toReal * (μ T).toReal + ε ^ 2 / 2 * (μ S).toReal * (μ T).toReal := by
      calc A_T + (μ T).toReal * B_T
          < ε ^ 2 / 2 * (μ S).toReal * (μ T).toReal + (μ T).toReal * B_T := by linarith
        _ < ε ^ 2 / 2 * (μ S).toReal * (μ T).toReal + ε ^ 2 / 2 * (μ S).toReal * (μ T).toReal := by linarith
    have h_half : ε ^ 2 / 2 * (μ S).toReal * (μ T).toReal + ε ^ 2 / 2 * (μ S).toReal * (μ T).toReal =
                  ε ^ 2 * (μ S).toReal * (μ T).toReal := by ring
    have h_contra : defect < ε ^ 2 * (μ S).toReal * (μ T).toReal := by
      calc defect = A_T + (μ T).toReal * B_T := h_decomp
        _ < ε ^ 2 / 2 * (μ S).toReal * (μ T).toReal + ε ^ 2 / 2 * (μ S).toReal * (μ T).toReal := h_upper
        _ = ε ^ 2 * (μ S).toReal * (μ T).toReal := h_half
    linarith [h_defect]
  rcases h_case_split with h_split_S | h_split_T
  ·
    have h_var : B_T ≥ ε ^ 2 / 2 * (μ S).toReal := by
      have : (μ T).toReal * B_T ≥ ε ^ 2 / 2 * (μ S).toReal * (μ T).toReal := h_split_S
      have hB_T_nonneg : B_T ≥ 0 := setIntegral_nonneg_of_ae_restrict (ae_of_all _ (fun _ => sq_nonneg _))
      nlinarith [sq_nonneg ε, hμT_real_pos, hμS_real_pos]
    have h_var_unfolded : ∫ x in S, (tAverage W T x - rectAverage W S T) ^ 2 ∂μ ≥
        ε ^ 2 / 2 * (μ S).toReal := by
      rw [← hW_T_def, ← hc_def, ← hB_T_def]; exact h_var
    exact energy_increment_of_between_variance W P ε hε
      S hS_mem T hT_mem hS_meas hT_meas hμS_pos hμT_pos h_var_unfolded
  ·
    have h_defect_symm : defect =
        ∫ p in T ×ˢ S, (W.toAEEqFun p - rectAverage W T S) ^ 2 ∂(μ.prod μ) := by
      rw [hdefect_def, hc_def]
      exact defect_rect_symm W S T hS_meas hT_meas
    set c' := rectAverage W T S with hc'_def
    set A_S := ∫ y in T, (∫ x in S, (W.toAEEqFun (y, x) - W_S y) ^ 2 ∂μ) ∂μ with hA_S_def
    set B_S := ∫ y in T, (W_S y - c') ^ 2 ∂μ with hB_S_def
    have h_decomp_TS : ∫ p in T ×ˢ S, (W.toAEEqFun p - c') ^ 2 ∂(μ.prod μ) =
        A_S + (μ S).toReal * B_S := by
      rw [hA_S_def, hB_S_def, hW_S_def, hc'_def]
      exact defect_eq_within_plus_between W T S hT_meas hS_meas hμT_pos hμS_pos
    have h_defect_eq_sym : defect = A_S + (μ S).toReal * B_S := by
      rw [h_defect_symm]; exact h_decomp_TS
    have hA_S_nonneg : A_S ≥ 0 := by
      apply setIntegral_nonneg_of_ae_restrict
      apply ae_of_all; intro x
      exact setIntegral_nonneg_of_ae_restrict (ae_of_all _ (fun _ => sq_nonneg _))
    have hB_S_nonneg : B_S ≥ 0 := setIntegral_nonneg_of_ae_restrict (ae_of_all _ (fun _ => sq_nonneg _))
    have h_sum_sym : A_S + (μ S).toReal * B_S ≥ ε ^ 2 * (μ S).toReal * (μ T).toReal := by
      rw [← h_defect_eq_sym]; exact h_defect
    by_cases h_split_T_sym : (μ S).toReal * B_S ≥ ε ^ 2 / 2 * (μ S).toReal * (μ T).toReal
    ·
      have h_var : B_S ≥ ε ^ 2 / 2 * (μ T).toReal := by
        have : (μ S).toReal * B_S ≥ ε ^ 2 / 2 * (μ S).toReal * (μ T).toReal := h_split_T_sym
        have hB_S_nonneg : B_S ≥ 0 := setIntegral_nonneg_of_ae_restrict (ae_of_all _ (fun _ => sq_nonneg _))
        nlinarith [sq_nonneg ε, hμS_real_pos, hμT_real_pos]
      have h_var_unfolded : ∫ y in T, (tAverage W S y - rectAverage W T S) ^ 2 ∂μ ≥
          ε ^ 2 / 2 * (μ T).toReal := by
        rw [← hW_S_def, ← hc'_def, ← hB_S_def]; exact h_var
      exact energy_increment_of_between_variance W P ε hε
        T hT_mem S hS_mem hT_meas hS_meas hμT_pos hμS_pos h_var_unfolded
    · by_cases h_check_B_T : B_T ≥ ε ^ 2 / 2 * (μ S).toReal
      · have h_var_unfolded : ∫ x in S, (tAverage W T x - rectAverage W S T) ^ 2 ∂μ ≥
            ε ^ 2 / 2 * (μ S).toReal := by
          rw [← hW_T_def, ← hc_def, ← hB_T_def]; exact h_check_B_T
        exact energy_increment_of_between_variance W P ε hε
          S hS_mem T hT_mem hS_meas hT_meas hμS_pos hμT_pos h_var_unfolded
      · push Not at h_split_T_sym h_check_B_T
        have h_A_T_large : A_T ≥ ε ^ 2 / 2 * (μ S).toReal * (μ T).toReal := h_split_T
        have h_within_unfolded : ∫ x in S, (∫ y in T,
            (W.toAEEqFun (x, y) - tAverage W T x) ^ 2 ∂μ) ∂μ ≥
            ε ^ 2 / 2 * (μ S).toReal * (μ T).toReal := by
          rw [← hW_T_def, ← hA_T_def]; exact h_A_T_large
        exact energy_increment_of_within_variance W P ε hε
          S hS_mem T hT_mem hS_meas hT_meas hμS_pos hμT_pos h_within_unfolded
end Energy
end Graphon
end
