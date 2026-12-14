import Conjectures.Erdos.P1017.Graph3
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
section Regularity
variable [IsProbabilityMeasure μ]
lemma exists_bad_rect_of_defect_gt (W : Graphon α μ) (P : MeasurablePartition α μ)
    (ε : ℝ) (hε : ε > 0) (h_defect : defect W P > ε ^ 2) :
    ∃ S ∈ P.parts, ∃ T ∈ P.parts, μ S ≠ 0 ∧ μ T ≠ 0 ∧
      ∫ p in S ×ˢ T, (W.toAEEqFun p - rectAverage W S T) ^ 2 ∂(μ.prod μ) ≥
        ε ^ 2 * (μ S).toReal * (μ T).toReal := by
  by_contra h_neg
  push Not at h_neg
  have h_bound : defect W P ≤ ε ^ 2 := by
    unfold defect
    have h_each_le : ∀ S ∈ P.parts, ∀ T ∈ P.parts,
        ∫ p in S ×ˢ T, (W.toAEEqFun p - rectAverage W S T) ^ 2 ∂(μ.prod μ) ≤
          ε ^ 2 * (μ S).toReal * (μ T).toReal := by
      intro S hS T hT
      by_cases hμS : μ S = 0
      · have h_prod_zero : (μ.prod μ) (S ×ˢ T) = 0 := by
          rw [Measure.prod_prod, hμS, zero_mul]
        simp only [setIntegral_measure_zero _ h_prod_zero, hμS, ENNReal.toReal_zero]
        positivity
      · by_cases hμT : μ T = 0
        · have h_prod_zero : (μ.prod μ) (S ×ˢ T) = 0 := by
            rw [Measure.prod_prod, hμT, mul_zero]
          simp only [setIntegral_measure_zero _ h_prod_zero, hμT, ENNReal.toReal_zero]
          positivity
        · exact le_of_lt (h_neg S hS T hT hμS hμT)
    calc ∑ S ∈ P.parts, ∑ T ∈ P.parts,
          ∫ p in S ×ˢ T, (W.toAEEqFun p - rectAverage W S T) ^ 2 ∂(μ.prod μ)
        ≤ ∑ S ∈ P.parts, ∑ T ∈ P.parts, ε ^ 2 * (μ S).toReal * (μ T).toReal := by
          apply Finset.sum_le_sum; intro S hS
          apply Finset.sum_le_sum; intro T hT
          exact h_each_le S hS T hT
      _ ≤ ε ^ 2 := by
          have h1 : ∑ S ∈ P.parts, ∑ T ∈ P.parts, ε ^ 2 * (μ S).toReal * (μ T).toReal =
              ε ^ 2 * ∑ S ∈ P.parts, ∑ T ∈ P.parts, (μ S).toReal * (μ T).toReal := by
            trans ∑ S ∈ P.parts, ε ^ 2 * ∑ T ∈ P.parts, (μ S).toReal * (μ T).toReal
            · apply Finset.sum_congr rfl; intro S _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro T _; ring
            · rw [← Finset.mul_sum]
          have h2 : ∑ S ∈ P.parts, ∑ T ∈ P.parts, (μ S).toReal * (μ T).toReal =
              (∑ S ∈ P.parts, (μ S).toReal) * (∑ T ∈ P.parts, (μ T).toReal) := by
            rw [← Finset.sum_mul_sum]
          have h3 : (∑ S ∈ P.parts, (μ S).toReal) * (∑ T ∈ P.parts, (μ T).toReal) ≤ 1 := by
            calc (∑ S ∈ P.parts, (μ S).toReal) * (∑ T ∈ P.parts, (μ T).toReal)
                ≤ 1 * 1 := mul_le_mul (MeasurablePartition.sum_measure_parts_le_one P)
                    (MeasurablePartition.sum_measure_parts_le_one P)
                    (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (by norm_num)
              _ = 1 := by ring
          calc ∑ S ∈ P.parts, ∑ T ∈ P.parts, ε ^ 2 * (μ S).toReal * (μ T).toReal
              = ε ^ 2 * ∑ S ∈ P.parts, ∑ T ∈ P.parts, (μ S).toReal * (μ T).toReal := h1
            _ = ε ^ 2 * ((∑ S ∈ P.parts, (μ S).toReal) * (∑ T ∈ P.parts, (μ T).toReal)) := by rw [h2]
            _ ≤ ε ^ 2 * 1 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ε)
            _ = ε ^ 2 := by ring
  linarith
private lemma sq_weighted_sum_le {ι : Type*} (s : Finset ι) (w d : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : s.sum w ≤ 1) :
    (s.sum fun i => w i * d i) ^ 2 ≤ s.sum fun i => w i * d i ^ 2 := by
  set f : ι → ℝ := fun i => Real.sqrt (w i)
  set g : ι → ℝ := fun i => Real.sqrt (w i) * d i
  have h_cs := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have h_fg : (s.sum fun i => f i * g i) = s.sum fun i => w i * d i := by
    apply Finset.sum_congr rfl; intro i hi
    show Real.sqrt (w i) * (Real.sqrt (w i) * d i) = w i * d i
    rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have h_f2 : (s.sum fun i => f i ^ 2) = s.sum w := by
    apply Finset.sum_congr rfl; intro i hi
    show Real.sqrt (w i) ^ 2 = w i
    exact Real.sq_sqrt (hw i hi)
  have h_g2 : (s.sum fun i => g i ^ 2) = s.sum fun i => w i * d i ^ 2 := by
    apply Finset.sum_congr rfl; intro i hi
    show (Real.sqrt (w i) * d i) ^ 2 = w i * d i ^ 2
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [h_fg, h_f2, h_g2] at h_cs
  calc (s.sum fun i => w i * d i) ^ 2
      ≤ (s.sum w) * (s.sum fun i => w i * d i ^ 2) := h_cs
    _ ≤ 1 * (s.sum fun i => w i * d i ^ 2) :=
        mul_le_mul_of_nonneg_right hW (Finset.sum_nonneg fun i hi =>
          mul_nonneg (hw i hi) (sq_nonneg _))
    _ = s.sum fun i => w i * d i ^ 2 := one_mul _
private lemma sq_weighted_double_sum_le {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (w : ι → ℝ) (v : κ → ℝ) (d : ι → κ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ j ∈ t, 0 ≤ v j)
    (hW : s.sum w ≤ 1) (hV : t.sum v ≤ 1) :
    (s.sum fun i => t.sum fun j => w i * v j * d i j) ^ 2 ≤
    s.sum fun i => t.sum fun j => w i * v j * (d i j) ^ 2 := by
  have h_inner_eq : (s.sum fun i => t.sum fun j => w i * v j * d i j) =
      s.sum fun i => w i * (t.sum fun j => v j * d i j) := by
    apply Finset.sum_congr rfl; intro i _
    have : (t.sum fun j => w i * v j * d i j) =
        t.sum fun j => w i * (v j * d i j) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [this, ← Finset.mul_sum]
  have h_inner_eq2 : (s.sum fun i => t.sum fun j => w i * v j * (d i j) ^ 2) =
      s.sum fun i => w i * (t.sum fun j => v j * (d i j) ^ 2) := by
    apply Finset.sum_congr rfl; intro i _
    have : (t.sum fun j => w i * v j * (d i j) ^ 2) =
        t.sum fun j => w i * (v j * (d i j) ^ 2) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    rw [this, ← Finset.mul_sum]
  rw [h_inner_eq, h_inner_eq2]
  have step1 := sq_weighted_sum_le s w (fun i => t.sum fun j => v j * d i j) hw hW
  have step2 : ∀ i ∈ s, w i * (t.sum fun j => v j * d i j) ^ 2 ≤
      w i * (t.sum fun j => v j * (d i j) ^ 2) := by
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    exact sq_weighted_sum_le t v (d i) hv hV
  linarith [Finset.sum_le_sum step2]
private lemma integral_eq_sum_parts (P : MeasurablePartition α μ)
    (f : α × α → ℝ) (hf : Integrable f (μ.prod μ)) :
    ∫ p, f p ∂(μ.prod μ) =
      ∑ S ∈ P.parts, ∑ T ∈ P.parts, ∫ p in S ×ˢ T, f p ∂(μ.prod μ) := by
  let rectUnion := ⋃ (st : Set α × Set α), ⋃ (_ : st ∈ P.parts ×ˢ P.parts), st.1 ×ˢ st.2
  have h_meas_rect : ∀ st ∈ P.parts ×ˢ P.parts, MeasurableSet (st.1 ×ˢ st.2) := by
    intro ⟨S, T⟩ hst; simp only [Finset.mem_product] at hst
    exact (P.measurableSet_part hst.1).prod (P.measurableSet_part hst.2)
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
  have h_ae_covers : ∀ᵐ p ∂(μ.prod μ), ∃ S ∈ P.parts, ∃ T ∈ P.parts, p ∈ S ×ˢ T := by
    have h_meas : MeasurableSet {p : α × α | ∃ S ∈ P.parts, ∃ T ∈ P.parts, p ∈ S ×ˢ T} := by
      have h_eq : {p : α × α | ∃ S ∈ P.parts, ∃ T ∈ P.parts, p ∈ S ×ˢ T} =
          ⋃ S ∈ P.parts, ⋃ T ∈ P.parts, S ×ˢ T := by
        ext p; simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
      rw [h_eq]; exact MeasurableSet.biUnion P.parts.countable_toSet
        (fun S hS => MeasurableSet.biUnion P.parts.countable_toSet
          (fun T hT => (P.measurableSet_part hS).prod (P.measurableSet_part hT)))
    rw [Measure.ae_prod_iff_ae_ae h_meas]
    filter_upwards [P.ae_covers] with x hx
    filter_upwards [P.ae_covers] with y hy
    obtain ⟨S, hS, hxS⟩ := hx; obtain ⟨T, hT, hyT⟩ := hy
    exact ⟨S, hS, T, hT, ⟨hxS, hyT⟩⟩
  let rectUnion := ⋃ S ∈ P.parts, ⋃ T ∈ P.parts, S ×ˢ T
  have h_int_eq : ∫ p, f p ∂(μ.prod μ) = ∫ p in rectUnion, f p ∂(μ.prod μ) := by
    symm; apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [h_ae_covers] with p hp h_not_in
    simp only [rectUnion, Set.mem_iUnion, not_exists] at h_not_in
    obtain ⟨S, hS, T, hT, hp_mem⟩ := hp
    exact absurd hp_mem (h_not_in S hS T hT)
  have h_union_eq : rectUnion = ⋃ (st : Set α × Set α),
      ⋃ (_ : st ∈ P.parts ×ˢ P.parts), st.1 ×ˢ st.2 := by
    ext p; simp only [rectUnion, Set.mem_iUnion, Finset.mem_product, exists_prop, Prod.exists]
    constructor
    · rintro ⟨S, hS, T, hT, hp⟩; exact ⟨S, T, ⟨hS, hT⟩, hp⟩
    · rintro ⟨S, T, ⟨hS, hT⟩, hp⟩; exact ⟨S, hS, T, hT, hp⟩
  rw [h_int_eq, h_union_eq,
    integral_biUnion_finset _ h_meas_rect h_disj (fun _ _ => hf.integrableOn),
    Finset.sum_product]
private lemma integral_stepify_mul_eq_sum (W : Graphon α μ) (P : MeasurablePartition α μ)
    (g : α × α → ℝ) (hg : Integrable g (μ.prod μ)) :
    ∫ p, (stepify P W).toAEEqFun p * g p ∂(μ.prod μ) =
      ∑ S ∈ P.parts, ∑ T ∈ P.parts,
        rectAverage W S T * ∫ p in S ×ˢ T, g p ∂(μ.prod μ) := by
  have hfg : Integrable (fun p => (stepify P W).toAEEqFun p * g p) (μ.prod μ) := by
    apply hg.bdd_mul (stepify P W).toAEEqFun.aestronglyMeasurable
    filter_upwards [(stepify P W).ae_mem_Icc] with p hp
    rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hp.1], hp.2⟩
  rw [integral_eq_sum_parts P _ hfg]
  apply Finset.sum_congr rfl; intro S hS
  apply Finset.sum_congr rfl; intro T hT
  have hS_meas := P.measurableSet_part hS
  have hT_meas := P.measurableSet_part hT
  have h_ae : ∀ᵐ p ∂(μ.prod μ),
      p ∈ S ×ˢ T → (stepify P W).toAEEqFun p = rectAverage W S T := by
    filter_upwards [stepify_ae P W] with p hp hmem
    rw [hp]; exact stepifyFun_eq_rectAverage P W hS hT hmem
  rw [setIntegral_congr_ae (hS_meas.prod hT_meas)
    (h_ae.mono fun p hp hmem => by rw [hp hmem])]
  exact integral_const_mul _ _
private lemma integral_stepify_mul_eq_energy (W : Graphon α μ) (P : MeasurablePartition α μ)
    (g : α × α → ℝ) (hg : Integrable g (μ.prod μ))
    (h_eq : ∀ S ∈ P.parts, ∀ T ∈ P.parts,
      ∫ p in S ×ˢ T, g p ∂(μ.prod μ) = ∫ p in S ×ˢ T, W.toAEEqFun p ∂(μ.prod μ)) :
    ∫ p, (stepify P W).toAEEqFun p * g p ∂(μ.prod μ) = energy W P := by
  rw [integral_stepify_mul_eq_sum W P g hg]
  unfold energy
  apply Finset.sum_congr rfl; intro S hS
  apply Finset.sum_congr rfl; intro T hT
  rw [h_eq S hS T hT]
  by_cases hμS : μ S = 0
  · have : (μ.prod μ) (S ×ˢ T) = 0 := by rw [Measure.prod_prod, hμS, zero_mul]
    simp [setIntegral_measure_zero _ this, hμS]
  by_cases hμT : μ T = 0
  · have : (μ.prod μ) (S ×ˢ T) = 0 := by rw [Measure.prod_prod, hμT, mul_zero]
    simp [setIntegral_measure_zero _ this, hμT]
  have ha : rectAverage W S T = (μ S).toReal⁻¹ * (μ T).toReal⁻¹ *
      ∫ p in S ×ˢ T, W.toAEEqFun p ∂(μ.prod μ) := by
    unfold rectAverage; simp [hμS, hμT]
  rw [ha]
  have hμS_pos : (μ S).toReal ≠ 0 := ne_of_gt (ENNReal.toReal_pos hμS (measure_lt_top μ _).ne)
  have hμT_pos : (μ T).toReal ≠ 0 := ne_of_gt (ENNReal.toReal_pos hμT (measure_lt_top μ _).ne)
  field_simp
private lemma integral_sq_shift (W : Graphon α μ) (S T : Set α)
    (hS : MeasurableSet S) (hT : MeasurableSet T) (c : ℝ) :
    ∫ p in S ×ˢ T, (W.toAEEqFun p - c) ^ 2 ∂(μ.prod μ) =
      ∫ p in S ×ˢ T, (W.toAEEqFun p - rectAverage W S T) ^ 2 ∂(μ.prod μ) +
      (μ S).toReal * (μ T).toReal * (rectAverage W S T - c) ^ 2 := by
  by_cases hμS : μ S = 0
  · have h_zero : (μ.prod μ) (S ×ˢ T) = 0 := by rw [Measure.prod_prod, hμS, zero_mul]
    simp [setIntegral_measure_zero _ h_zero, hμS]
  by_cases hμT : μ T = 0
  · have h_zero : (μ.prod μ) (S ×ˢ T) = 0 := by rw [Measure.prod_prod, hμT, mul_zero]
    simp [setIntegral_measure_zero _ h_zero, hμT]
  have h_var := variance_decomposition_rect W S T hS hT hμS hμT
  have hS_pos : 0 < (μ S).toReal := ENNReal.toReal_pos hμS (measure_lt_top μ S).ne
  have hT_pos : 0 < (μ T).toReal := ENNReal.toReal_pos hμT (measure_lt_top μ T).ne
  have h_int_W : ∫ p in S ×ˢ T, W.toAEEqFun p ∂(μ.prod μ) =
      rectAverage W S T * (μ S).toReal * (μ T).toReal := by
    have ha : rectAverage W S T = (μ S).toReal⁻¹ * (μ T).toReal⁻¹ *
        ∫ p in S ×ˢ T, W.toAEEqFun p ∂(μ.prod μ) := by
      unfold rectAverage; simp [hμS, hμT]
    rw [ha]; field_simp
  have hμST : ((μ.prod μ) (S ×ˢ T)).toReal = (μ S).toReal * (μ T).toReal := by
    rw [Measure.prod_prod, ENNReal.toReal_mul]
  have h_int_W2 : IntegrableOn (fun p => W.toAEEqFun p) (S ×ˢ T) (μ.prod μ) :=
    (SymmKernel.graphon_integrable W).integrableOn
  have h_int_W_sq : IntegrableOn (fun p => (W.toAEEqFun p) ^ 2) (S ×ˢ T) (μ.prod μ) := by
    apply Measure.integrableOn_of_bounded (measure_lt_top _ _).ne
    · exact (continuous_pow 2).comp_aestronglyMeasurable W.toAEEqFun.aestronglyMeasurable
    · filter_upwards [ae_restrict_of_ae W.ae_mem_Icc] with p hp
      simp only [Real.norm_eq_abs]
      calc |W.toAEEqFun p ^ 2| = W.toAEEqFun p ^ 2 := abs_of_nonneg (sq_nonneg _)
        _ ≤ 1 := by nlinarith [hp.1, hp.2]
  have h_int_cW : IntegrableOn (fun p => 2 * c * W.toAEEqFun p) (S ×ˢ T) (μ.prod μ) :=
    h_int_W2.const_mul (2 * c)
  have h_int_const_c : IntegrableOn (fun _ => c ^ 2) (S ×ˢ T) (μ.prod μ) :=
    integrableOn_const (measure_lt_top _ _).ne
  have h_expand : ∫ p in S ×ˢ T, (W.toAEEqFun p - c) ^ 2 ∂(μ.prod μ) =
      ∫ p in S ×ˢ T, (W.toAEEqFun p) ^ 2 ∂(μ.prod μ) -
      2 * c * ∫ p in S ×ˢ T, W.toAEEqFun p ∂(μ.prod μ) +
      c ^ 2 * ((μ.prod μ) (S ×ˢ T)).toReal := by
    have h1 : ∫ p in S ×ˢ T, (W.toAEEqFun p - c) ^ 2 ∂(μ.prod μ) =
        ∫ p in S ×ˢ T, ((W.toAEEqFun p) ^ 2 - 2 * c * W.toAEEqFun p + c ^ 2) ∂(μ.prod μ) := by
      congr 1; funext p; ring
    rw [h1]
    have h_step1 : ∫ p in S ×ˢ T, (W.toAEEqFun p ^ 2 - 2 * c * W.toAEEqFun p + c ^ 2) ∂(μ.prod μ) =
        ∫ p in S ×ˢ T, (W.toAEEqFun p ^ 2 - 2 * c * W.toAEEqFun p) ∂(μ.prod μ) +
        ∫ _ in S ×ˢ T, c ^ 2 ∂(μ.prod μ) := by
      have h_eq : (fun p => W.toAEEqFun p ^ 2 - 2 * c * W.toAEEqFun p + c ^ 2) =
          (fun p => W.toAEEqFun p ^ 2 - 2 * c * W.toAEEqFun p) + (fun _ => c ^ 2) := by
        ext p; simp only [Pi.add_apply]
      rw [h_eq]
      exact integral_add (h_int_W_sq.sub h_int_cW) h_int_const_c
    rw [h_step1]
    have h_step2 : ∫ p in S ×ˢ T, (W.toAEEqFun p ^ 2 - 2 * c * W.toAEEqFun p) ∂(μ.prod μ) =
        ∫ p in S ×ˢ T, W.toAEEqFun p ^ 2 ∂(μ.prod μ) -
        ∫ p in S ×ˢ T, (2 * c * W.toAEEqFun p) ∂(μ.prod μ) := by
      have : (fun p => W.toAEEqFun p ^ 2 - 2 * c * W.toAEEqFun p) =
          (fun p => W.toAEEqFun p ^ 2) - (fun p => 2 * c * W.toAEEqFun p) := by
        funext p; simp only [Pi.sub_apply]
      rw [this]
      exact integral_sub h_int_W_sq h_int_cW
    rw [h_step2, integral_const_mul, setIntegral_const, smul_eq_mul]
    simp only [Measure.real]
    ring
  rw [Measure.prod_prod, ENNReal.toReal_mul] at h_expand
  rw [h_int_W] at h_expand
  linarith
private lemma setIntegral_stepify_eq_on_cell
    (W : Graphon α μ) (Q : MeasurablePartition α μ) (U V : Set α)
    (hU : U ∈ Q.parts) (hV : V ∈ Q.parts) :
    ∫ p in U ×ˢ V, (stepify Q W).toAEEqFun p ∂(μ.prod μ) =
    ∫ p in U ×ˢ V, W.toAEEqFun p ∂(μ.prod μ) := by
  by_cases hμU : μ U = 0
  · have h0 : (μ.prod μ) (U ×ˢ V) = 0 := by rw [Measure.prod_prod, hμU, zero_mul]
    rw [setIntegral_measure_zero _ h0, setIntegral_measure_zero _ h0]
  by_cases hμV : μ V = 0
  · have h0 : (μ.prod μ) (U ×ˢ V) = 0 := by rw [Measure.prod_prod, hμV, mul_zero]
    rw [setIntegral_measure_zero _ h0, setIntegral_measure_zero _ h0]
  have hU_meas := Q.measurableSet_part hU
  have hV_meas := Q.measurableSet_part hV
  have h_ae : ∀ᵐ p ∂(μ.prod μ),
      p ∈ U ×ˢ V → (stepify Q W).toAEEqFun p = rectAverage W U V := by
    filter_upwards [stepify_ae Q W] with p hp hmem
    rw [hp]
    exact stepifyFun_eq_rectAverage Q W hU hV hmem
  rw [setIntegral_congr_ae (hU_meas.prod hV_meas) h_ae, setIntegral_const, smul_eq_mul]
  have ha : rectAverage W U V = (μ U).toReal⁻¹ * (μ V).toReal⁻¹ *
      ∫ p in U ×ˢ V, W.toAEEqFun p ∂(μ.prod μ) := by
    unfold rectAverage; simp [hμU, hμV]
  rw [ha]
  have hμU_pos : (μ U).toReal ≠ 0 := ne_of_gt (ENNReal.toReal_pos hμU (measure_lt_top μ _).ne)
  have hμV_pos : (μ V).toReal ≠ 0 := ne_of_gt (ENNReal.toReal_pos hμV (measure_lt_top μ _).ne)
  simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  field_simp
set_option maxHeartbeats 3200000 in
private lemma setIntegral_stepify_eq_on_refines_cell
    (W : Graphon α μ) (P Q : MeasurablePartition α μ) (hQP : Refines Q P)
    (S T : Set α) (hS : S ∈ P.parts) (hT : T ∈ P.parts) :
    ∫ p in S ×ˢ T, (stepify Q W).toAEEqFun p ∂(μ.prod μ) =
    ∫ p in S ×ˢ T, W.toAEEqFun p ∂(μ.prod μ) := by
  haveI : DecidablePred (· ⊆ S) := Classical.decPred _
  haveI : DecidablePred (· ⊆ T) := Classical.decPred _
  set QS := Q.parts.filter (· ⊆ S) with hQS_def
  set QT := Q.parts.filter (· ⊆ T) with hQT_def
  have hQS_sub : ∀ U ∈ QS, U ∈ Q.parts := fun U hU => (Finset.mem_filter.mp hU).1
  have hQT_sub : ∀ V ∈ QT, V ∈ Q.parts := fun V hV => (Finset.mem_filter.mp hV).1
  have hQS_subset : ∀ U ∈ QS, U ⊆ S := fun U hU => (Finset.mem_filter.mp hU).2
  have hQT_subset : ∀ V ∈ QT, V ⊆ T := fun V hV => (Finset.mem_filter.mp hV).2
  have hS_meas := P.measurableSet_part hS
  have hT_meas := P.measurableSet_part hT
  have h_cells_disj : (↑(QS ×ˢ QT) : Set (Set α × Set α)).Pairwise
      (Function.onFun Disjoint fun st => st.1 ×ˢ st.2) := by
    intro ⟨U₁, V₁⟩ h₁ ⟨U₂, V₂⟩ h₂ hne
    simp only [Function.onFun]
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h₁ h₂
    by_cases hU : U₁ = U₂
    · subst hU
      have hV : V₁ ≠ V₂ := fun h => hne (Prod.ext rfl h)
      exact Disjoint.mono (Set.prod_mono_right Subset.rfl)
        (Set.prod_mono_right Subset.rfl)
        (Set.disjoint_left.mpr fun p hp1 hp2 =>
          Set.disjoint_left.mp
            (Q.pairwiseDisjoint (hQT_sub V₁ h₁.2) (hQT_sub V₂ h₂.2) hV)
            (Set.mem_prod.mp hp1).2 (Set.mem_prod.mp hp2).2)
    · exact Disjoint.mono (Set.prod_mono_left Subset.rfl)
        (Set.prod_mono_left Subset.rfl)
        (Set.disjoint_left.mpr fun p hp1 hp2 =>
          Set.disjoint_left.mp
            (Q.pairwiseDisjoint (hQS_sub U₁ h₁.1) (hQS_sub U₂ h₂.1) hU)
            (Set.mem_prod.mp hp1).1 (Set.mem_prod.mp hp2).1)
  have h_cells_meas : ∀ st ∈ QS ×ˢ QT, MeasurableSet (st.1 ×ˢ st.2) := by
    intro ⟨U, V⟩ hst
    simp only [Finset.mem_product] at hst
    exact (Q.measurableSet_part (hQS_sub U hst.1)).prod
      (Q.measurableSet_part (hQT_sub V hst.2))
  set cellUnion := ⋃ st ∈ QS ×ˢ QT, st.1 ×ˢ st.2
  have h_sub : cellUnion ⊆ S ×ˢ T := by
    intro p hp
    simp only [cellUnion, Set.mem_iUnion] at hp
    obtain ⟨⟨U, V⟩, hst, hp_mem⟩ := hp
    simp only [Finset.mem_coe, Finset.mem_product] at hst
    exact Set.mem_prod.mpr
      ⟨hQS_subset U hst.1 (Set.mem_prod.mp hp_mem).1,
       hQT_subset V hst.2 (Set.mem_prod.mp hp_mem).2⟩
  have h_cellUnion_meas : MeasurableSet cellUnion :=
    MeasurableSet.biUnion (QS ×ˢ QT).countable_toSet h_cells_meas
  have h_cover : ∀ᵐ p ∂(μ.prod μ).restrict (S ×ˢ T),
      p ∈ cellUnion := by
    rw [ae_restrict_iff' (hS_meas.prod hT_meas)]
    filter_upwards [QuasiMeasurePreserving.ae
        Measure.quasiMeasurePreserving_fst Q.ae_covers,
      QuasiMeasurePreserving.ae
        Measure.quasiMeasurePreserving_snd Q.ae_covers] with p h1 h2 hp
    obtain ⟨U, hU_mem, hpU⟩ := h1
    obtain ⟨V, hV_mem, hpV⟩ := h2
    have hU_sub_S : U ⊆ S := by
      obtain ⟨S', hS'_mem, hU_sub⟩ := hQP U hU_mem
      have hp1S' : p.1 ∈ S' := hU_sub hpU
      have : S = S' := by
        by_contra h
        exact Set.disjoint_left.mp (P.pairwiseDisjoint hS hS'_mem h)
          ((Set.mem_prod.mp hp).1) hp1S'
      rw [this]; exact hU_sub
    have hV_sub_T : V ⊆ T := by
      obtain ⟨T', hT'_mem, hV_sub⟩ := hQP V hV_mem
      have hp2T' : p.2 ∈ T' := hV_sub hpV
      have : T = T' := by
        by_contra h
        exact Set.disjoint_left.mp (P.pairwiseDisjoint hT hT'_mem h)
          ((Set.mem_prod.mp hp).2) hp2T'
      rw [this]; exact hV_sub
    simp only [cellUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_product]
    exact ⟨⟨U, V⟩, ⟨Finset.mem_filter.mpr ⟨hU_mem, hU_sub_S⟩,
                      Finset.mem_filter.mpr ⟨hV_mem, hV_sub_T⟩⟩,
           Set.mem_prod.mpr ⟨hpU, hpV⟩⟩
  have h_ae_eq : S ×ˢ T =ᵐ[μ.prod μ] cellUnion := by
    rw [ae_eq_set]
    refine ⟨?_, by rw [Set.sdiff_eq_empty.mpr h_sub]; exact measure_empty⟩
    have h0 : (μ.prod μ).restrict (S ×ˢ T) cellUnionᶜ = 0 := ae_iff.mp h_cover
    rwa [Measure.restrict_apply h_cellUnion_meas.compl, Set.inter_comm] at h0
  have h_int_stepify : ∀ st ∈ QS ×ˢ QT,
      IntegrableOn (fun p => (stepify Q W).toAEEqFun p) (st.1 ×ˢ st.2) (μ.prod μ) :=
    fun _ _ => (SymmKernel.graphon_integrable (stepify Q W)).integrableOn
  have h_int_W : ∀ st ∈ QS ×ˢ QT,
      IntegrableOn (fun p => W.toAEEqFun p) (st.1 ×ˢ st.2) (μ.prod μ) :=
    fun _ _ => (SymmKernel.graphon_integrable W).integrableOn
  calc ∫ p in S ×ˢ T, (stepify Q W).toAEEqFun p ∂(μ.prod μ)
      = ∫ p in cellUnion, (stepify Q W).toAEEqFun p ∂(μ.prod μ) :=
        setIntegral_congr_set h_ae_eq
    _ = ∑ st ∈ QS ×ˢ QT, ∫ p in st.1 ×ˢ st.2, (stepify Q W).toAEEqFun p ∂(μ.prod μ) :=
        integral_biUnion_finset _ h_cells_meas h_cells_disj h_int_stepify
    _ = ∑ st ∈ QS ×ˢ QT, ∫ p in st.1 ×ˢ st.2, W.toAEEqFun p ∂(μ.prod μ) := by
        apply Finset.sum_congr rfl
        intro ⟨U, V⟩ hst
        simp only [Finset.mem_product] at hst
        exact setIntegral_stepify_eq_on_cell W Q U V (hQS_sub U hst.1) (hQT_sub V hst.2)
    _ = ∫ p in cellUnion, W.toAEEqFun p ∂(μ.prod μ) :=
        (integral_biUnion_finset _ h_cells_meas h_cells_disj h_int_W).symm
    _ = ∫ p in S ×ˢ T, W.toAEEqFun p ∂(μ.prod μ) :=
        (setIntegral_congr_set h_ae_eq).symm
set_option maxHeartbeats 6400000 in
private lemma energy_doubleSplit_ge_sq
    (W : Graphon α μ) (P : MeasurablePartition α μ)
    (S₀ : Set α) (hS₀ : MeasurableSet S₀) (T₀ : Set α) (hT₀ : MeasurableSet T₀) :
    energy W (MeasurablePartition.splitAllParts (MeasurablePartition.splitAllParts P S₀ hS₀) T₀ hT₀) ≥
      energy W P + (rectIntegralDiff W (stepify P W) S₀ T₀) ^ 2 := by
  classical
  set Q := MeasurablePartition.splitAllParts (MeasurablePartition.splitAllParts P S₀ hS₀) T₀ hT₀
  set w : Set α → ℝ := fun S => (μ (S ∩ S₀)).toReal
  set v : Set α → ℝ := fun T => (μ (T ∩ T₀)).toReal
  set dd : Set α → Set α → ℝ := fun S T =>
    if (μ (S ∩ S₀) = 0 ∨ μ (T ∩ T₀) = 0) then 0
    else rectAverage W (S ∩ S₀) (T ∩ T₀) - rectAverage W S T
  have h_wvd : ∀ S ∈ P.parts, ∀ T ∈ P.parts,
      w S * v T * dd S T =
      (μ (S ∩ S₀)).toReal * (μ (T ∩ T₀)).toReal *
        (rectAverage W (S ∩ S₀) (T ∩ T₀) - rectAverage W S T) := by
    intro S _ T _; simp only [w, v, dd]
    by_cases h1 : μ (S ∩ S₀) = 0 <;> by_cases h2 : μ (T ∩ T₀) = 0 <;> simp [h1, h2]
  have h_integral_decomp : rectIntegralDiff W (stepify P W) S₀ T₀ =
      P.parts.sum fun S => P.parts.sum fun T => w S * v T * dd S T := by
    suffices h_main : rectIntegralDiff W (stepify P W) S₀ T₀ =
        ∑ S ∈ P.parts, ∑ T ∈ P.parts,
          (μ (S ∩ S₀)).toReal * (μ (T ∩ T₀)).toReal *
            (rectAverage W (S ∩ S₀) (T ∩ T₀) - rectAverage W S T) by
      rw [h_main]
      apply Finset.sum_congr rfl; intro S hS
      apply Finset.sum_congr rfl; intro T hT
      exact (h_wvd S hS T hT).symm
    unfold rectIntegralDiff
    have h_int_diff : IntegrableOn (fun p => W.toAEEqFun p - (stepify P W).toAEEqFun p)
        (S₀ ×ˢ T₀) (μ.prod μ) :=
      ((SymmKernel.graphon_integrable W).integrableOn).sub
        ((SymmKernel.graphon_integrable (stepify P W)).integrableOn)
    have h_cells_disj : (↑(P.parts ×ˢ P.parts) : Set (Set α × Set α)).Pairwise
        (Function.onFun Disjoint fun st => (st.1 ∩ S₀) ×ˢ (st.2 ∩ T₀)) := by
      intro ⟨S₁, T₁⟩ h₁ ⟨S₂, T₂⟩ h₂ hne
      simp only [Function.onFun]
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h₁ h₂
      by_cases hS : S₁ = S₂
      · subst hS
        have hT : T₁ ≠ T₂ := fun h => hne (Prod.ext rfl h)
        have h_disj_T := P.pairwiseDisjoint h₁.2 h₂.2 hT
        exact Disjoint.mono (Set.prod_mono_right Set.inter_subset_left)
          (Set.prod_mono_right Set.inter_subset_left)
          (Set.disjoint_left.mpr fun p hp1 hp2 =>
            Set.disjoint_left.mp h_disj_T (Set.mem_prod.mp hp1).2 (Set.mem_prod.mp hp2).2)
      · have h_disj_S := P.pairwiseDisjoint h₁.1 h₂.1 hS
        exact Disjoint.mono (Set.prod_mono_left Set.inter_subset_left)
          (Set.prod_mono_left Set.inter_subset_left)
          (Set.disjoint_left.mpr fun p hp1 hp2 =>
            Set.disjoint_left.mp h_disj_S (Set.mem_prod.mp hp1).1 (Set.mem_prod.mp hp2).1)
    have h_cells_meas : ∀ st ∈ P.parts ×ˢ P.parts,
        MeasurableSet ((st.1 ∩ S₀) ×ˢ (st.2 ∩ T₀)) := by
      intro ⟨S, T⟩ hst
      simp only [Finset.mem_product] at hst
      exact ((P.measurableSet_part hst.1).inter hS₀).prod
        ((P.measurableSet_part hst.2).inter hT₀)
    have h_int_cells : ∀ st ∈ P.parts ×ˢ P.parts,
        IntegrableOn (fun p => W.toAEEqFun p - (stepify P W).toAEEqFun p)
          ((st.1 ∩ S₀) ×ˢ (st.2 ∩ T₀)) (μ.prod μ) := fun _ _ =>
      h_int_diff.mono (Set.prod_mono Set.inter_subset_right Set.inter_subset_right) le_rfl
    have h_cover : ∀ᵐ p ∂(μ.prod μ).restrict (S₀ ×ˢ T₀),
        p ∈ ⋃ st ∈ P.parts ×ˢ P.parts, (st.1 ∩ S₀) ×ˢ (st.2 ∩ T₀) := by
      rw [ae_restrict_iff' (hS₀.prod hT₀)]
      filter_upwards [QuasiMeasurePreserving.ae
          Measure.quasiMeasurePreserving_fst P.ae_covers,
        QuasiMeasurePreserving.ae
          Measure.quasiMeasurePreserving_snd P.ae_covers] with p h1 h2 hp
      obtain ⟨S, hS, hpS⟩ := h1
      obtain ⟨T, hT, hpT⟩ := h2
      simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_product, Prod.exists]
      exact ⟨S, T, ⟨hS, hT⟩, Set.mem_prod.mpr
        ⟨⟨hpS, (Set.mem_prod.mp hp).1⟩, ⟨hpT, (Set.mem_prod.mp hp).2⟩⟩⟩
    set cellUnion := ⋃ st ∈ P.parts ×ˢ P.parts, (st.1 ∩ S₀) ×ˢ (st.2 ∩ T₀)
    have h_sub : cellUnion ⊆ S₀ ×ˢ T₀ := by
      intro p hp
      simp only [cellUnion, Set.mem_iUnion, Finset.mem_coe] at hp
      obtain ⟨⟨S, T⟩, _, hp_mem⟩ := hp
      exact Set.mem_prod.mpr ⟨(Set.mem_prod.mp hp_mem).1.2, (Set.mem_prod.mp hp_mem).2.2⟩
    have h_cellUnion_meas : MeasurableSet cellUnion :=
      MeasurableSet.biUnion (P.parts ×ˢ P.parts).countable_toSet h_cells_meas
    have h_ae_eq : S₀ ×ˢ T₀ =ᵐ[μ.prod μ] cellUnion := by
      rw [ae_eq_set]
      refine ⟨?_, by rw [Set.sdiff_eq_empty.mpr h_sub]; exact measure_empty⟩
      have h0 : (μ.prod μ).restrict (S₀ ×ˢ T₀) cellUnionᶜ = 0 :=
        ae_iff.mp h_cover
      rwa [Measure.restrict_apply h_cellUnion_meas.compl, Set.inter_comm] at h0
    have h_eq_union :
        ∫ p in S₀ ×ˢ T₀, (W.toAEEqFun p - (stepify P W).toAEEqFun p) ∂(μ.prod μ) =
        ∫ p in cellUnion, (W.toAEEqFun p - (stepify P W).toAEEqFun p) ∂(μ.prod μ) :=
      setIntegral_congr_set h_ae_eq
    rw [h_eq_union, integral_biUnion_finset _ h_cells_meas h_cells_disj h_int_cells,
      Finset.sum_product]
    apply Finset.sum_congr rfl; intro S hS
    apply Finset.sum_congr rfl; intro T hT
    by_cases hμS0 : μ (S ∩ S₀) = 0
    · have h_prod_zero : (μ.prod μ) ((S ∩ S₀) ×ˢ (T ∩ T₀)) = 0 := by
        rw [Measure.prod_prod, hμS0, zero_mul]
      rw [setIntegral_measure_zero _ h_prod_zero]; simp [hμS0]
    by_cases hμT0 : μ (T ∩ T₀) = 0
    · have h_prod_zero : (μ.prod μ) ((S ∩ S₀) ×ˢ (T ∩ T₀)) = 0 := by
        rw [Measure.prod_prod, hμT0, mul_zero]
      rw [setIntegral_measure_zero _ h_prod_zero]; simp [hμT0]
    show ∫ p in (S ∩ S₀) ×ˢ (T ∩ T₀), (W.toAEEqFun p - (stepify P W).toAEEqFun p) ∂(μ.prod μ) =
      (μ (S ∩ S₀)).toReal * (μ (T ∩ T₀)).toReal * (rectAverage W (S ∩ S₀) (T ∩ T₀) - rectAverage W S T)
    rw [integral_sub
      (SymmKernel.graphon_integrable W).integrableOn
      (SymmKernel.graphon_integrable (stepify P W)).integrableOn]
    have h_stepify_cell :
        ∫ p in (S ∩ S₀) ×ˢ (T ∩ T₀), (stepify P W).toAEEqFun p ∂(μ.prod μ) =
        rectAverage W S T * (μ (S ∩ S₀)).toReal * (μ (T ∩ T₀)).toReal := by
      have h_ae_eq : ∀ᵐ p ∂(μ.prod μ),
          p ∈ (S ∩ S₀) ×ˢ (T ∩ T₀) → (stepify P W).toAEEqFun p = rectAverage W S T := by
        filter_upwards [stepify_ae P W] with p h_step hp
        rw [h_step]
        exact stepifyFun_eq_rectAverage P W hS hT
          (Set.prod_mono Set.inter_subset_left Set.inter_subset_left hp)
      rw [setIntegral_congr_ae (((P.measurableSet_part hS).inter hS₀).prod
        ((P.measurableSet_part hT).inter hT₀)) h_ae_eq,
        setIntegral_const, smul_eq_mul]
      simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]; ring
    have h_W_cell :
        ∫ p in (S ∩ S₀) ×ˢ (T ∩ T₀), W.toAEEqFun p ∂(μ.prod μ) =
        rectAverage W (S ∩ S₀) (T ∩ T₀) * (μ (S ∩ S₀)).toReal * (μ (T ∩ T₀)).toReal := by
      have ha : rectAverage W (S ∩ S₀) (T ∩ T₀) = (μ (S ∩ S₀)).toReal⁻¹ * (μ (T ∩ T₀)).toReal⁻¹ *
          ∫ p in (S ∩ S₀) ×ˢ (T ∩ T₀), W.toAEEqFun p ∂(μ.prod μ) := by
        unfold rectAverage; simp [hμS0, hμT0]
      rw [ha]
      have hμS_pos : (μ (S ∩ S₀)).toReal ≠ 0 :=
        ne_of_gt (ENNReal.toReal_pos hμS0 (measure_lt_top μ _).ne)
      have hμT_pos : (μ (T ∩ T₀)).toReal ≠ 0 :=
        ne_of_gt (ENNReal.toReal_pos hμT0 (measure_lt_top μ _).ne)
      field_simp
    rw [h_stepify_cell, h_W_cell]; ring
  have h_l2_P := l2_norm_eq_energy_add_defect W P
  have h_l2_Q := l2_norm_eq_energy_add_defect W Q
  have h_ediff : energy W Q - energy W P = defect W P - defect W Q := by linarith
  have hW_int : Integrable W.toAEEqFun (μ.prod μ) := SymmKernel.graphon_integrable W
  have hfP_int : Integrable (stepify P W).toAEEqFun (μ.prod μ) :=
    SymmKernel.graphon_integrable (stepify P W)
  have h_diff_int : Integrable (fun p => W.toAEEqFun p - (stepify P W).toAEEqFun p) (μ.prod μ) :=
    hW_int.sub hfP_int
  have h_per_cell : ∀ S ∈ P.parts, ∀ T ∈ P.parts,
      ∫ p in S ×ˢ T, (W.toAEEqFun p - rectAverage W S T) ^ 2 ∂(μ.prod μ) ≥
        w S * v T * dd S T ^ 2 := by
    intro S hS T hT
    by_cases hμS0 : μ (S ∩ S₀) = 0
    · have : w S = 0 := by simp [w, hμS0]
      simp [this]
      exact setIntegral_nonneg_of_ae_restrict (ae_of_all _ (fun _ => sq_nonneg _))
    by_cases hμT0 : μ (T ∩ T₀) = 0
    · have : v T = 0 := by simp [v, hμT0]
      simp [this]
      exact setIntegral_nonneg_of_ae_restrict (ae_of_all _ (fun _ => sq_nonneg _))
    have hS_meas := P.measurableSet_part hS
    have hT_meas := P.measurableSet_part hT
    have h_shift := integral_sq_shift W (S ∩ S₀) (T ∩ T₀)
      (hS_meas.inter hS₀) (hT_meas.inter hT₀) (rectAverage W S T)
    have h_mono : ∫ p in (S ∩ S₀) ×ˢ (T ∩ T₀),
        (W.toAEEqFun p - rectAverage W S T) ^ 2 ∂(μ.prod μ) ≤
        ∫ p in S ×ˢ T, (W.toAEEqFun p - rectAverage W S T) ^ 2 ∂(μ.prod μ) := by
      apply setIntegral_mono_set
      · apply Measure.integrableOn_of_bounded (measure_lt_top _ _).ne
        · exact ((continuous_pow 2).comp_aestronglyMeasurable
            ((SymmKernel.graphon_integrable W).sub
              (integrable_const (rectAverage W S T))).aestronglyMeasurable)
        · have hIcc := rectAverage_mem_Icc W S T hS_meas hT_meas
          filter_upwards [ae_restrict_of_ae W.ae_mem_Icc] with p hp
          simp only [Real.norm_eq_abs]
          rw [show |(W.toAEEqFun p - rectAverage W S T) ^ 2| =
            (W.toAEEqFun p - rectAverage W S T) ^ 2 from abs_of_nonneg (sq_nonneg _)]
          exact (sq_le_one_iff_abs_le_one _).mpr
            (abs_sub_le_iff.mpr ⟨by linarith [hp.2, hIcc.1], by linarith [hIcc.2, hp.1]⟩)
      · exact ae_of_all _ fun _ => sq_nonneg _
      · exact ae_of_all _ fun p hp =>
          Set.prod_mono Set.inter_subset_left Set.inter_subset_left hp
    have h_corr : (μ (S ∩ S₀)).toReal * (μ (T ∩ T₀)).toReal *
        (rectAverage W (S ∩ S₀) (T ∩ T₀) - rectAverage W S T) ^ 2 =
        w S * v T * dd S T ^ 2 := by simp [w, v, dd, hμS0, hμT0]
    have h_res_nonneg : ∫ p in (S ∩ S₀) ×ˢ (T ∩ T₀),
        (W.toAEEqFun p - rectAverage W (S ∩ S₀) (T ∩ T₀)) ^ 2 ∂(μ.prod μ) ≥ 0 :=
      setIntegral_nonneg_of_ae_restrict (ae_of_all _ (fun _ => sq_nonneg _))
    linarith
  have h_defect_ge_sum : defect W P ≥
      P.parts.sum fun S => P.parts.sum fun T => w S * v T * dd S T ^ 2 := by
    unfold defect
    apply Finset.sum_le_sum; intro S hS
    apply Finset.sum_le_sum; intro T hT
    exact h_per_cell S hS T hT
  have hw : ∀ S ∈ P.parts, 0 ≤ w S := fun _ _ => ENNReal.toReal_nonneg
  have hv : ∀ T ∈ P.parts, 0 ≤ v T := fun _ _ => ENNReal.toReal_nonneg
  have hW : P.parts.sum w ≤ 1 := by
    show P.parts.sum (fun S => (μ (S ∩ S₀)).toReal) ≤ 1
    have h_disj : (P.parts : Set (Set α)).PairwiseDisjoint (fun S => S ∩ S₀) :=
      fun S hS T hT hne =>
        (P.pairwiseDisjoint hS hT hne).mono Set.inter_subset_left Set.inter_subset_left
    calc P.parts.sum (fun S => (μ (S ∩ S₀)).toReal)
        = (μ (⋃ S ∈ P.parts, S ∩ S₀)).toReal := by
          rw [measure_biUnion_finset (fun S hS T hT hne => h_disj hS hT hne)
            (fun S hS => (P.measurableSet_part hS).inter hS₀)]
          exact (ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)).symm
      _ ≤ (μ Set.univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (Set.subset_univ _))
      _ = 1 := by rw [measure_univ]; simp
  have hV : P.parts.sum v ≤ 1 := by
    show P.parts.sum (fun T => (μ (T ∩ T₀)).toReal) ≤ 1
    have h_disj : (P.parts : Set (Set α)).PairwiseDisjoint (fun T => T ∩ T₀) :=
      fun S hS T hT hne =>
        (P.pairwiseDisjoint hS hT hne).mono Set.inter_subset_left Set.inter_subset_left
    calc P.parts.sum (fun T => (μ (T ∩ T₀)).toReal)
        = (μ (⋃ T ∈ P.parts, T ∩ T₀)).toReal := by
          rw [measure_biUnion_finset (fun S hS T hT hne => h_disj hS hT hne)
            (fun T hT => (P.measurableSet_part hT).inter hT₀)]
          exact (ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)).symm
      _ ≤ (μ Set.univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (Set.subset_univ _))
      _ = 1 := by rw [measure_univ]; simp
  have h_cs := sq_weighted_double_sum_le P.parts P.parts w v dd hw hv hW hV
  have h_rid_le_defect : (rectIntegralDiff W (stepify P W) S₀ T₀) ^ 2 ≤ defect W P := by
    rw [h_integral_decomp]; linarith
  have h_defect_Q_nonneg := defect_nonneg W Q
  set P' := MeasurablePartition.splitAllParts P S₀ hS₀
  have hQP' : Refines Q P' := MeasurablePartition.splitAllParts_refines P' T₀ hT₀
  have hP'P : Refines P' P := MeasurablePartition.splitAllParts_refines P S₀ hS₀
  have hQP : Refines Q P := hP'P.trans hQP'
  have h_stepify_Q_preserves : ∫ p in S₀ ×ˢ T₀,
      (stepify Q W).toAEEqFun p ∂(μ.prod μ) =
      ∫ p in S₀ ×ˢ T₀, W.toAEEqFun p ∂(μ.prod μ) := by
    have h_cells_disj' : (↑(P.parts ×ˢ P.parts) : Set (Set α × Set α)).Pairwise
        (Function.onFun Disjoint fun st => (st.1 ∩ S₀) ×ˢ (st.2 ∩ T₀)) := by
      intro ⟨S₁, T₁⟩ h₁ ⟨S₂, T₂⟩ h₂ hne
      simp only [Function.onFun]
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h₁ h₂
      by_cases hS : S₁ = S₂
      · subst hS
        have hT : T₁ ≠ T₂ := fun h => hne (Prod.ext rfl h)
        exact Disjoint.mono (Set.prod_mono_right Set.inter_subset_left)
          (Set.prod_mono_right Set.inter_subset_left)
          (Set.disjoint_left.mpr fun p hp1 hp2 =>
            Set.disjoint_left.mp (P.pairwiseDisjoint h₁.2 h₂.2 hT)
              (Set.mem_prod.mp hp1).2 (Set.mem_prod.mp hp2).2)
      · exact Disjoint.mono (Set.prod_mono_left Set.inter_subset_left)
          (Set.prod_mono_left Set.inter_subset_left)
          (Set.disjoint_left.mpr fun p hp1 hp2 =>
            Set.disjoint_left.mp (P.pairwiseDisjoint h₁.1 h₂.1 hS)
              (Set.mem_prod.mp hp1).1 (Set.mem_prod.mp hp2).1)
    have h_cells_meas' : ∀ st ∈ P.parts ×ˢ P.parts,
        MeasurableSet ((st.1 ∩ S₀) ×ˢ (st.2 ∩ T₀)) := by
      intro ⟨S, T⟩ hst
      simp only [Finset.mem_product] at hst
      exact ((P.measurableSet_part hst.1).inter hS₀).prod
        ((P.measurableSet_part hst.2).inter hT₀)
    set cellU := ⋃ st ∈ P.parts ×ˢ P.parts, (st.1 ∩ S₀) ×ˢ (st.2 ∩ T₀)
    have h_sub' : cellU ⊆ S₀ ×ˢ T₀ := by
      intro p hp
      simp only [cellU, Set.mem_iUnion] at hp
      obtain ⟨⟨S, T⟩, _, hp_mem⟩ := hp
      exact Set.mem_prod.mpr ⟨(Set.mem_prod.mp hp_mem).1.2, (Set.mem_prod.mp hp_mem).2.2⟩
    have h_cellU_meas : MeasurableSet cellU :=
      MeasurableSet.biUnion (P.parts ×ˢ P.parts).countable_toSet h_cells_meas'
    have h_cover' : ∀ᵐ p ∂(μ.prod μ).restrict (S₀ ×ˢ T₀), p ∈ cellU := by
      rw [ae_restrict_iff' (hS₀.prod hT₀)]
      filter_upwards [QuasiMeasurePreserving.ae
          Measure.quasiMeasurePreserving_fst P.ae_covers,
        QuasiMeasurePreserving.ae
          Measure.quasiMeasurePreserving_snd P.ae_covers] with p h1 h2 hp
      obtain ⟨S, hS, hpS⟩ := h1; obtain ⟨T, hT, hpT⟩ := h2
      simp only [cellU, Set.mem_iUnion, Finset.mem_coe, Finset.mem_product, Prod.exists]
      exact ⟨S, T, ⟨hS, hT⟩, Set.mem_prod.mpr
        ⟨⟨hpS, (Set.mem_prod.mp hp).1⟩, ⟨hpT, (Set.mem_prod.mp hp).2⟩⟩⟩
    have h_ae_eq' : S₀ ×ˢ T₀ =ᵐ[μ.prod μ] cellU := by
      rw [ae_eq_set]
      refine ⟨?_, by rw [Set.sdiff_eq_empty.mpr h_sub']; exact measure_empty⟩
      have h0 : (μ.prod μ).restrict (S₀ ×ˢ T₀) cellUᶜ = 0 := ae_iff.mp h_cover'
      rwa [Measure.restrict_apply h_cellU_meas.compl, Set.inter_comm] at h0
    have h_int_stepQ : ∀ st ∈ P.parts ×ˢ P.parts,
        IntegrableOn (fun p => (stepify Q W).toAEEqFun p) ((st.1 ∩ S₀) ×ˢ (st.2 ∩ T₀)) (μ.prod μ) :=
      fun _ _ => (SymmKernel.graphon_integrable (stepify Q W)).integrableOn
    have h_int_W' : ∀ st ∈ P.parts ×ˢ P.parts,
        IntegrableOn (fun p => W.toAEEqFun p) ((st.1 ∩ S₀) ×ˢ (st.2 ∩ T₀)) (μ.prod μ) :=
      fun _ _ => (SymmKernel.graphon_integrable W).integrableOn
    have h_cell_eq : ∀ S ∈ P.parts, ∀ T ∈ P.parts,
        ∫ p in (S ∩ S₀) ×ˢ (T ∩ T₀), (stepify Q W).toAEEqFun p ∂(μ.prod μ) =
        ∫ p in (S ∩ S₀) ×ˢ (T ∩ T₀), W.toAEEqFun p ∂(μ.prod μ) := by
      intro S hS T hT
      haveI : DecidablePred (· ⊆ S ∩ S₀) := Classical.decPred _
      haveI : DecidablePred (· ⊆ T ∩ T₀) := Classical.decPred _
      set QA := Q.parts.filter (· ⊆ S ∩ S₀)
      set QB := Q.parts.filter (· ⊆ T ∩ T₀)
      have hQA_sub : ∀ U ∈ QA, U ∈ Q.parts := fun U hU => (Finset.mem_filter.mp hU).1
      have hQB_sub : ∀ V ∈ QB, V ∈ Q.parts := fun V hV => (Finset.mem_filter.mp hV).1
      have hQA_subset : ∀ U ∈ QA, U ⊆ S ∩ S₀ := fun U hU => (Finset.mem_filter.mp hU).2
      have hQB_subset : ∀ V ∈ QB, V ⊆ T ∩ T₀ := fun V hV => (Finset.mem_filter.mp hV).2
      have h_disj : (↑(QA ×ˢ QB) : Set (Set α × Set α)).Pairwise
          (Function.onFun Disjoint fun st => st.1 ×ˢ st.2) := by
        intro ⟨U₁, V₁⟩ h₁ ⟨U₂, V₂⟩ h₂ hne
        simp only [Function.onFun, Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h₁ h₂ ⊢
        by_cases hU : U₁ = U₂
        · subst hU; have hV : V₁ ≠ V₂ := fun h => hne (Prod.ext rfl h)
          exact Disjoint.mono (Set.prod_mono_right Subset.rfl) (Set.prod_mono_right Subset.rfl)
            (Set.disjoint_left.mpr fun p hp1 hp2 =>
              Set.disjoint_left.mp (Q.pairwiseDisjoint (hQB_sub V₁ h₁.2) (hQB_sub V₂ h₂.2) hV)
                (Set.mem_prod.mp hp1).2 (Set.mem_prod.mp hp2).2)
        · exact Disjoint.mono (Set.prod_mono_left Subset.rfl) (Set.prod_mono_left Subset.rfl)
            (Set.disjoint_left.mpr fun p hp1 hp2 =>
              Set.disjoint_left.mp (Q.pairwiseDisjoint (hQA_sub U₁ h₁.1) (hQA_sub U₂ h₂.1) hU)
                (Set.mem_prod.mp hp1).1 (Set.mem_prod.mp hp2).1)
      have h_meas : ∀ st ∈ QA ×ˢ QB, MeasurableSet (st.1 ×ˢ st.2) := by
        intro ⟨U, V⟩ hst; simp only [Finset.mem_product] at hst
        exact (Q.measurableSet_part (hQA_sub U hst.1)).prod (Q.measurableSet_part (hQB_sub V hst.2))
      set qUnion := ⋃ st ∈ QA ×ˢ QB, st.1 ×ˢ st.2
      have h_qsub : qUnion ⊆ (S ∩ S₀) ×ˢ (T ∩ T₀) := by
        intro p hp; simp only [qUnion, Set.mem_iUnion] at hp
        obtain ⟨⟨U, V⟩, hst, hp_mem⟩ := hp
        simp only [Finset.mem_coe, Finset.mem_product] at hst
        exact Set.mem_prod.mpr ⟨hQA_subset U hst.1 (Set.mem_prod.mp hp_mem).1,
          hQB_subset V hst.2 (Set.mem_prod.mp hp_mem).2⟩
      have h_qmeas : MeasurableSet qUnion :=
        MeasurableSet.biUnion (QA ×ˢ QB).countable_toSet h_meas
      have h_qcover : ∀ᵐ p ∂(μ.prod μ).restrict ((S ∩ S₀) ×ˢ (T ∩ T₀)), p ∈ qUnion := by
        rw [ae_restrict_iff' (((P.measurableSet_part hS).inter hS₀).prod
          ((P.measurableSet_part hT).inter hT₀))]
        filter_upwards [QuasiMeasurePreserving.ae
            Measure.quasiMeasurePreserving_fst Q.ae_covers,
          QuasiMeasurePreserving.ae
            Measure.quasiMeasurePreserving_snd Q.ae_covers] with p h1 h2 hp
        obtain ⟨U, hU_mem, hpU⟩ := h1; obtain ⟨V, hV_mem, hpV⟩ := h2
        have hU_sub : U ⊆ S ∩ S₀ := by
          obtain ⟨S'', hS''_mem, hU_sub⟩ := hQP' U hU_mem
          have hp1_S'' : p.1 ∈ S'' := hU_sub hpU
          have hSS0_mem : S ∩ S₀ ∈ P'.parts := by
            simp only [P', MeasurablePartition.splitAllParts]
            exact Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_insert_self _ _⟩
          have hSS0_eq : S ∩ S₀ = S'' := by
            by_contra h
            exact Set.disjoint_left.mp (P'.pairwiseDisjoint hSS0_mem hS''_mem h)
              ((Set.mem_prod.mp hp).1) hp1_S''
          rw [hSS0_eq]; exact hU_sub
        have hV_sub : V ⊆ T ∩ T₀ := by
          simp only [Q, MeasurablePartition.splitAllParts] at hV_mem
          rw [Finset.mem_biUnion] at hV_mem
          obtain ⟨U', hU'_mem, hV_in⟩ := hV_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hV_in
          rcases hV_in with rfl | rfl
          ·
            intro y hy
            obtain ⟨T', hT'_mem, hU'_sub⟩ := hP'P U' hU'_mem
            have hp2_T' : p.2 ∈ T' := hU'_sub hpV.1
            have hT_eq : T = T' := by
              by_contra h; exact Set.disjoint_left.mp (P.pairwiseDisjoint hT hT'_mem h)
                ((Set.mem_prod.mp hp).2.1) hp2_T'
            exact ⟨hT_eq ▸ hU'_sub hy.1, hy.2⟩
          ·
            exfalso
            exact hpV.2 (Set.mem_prod.mp hp).2.2
        simp only [qUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_product]
        exact ⟨⟨U, V⟩, ⟨Finset.mem_filter.mpr ⟨hU_mem, hU_sub⟩,
          Finset.mem_filter.mpr ⟨hV_mem, hV_sub⟩⟩, Set.mem_prod.mpr ⟨hpU, hpV⟩⟩
      have h_qae : (S ∩ S₀) ×ˢ (T ∩ T₀) =ᵐ[μ.prod μ] qUnion := by
        rw [ae_eq_set]
        refine ⟨?_, by rw [Set.sdiff_eq_empty.mpr h_qsub]; exact measure_empty⟩
        have h0 : (μ.prod μ).restrict ((S ∩ S₀) ×ˢ (T ∩ T₀)) qUnionᶜ = 0 := ae_iff.mp h_qcover
        rwa [Measure.restrict_apply h_qmeas.compl, Set.inter_comm] at h0
      have hI1 : ∀ st ∈ QA ×ˢ QB,
          IntegrableOn (fun p => (stepify Q W).toAEEqFun p) (st.1 ×ˢ st.2) (μ.prod μ) :=
        fun _ _ => (SymmKernel.graphon_integrable (stepify Q W)).integrableOn
      have hI2 : ∀ st ∈ QA ×ˢ QB,
          IntegrableOn (fun p => W.toAEEqFun p) (st.1 ×ˢ st.2) (μ.prod μ) :=
        fun _ _ => (SymmKernel.graphon_integrable W).integrableOn
      calc ∫ p in (S ∩ S₀) ×ˢ (T ∩ T₀), (stepify Q W).toAEEqFun p ∂(μ.prod μ)
          = ∫ p in qUnion, (stepify Q W).toAEEqFun p ∂(μ.prod μ) :=
            setIntegral_congr_set h_qae
        _ = ∑ st ∈ QA ×ˢ QB, ∫ p in st.1 ×ˢ st.2, (stepify Q W).toAEEqFun p ∂(μ.prod μ) :=
            integral_biUnion_finset _ h_meas h_disj hI1
        _ = ∑ st ∈ QA ×ˢ QB, ∫ p in st.1 ×ˢ st.2, W.toAEEqFun p ∂(μ.prod μ) := by
            apply Finset.sum_congr rfl; intro ⟨U, V⟩ hst
            simp only [Finset.mem_product] at hst
            exact setIntegral_stepify_eq_on_cell W Q U V (hQA_sub U hst.1) (hQB_sub V hst.2)
        _ = ∫ p in qUnion, W.toAEEqFun p ∂(μ.prod μ) :=
            (integral_biUnion_finset _ h_meas h_disj hI2).symm
        _ = ∫ p in (S ∩ S₀) ×ˢ (T ∩ T₀), W.toAEEqFun p ∂(μ.prod μ) :=
            (setIntegral_congr_set h_qae).symm
    calc ∫ p in S₀ ×ˢ T₀, (stepify Q W).toAEEqFun p ∂(μ.prod μ)
        = ∫ p in cellU, (stepify Q W).toAEEqFun p ∂(μ.prod μ) :=
          setIntegral_congr_set h_ae_eq'
      _ = ∑ st ∈ P.parts ×ˢ P.parts,
            ∫ p in (st.1 ∩ S₀) ×ˢ (st.2 ∩ T₀), (stepify Q W).toAEEqFun p ∂(μ.prod μ) :=
          integral_biUnion_finset _ h_cells_meas' h_cells_disj' h_int_stepQ
      _ = ∑ st ∈ P.parts ×ˢ P.parts,
            ∫ p in (st.1 ∩ S₀) ×ˢ (st.2 ∩ T₀), W.toAEEqFun p ∂(μ.prod μ) := by
          apply Finset.sum_congr rfl; intro ⟨S, T⟩ hst
          simp only [Finset.mem_product] at hst
          exact h_cell_eq S hst.1 T hst.2
      _ = ∫ p in cellU, W.toAEEqFun p ∂(μ.prod μ) :=
          (integral_biUnion_finset _ h_cells_meas' h_cells_disj' h_int_W').symm
      _ = ∫ p in S₀ ×ˢ T₀, W.toAEEqFun p ∂(μ.prod μ) :=
          (setIntegral_congr_set h_ae_eq').symm
  have h_rid_eq : rectIntegralDiff W (stepify P W) S₀ T₀ =
      ∫ p in S₀ ×ˢ T₀, ((stepify Q W).toAEEqFun p - (stepify P W).toAEEqFun p) ∂(μ.prod μ) := by
    unfold rectIntegralDiff
    rw [integral_sub (SymmKernel.graphon_integrable W).integrableOn
        (SymmKernel.graphon_integrable (stepify P W)).integrableOn,
      integral_sub (SymmKernel.graphon_integrable (stepify Q W)).integrableOn
        (SymmKernel.graphon_integrable (stepify P W)).integrableOn]
    linarith
  have h_fQfP_int : IntegrableOn
      (fun p => (stepify Q W).toAEEqFun p - (stepify P W).toAEEqFun p) (S₀ ×ˢ T₀) (μ.prod μ) :=
    ((SymmKernel.graphon_integrable (stepify Q W)).sub
      (SymmKernel.graphon_integrable (stepify P W))).integrableOn
  have h_fQfP_sq_int : IntegrableOn
      (fun p => ((stepify Q W).toAEEqFun p - (stepify P W).toAEEqFun p) ^ 2)
      (S₀ ×ˢ T₀) (μ.prod μ) := by
    apply Measure.integrableOn_of_bounded (measure_lt_top _ _).ne
    · exact ((continuous_pow 2).comp_aestronglyMeasurable
        ((SymmKernel.graphon_integrable (stepify Q W)).sub
          (SymmKernel.graphon_integrable (stepify P W))).aestronglyMeasurable)
    · filter_upwards [ae_restrict_of_ae (stepify Q W).ae_mem_Icc,
        ae_restrict_of_ae (stepify P W).ae_mem_Icc] with p hQ hP
      simp only [Real.norm_eq_abs]
      rw [show |((stepify Q W).toAEEqFun p - (stepify P W).toAEEqFun p) ^ 2| =
        ((stepify Q W).toAEEqFun p - (stepify P W).toAEEqFun p) ^ 2 from
        abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_one_iff_abs_le_one _).mpr
        (abs_sub_le_iff.mpr ⟨by linarith [hQ.2, hP.1], by linarith [hP.2, hQ.1]⟩)
  haveI : IsProbabilityMeasure (μ.prod μ) := Measure.prod.instIsProbabilityMeasure μ μ
  have h_jensen := sq_setIntegral_le_measure_mul_setIntegral_sq
    (μ := μ.prod μ)
    (fun p => (stepify Q W).toAEEqFun p - (stepify P W).toAEEqFun p)
    (S₀ ×ˢ T₀) h_fQfP_int h_fQfP_sq_int
  have h_meas_le_one : ((μ.prod μ) (S₀ ×ˢ T₀)).toReal ≤ 1 := by
    rw [Measure.prod_prod, ENNReal.toReal_mul]
    calc (μ S₀).toReal * (μ T₀).toReal
        ≤ 1 * 1 := by
          apply mul_le_mul
          · exact ENNReal.toReal_le_of_le_ofReal one_pos.le (by rw [ENNReal.ofReal_one]; exact prob_le_one)
          · exact ENNReal.toReal_le_of_le_ofReal one_pos.le (by rw [ENNReal.ofReal_one]; exact prob_le_one)
          · exact ENNReal.toReal_nonneg
          · linarith
      _ = 1 := mul_one 1
  have h_fQfP_sq_integrable : Integrable
      (fun p => ((stepify Q W).toAEEqFun p - (stepify P W).toAEEqFun p) ^ 2) (μ.prod μ) := by
    rw [← integrableOn_univ]
    apply Measure.integrableOn_of_bounded (measure_lt_top _ _).ne
    · exact ((continuous_pow 2).comp_aestronglyMeasurable
        ((SymmKernel.graphon_integrable (stepify Q W)).sub
          (SymmKernel.graphon_integrable (stepify P W))).aestronglyMeasurable)
    · filter_upwards [ae_restrict_of_ae (stepify Q W).ae_mem_Icc,
        ae_restrict_of_ae (stepify P W).ae_mem_Icc] with p hQ hP
      simp only [Real.norm_eq_abs]
      rw [show |((stepify Q W).toAEEqFun p - (stepify P W).toAEEqFun p) ^ 2| =
        ((stepify Q W).toAEEqFun p - (stepify P W).toAEEqFun p) ^ 2 from
        abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_one_iff_abs_le_one _).mpr
        (abs_sub_le_iff.mpr ⟨by linarith [hQ.2, hP.1], by linarith [hP.2, hQ.1]⟩)
  have h_sub_integral : ∫ p in S₀ ×ˢ T₀,
      ((stepify Q W).toAEEqFun p - (stepify P W).toAEEqFun p) ^ 2 ∂(μ.prod μ) ≤
      ∫ p, ((stepify Q W).toAEEqFun p - (stepify P W).toAEEqFun p) ^ 2 ∂(μ.prod μ) := by
    apply setIntegral_le_integral h_fQfP_sq_integrable
    exact ae_of_all _ fun _ => sq_nonneg _
  have h_pythagorean : ∫ p,
      ((stepify Q W).toAEEqFun p - (stepify P W).toAEEqFun p) ^ 2 ∂(μ.prod μ) =
      defect W P - defect W Q := by
    rw [← h_ediff]
    set fP := (stepify P W).toAEEqFun with hfP_def
    set fQ := (stepify Q W).toAEEqFun with hfQ_def
    have hfQ_int : Integrable fQ (μ.prod μ) := SymmKernel.graphon_integrable (stepify Q W)
    have h_fP_sq : ∫ p, fP p * fP p ∂(μ.prod μ) = energy W P :=
      integral_stepify_mul_eq_energy W P _ hfP_int
        (fun S hS T hT => setIntegral_stepify_eq_on_cell W P S T hS hT)
    have h_fQ_sq : ∫ p, fQ p * fQ p ∂(μ.prod μ) = energy W Q :=
      integral_stepify_mul_eq_energy W Q _ hfQ_int
        (fun U hU V hV => setIntegral_stepify_eq_on_cell W Q U V hU hV)
    have h_cross : ∫ p, fP p * fQ p ∂(μ.prod μ) = energy W P :=
      integral_stepify_mul_eq_energy W P _ hfQ_int
        (fun S hS T hT => setIntegral_stepify_eq_on_refines_cell W P Q hQP S T hS hT)
    have h_int_qq : Integrable (fun p => fQ p * fQ p) (μ.prod μ) := by
      apply hfQ_int.bdd_mul fQ.aestronglyMeasurable
      filter_upwards [(stepify Q W).ae_mem_Icc] with p hp
      rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hp.1], hp.2⟩
    have h_int_pp : Integrable (fun p => fP p * fP p) (μ.prod μ) := by
      apply hfP_int.bdd_mul fP.aestronglyMeasurable
      filter_upwards [(stepify P W).ae_mem_Icc] with p hp
      rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hp.1], hp.2⟩
    have h_int_pq : Integrable (fun p => fP p * fQ p) (μ.prod μ) := by
      apply hfQ_int.bdd_mul fP.aestronglyMeasurable
      filter_upwards [(stepify P W).ae_mem_Icc] with p hp
      rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hp.1], hp.2⟩
    have h_int_result : ∫ p, (fQ p - fP p) ^ 2 ∂(μ.prod μ) =
        ∫ p, fQ p * fQ p ∂(μ.prod μ) + ∫ p, fP p * fP p ∂(μ.prod μ) -
        2 * ∫ p, fP p * fQ p ∂(μ.prod μ) := by
      have h1 : ∫ p, (fQ p - fP p) ^ 2 ∂(μ.prod μ) =
          ∫ p, (fQ p * fQ p + fP p * fP p - 2 * (fP p * fQ p)) ∂(μ.prod μ) := by
        congr 1; ext p; ring
      rw [h1]
      have h_step1 : ∫ p, (fQ p * fQ p + fP p * fP p - 2 * (fP p * fQ p)) ∂(μ.prod μ) =
          ∫ p, (fQ p * fQ p + fP p * fP p) ∂(μ.prod μ) -
          ∫ p, 2 * (fP p * fQ p) ∂(μ.prod μ) := by
        have : (fun p => fQ p * fQ p + fP p * fP p - 2 * (fP p * fQ p)) =
            (fun p => fQ p * fQ p + fP p * fP p) - (fun p => 2 * (fP p * fQ p)) := by
          ext p; simp [Pi.sub_apply]
        rw [this]; exact integral_sub (h_int_qq.add h_int_pp) (h_int_pq.const_mul 2)
      have h_step2 : ∫ p, (fQ p * fQ p + fP p * fP p) ∂(μ.prod μ) =
          ∫ p, fQ p * fQ p ∂(μ.prod μ) + ∫ p, fP p * fP p ∂(μ.prod μ) := by
        have : (fun p => fQ p * fQ p + fP p * fP p) =
            (fun p => fQ p * fQ p) + (fun p => fP p * fP p) := by
          ext p; simp [Pi.add_apply]
        rw [this]; exact integral_add h_int_qq h_int_pp
      have h_step3 : ∫ p, 2 * (fP p * fQ p) ∂(μ.prod μ) =
          2 * ∫ p, fP p * fQ p ∂(μ.prod μ) := integral_const_mul _ _
      linarith
    rw [h_int_result, h_fQ_sq, h_fP_sq, h_cross]; ring
  have h_rid_le_diff : (rectIntegralDiff W (stepify P W) S₀ T₀) ^ 2 ≤ defect W P - defect W Q := by
    rw [h_rid_eq]
    calc (∫ p in S₀ ×ˢ T₀,
            ((stepify Q W).toAEEqFun p - (stepify P W).toAEEqFun p) ∂(μ.prod μ)) ^ 2
        ≤ ((μ.prod μ) (S₀ ×ˢ T₀)).toReal *
          ∫ p in S₀ ×ˢ T₀,
            ((stepify Q W).toAEEqFun p - (stepify P W).toAEEqFun p) ^ 2 ∂(μ.prod μ) := h_jensen
      _ ≤ 1 * ∫ p in S₀ ×ˢ T₀,
            ((stepify Q W).toAEEqFun p - (stepify P W).toAEEqFun p) ^ 2 ∂(μ.prod μ) := by
          apply mul_le_mul_of_nonneg_right h_meas_le_one
          exact setIntegral_nonneg_of_ae_restrict (ae_of_all _ fun _ => sq_nonneg _)
      _ = ∫ p in S₀ ×ˢ T₀,
            ((stepify Q W).toAEEqFun p - (stepify P W).toAEEqFun p) ^ 2 ∂(μ.prod μ) := one_mul _
      _ ≤ ∫ p, ((stepify Q W).toAEEqFun p - (stepify P W).toAEEqFun p) ^ 2 ∂(μ.prod μ) :=
          h_sub_integral
      _ = defect W P - defect W Q := h_pythagorean
  linarith [h_ediff]
private lemma exists_rectIntegralDiff_gt_of_cutNormDiff_gt
    (U W : Graphon α μ) (c : ℝ)
    (h : c < cutNormDiff U W) :
    ∃ (S : Set α), MeasurableSet S ∧ ∃ (T : Set α), MeasurableSet T ∧
      c < |rectIntegralDiff U W S T| := by
  by_contra h_neg
  push Not at h_neg
  have hc : 0 ≤ c := le_trans (abs_nonneg _) (h_neg ∅ MeasurableSet.empty ∅ MeasurableSet.empty)
  have h_le : cutNormDiff U W ≤ c := by
    unfold cutNormDiff
    apply Real.iSup_le _ hc
    intro S
    apply Real.iSup_le _ hc
    intro hS
    apply Real.iSup_le _ hc
    intro T
    apply Real.iSup_le _ hc
    intro hT
    exact h_neg S hS T hT
  linarith
private theorem energy_increment_quantitative
    (W : Graphon α μ) (P : MeasurablePartition α μ) (ε : ℝ) (hε : ε > 0)
    (h_bad : ε < cutNormDiff W (stepify P W)) :
    ∃ Q : MeasurablePartition α μ,
      Refines Q P ∧ Q.parts.card ≤ 4 * P.parts.card ∧
      energy W Q ≥ energy W P + ε ^ 2 := by
  obtain ⟨S₀, hS₀, T₀, hT₀, h_integral⟩ :=
    exists_rectIntegralDiff_gt_of_cutNormDiff_gt W (stepify P W) ε h_bad
  set Q₁ := MeasurablePartition.splitAllParts P S₀ hS₀ with hQ₁_def
  set Q := MeasurablePartition.splitAllParts Q₁ T₀ hT₀ with hQ_def
  refine ⟨Q, ?_, ?_, ?_⟩
  · exact Refines.trans (MeasurablePartition.splitAllParts_refines P S₀ hS₀) (MeasurablePartition.splitAllParts_refines Q₁ T₀ hT₀)
  · calc Q.parts.card
        ≤ 2 * Q₁.parts.card := MeasurablePartition.splitAllParts_card Q₁ T₀ hT₀
      _ ≤ 2 * (2 * P.parts.card) := Nat.mul_le_mul_left 2 (MeasurablePartition.splitAllParts_card P S₀ hS₀)
      _ = 4 * P.parts.card := by ring
  · have h_energy := energy_doubleSplit_ge_sq W P S₀ hS₀ T₀ hT₀
    have h_abs_gt : ε < |rectIntegralDiff W (stepify P W) S₀ T₀| := h_integral
    have h_sq : ε ^ 2 ≤ (rectIntegralDiff W (stepify P W) S₀ T₀) ^ 2 := by
      have h1 : ε ^ 2 < |rectIntegralDiff W (stepify P W) S₀ T₀| ^ 2 := by
        exact sq_lt_sq' (by linarith [abs_nonneg (rectIntegralDiff W (stepify P W) S₀ T₀)]) h_abs_gt
      have h2 : |rectIntegralDiff W (stepify P W) S₀ T₀| ^ 2 =
          (rectIntegralDiff W (stepify P W) S₀ T₀) ^ 2 := by
        rw [sq_abs]
      linarith
    linarith
theorem energy_increment_pair
    (U : Graphon α μ) (P : MeasurablePartition α μ) (δ : ℝ) (hδ : δ > 0)
    (h_bad : δ < cutNormDiff U (stepify P U)) :
    ∃ Q : MeasurablePartition α μ,
      Refines Q P ∧ Q.parts.card ≤ 4 * P.parts.card ∧
      energy U Q ≥ energy U P + δ ^ 2 ∧
      ∀ V : Graphon α μ, energy V Q ≥ energy V P := by
  obtain ⟨S₀, hS₀, T₀, hT₀, h_integral⟩ :=
    exists_rectIntegralDiff_gt_of_cutNormDiff_gt U (stepify P U) δ h_bad
  set Q₁ := MeasurablePartition.splitAllParts P S₀ hS₀ with hQ₁_def
  set Q := MeasurablePartition.splitAllParts Q₁ T₀ hT₀ with hQ_def
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · exact Refines.trans (MeasurablePartition.splitAllParts_refines P S₀ hS₀)
      (MeasurablePartition.splitAllParts_refines Q₁ T₀ hT₀)
  · calc Q.parts.card
        ≤ 2 * Q₁.parts.card := MeasurablePartition.splitAllParts_card Q₁ T₀ hT₀
      _ ≤ 2 * (2 * P.parts.card) :=
          Nat.mul_le_mul_left 2 (MeasurablePartition.splitAllParts_card P S₀ hS₀)
      _ = 4 * P.parts.card := by ring
  · have h_energy := energy_doubleSplit_ge_sq U P S₀ hS₀ T₀ hT₀
    have h_abs_gt : δ < |rectIntegralDiff U (stepify P U) S₀ T₀| := h_integral
    have h_sq : δ ^ 2 ≤ (rectIntegralDiff U (stepify P U) S₀ T₀) ^ 2 := by
      have h1 : δ ^ 2 < |rectIntegralDiff U (stepify P U) S₀ T₀| ^ 2 :=
        sq_lt_sq' (by linarith [abs_nonneg (rectIntegralDiff U (stepify P U) S₀ T₀)]) h_abs_gt
      linarith [sq_abs (rectIntegralDiff U (stepify P U) S₀ T₀)]
    linarith
  · intro V
    have h_V := energy_doubleSplit_ge_sq V P S₀ hS₀ T₀ hT₀
    linarith [sq_nonneg (rectIntegralDiff V (stepify P V) S₀ T₀)]
noncomputable def regularityBound (ε : ℝ) : ℕ :=
  if ε ≤ 0 then 0 else 4 ^ (Nat.ceil (1 / ε ^ 2) + 1)
theorem regularity (W : Graphon α μ) (ε : ℝ) (hε : ε > 0) :
    ∃ P : MeasurablePartition α μ,
      P.parts.card ≤ regularityBound ε ∧
      cutNormDiff W (stepify P W) ≤ ε := by
  set N : ℕ := Nat.ceil (1 / ε ^ 2) + 1 with hN_def
  have h_delta_pos : ε ^ 2 > 0 := by positivity
  set δ := ε ^ 2 with hδ_def
  suffices h_iter : ∀ n : ℕ, n ≤ N → ∀ P : MeasurablePartition α μ,
      P.parts.card ≤ 4 ^ (N - n) →
      ∃ Q : MeasurablePartition α μ,
        Q.parts.card ≤ 4 ^ N ∧
        (cutNormDiff W (stepify Q W) ≤ ε ∨ energy W Q ≥ energy W P + n * δ) by
    let P₀ := trivialPartition (α := α) (μ := μ)
    have hP₀_card : P₀.parts.card ≤ 4 ^ (N - N) := by
      rw [Nat.sub_self, pow_zero, trivialPartition_card]
    obtain ⟨Q, hQ_card, hQ_result⟩ := h_iter N le_rfl P₀ hP₀_card
    rcases hQ_result with hQ_good | hQ_energy
    ·
      refine ⟨Q, ?_, hQ_good⟩
      have h_bound : regularityBound ε = 4 ^ N := by
        unfold regularityBound
        rw [if_neg (by linarith), hN_def]
      omega
    ·
      exfalso
      have h_energy_le : energy W Q ≤ 1 := energy_le_one W Q
      have h_energy_P₀ : energy W P₀ ≥ 0 := energy_nonneg W P₀
      have h_N_bound : (N : ℝ) * δ > 1 := by
        rw [hδ_def, hN_def]
        have h_ceil : (↑(Nat.ceil (1 / ε ^ 2)) : ℝ) ≥ 1 / ε ^ 2 :=
          Nat.le_ceil _
        calc (↑(Nat.ceil (1 / ε ^ 2) + 1) : ℝ) * ε ^ 2
            = (↑(Nat.ceil (1 / ε ^ 2)) + 1) * ε ^ 2 := by push_cast; ring
          _ > (1 / ε ^ 2) * ε ^ 2 := by nlinarith
          _ = 1 := by field_simp
      linarith
  intro n
  induction n with
  | zero =>
    intro _hn P hP_card
    exact ⟨P, by
      calc P.parts.card ≤ 4 ^ (N - 0) := hP_card
        _ = 4 ^ N := by simp
      , Or.inr (by simp)⟩
  | succ n ih =>
    intro hn P hP_card
    by_cases h_done : cutNormDiff W (stepify P W) ≤ ε
    · exact ⟨P, by
        calc P.parts.card ≤ 4 ^ (N - (n + 1)) := hP_card
          _ ≤ 4 ^ N := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le N _)
        , Or.inl h_done⟩
    ·
      push Not at h_done
      obtain ⟨Q, _hQ_ref, hQ_card_le, hQ_energy⟩ :=
        energy_increment_quantitative W P ε hε h_done
      have hQ_card : Q.parts.card ≤ 4 ^ (N - n) := by
        have h1 : N - n = (N - (n + 1)) + 1 := by omega
        calc Q.parts.card
            ≤ 4 * P.parts.card := hQ_card_le
          _ ≤ 4 * 4 ^ (N - (n + 1)) := Nat.mul_le_mul_left 4 hP_card
          _ = 4 ^ ((N - (n + 1)) + 1) := by ring_nf
          _ = 4 ^ (N - n) := by rw [← h1]
      obtain ⟨R, hR_card, hR_result⟩ := ih (by omega) Q hQ_card
      refine ⟨R, hR_card, ?_⟩
      rcases hR_result with hR_good | hR_energy
      · exact Or.inl hR_good
      · right
        have : (↑(n + 1) : ℝ) = ↑n + 1 := by push_cast; ring
        calc energy W R ≥ energy W Q + ↑n * δ := hR_energy
          _ ≥ (energy W P + δ) + ↑n * δ := by linarith
          _ = energy W P + (↑n + 1) * δ := by ring
          _ = energy W P + ↑(n + 1) * δ := by rw [this]
end Regularity
section Equitable
variable [IsProbabilityMeasure μ]
def IsEquitable (P : MeasurablePartition α μ) (ε : ℝ) : Prop :=
  ∀ S ∈ P.parts, |(μ S).toReal - 1 / P.parts.card| ≤ ε
omit [IsProbabilityMeasure μ] in
private noncomputable def ivtStep (μ : Measure α) (S : Set α) (C : ℕ → Set α) (r : ℝ≥0∞) :
    ℕ → ℝ≥0∞ × Set α
  | 0 => (0, S)
  | n + 1 =>
    let prev := ivtStep μ S C r n
    if prev.1 + μ (prev.2 ∩ C n) ≤ r then
      (prev.1 + μ (prev.2 ∩ C n), prev.2 \ C n)
    else
      (prev.1, prev.2 ∩ C n)
theorem exists_measurable_subset_of_measure [StandardBorelSpace α] [NullSingletonClass μ]
    {S : Set α} (hS : MeasurableSet S) {r : ℝ≥0∞} (hr : r ≤ μ S) :
    ∃ T : Set α, MeasurableSet T ∧ T ⊆ S ∧ μ T = r := by
  obtain ⟨C, hC_meas, hC_sep⟩ := exists_seq_separating α (p := MeasurableSet)
    (s₀ := univ) MeasurableSet.univ (t := univ)
  set step := ivtStep μ S C r with step_def
  let acc (n : ℕ) : ℝ≥0∞ := (step n).1
  let R (n : ℕ) : Set α := (step n).2
  have step_zero : step 0 = (0, S) := by simp [step_def, ivtStep]
  have step_succ : ∀ n, step (n + 1) =
    if (step n).1 + μ ((step n).2 ∩ C n) ≤ r then
      ((step n).1 + μ ((step n).2 ∩ C n), (step n).2 \ C n)
    else
      ((step n).1, (step n).2 ∩ C n) := fun n => by simp [step_def, ivtStep]
  have inv : ∀ n, MeasurableSet (R n) ∧ R n ⊆ S ∧ acc n ≤ r ∧ r - acc n ≤ μ (R n) := by
    intro n
    induction n with
    | zero =>
      have h0 : step 0 = (0, S) := step_zero
      refine ⟨?_, ?_, ?_, ?_⟩
      · show MeasurableSet (step 0).2; rw [h0]; exact hS
      · show (step 0).2 ⊆ S; rw [h0]
      · show (step 0).1 ≤ r; rw [h0]; exact zero_le
      · show r - (step 0).1 ≤ μ (step 0).2; rw [h0]; simpa using hr
    | succ n ih =>
      obtain ⟨hR_meas, hR_sub, hacc_le, hgap⟩ := ih
      by_cases hcond : (step n).1 + μ ((step n).2 ∩ C n) ≤ r
      ·
        have hR_eq : R (n + 1) = R n \ C n := by
          show (step (n + 1)).2 = (step n).2 \ C n
          rw [step_succ]; simp [hcond]
        have hacc_eq : acc (n + 1) = acc n + μ (R n ∩ C n) := by
          show (step (n + 1)).1 = (step n).1 + μ ((step n).2 ∩ C n)
          rw [step_succ]; simp [hcond]
        rw [show R (n + 1) = R n \ C n from hR_eq,
            show acc (n + 1) = acc n + μ (R n ∩ C n) from hacc_eq]
        refine ⟨hR_meas.diff (hC_meas n), sdiff_subset.trans hR_sub, hcond, ?_⟩
        have h_split := measure_inter_add_sdiff (μ := μ) (R n) (hC_meas n)
        rw [tsub_le_iff_right, add_comm (μ _)]
        calc r ≤ μ (R n) + acc n := tsub_le_iff_right.mp hgap
          _ = (μ (R n ∩ C n) + μ (R n \ C n)) + acc n := by rw [h_split]
          _ = (acc n + μ (R n ∩ C n)) + μ (R n \ C n) := by ring
      ·
        have hR_eq : R (n + 1) = R n ∩ C n := by
          show (step (n + 1)).2 = (step n).2 ∩ C n
          rw [step_succ]; simp [hcond]
        have hacc_eq : acc (n + 1) = acc n := by
          show (step (n + 1)).1 = (step n).1
          rw [step_succ]; simp [hcond]
        rw [show R (n + 1) = R n ∩ C n from hR_eq,
            show acc (n + 1) = acc n from hacc_eq]
        push Not at hcond
        refine ⟨hR_meas.inter (hC_meas n), inter_subset_left.trans hR_sub, hacc_le, ?_⟩
        exact tsub_le_iff_right.mpr (le_of_lt (by rwa [add_comm] at hcond))
  have hR_step_le : ∀ n, R (n + 1) ⊆ R n := by
    intro n
    show (step (n + 1)).2 ⊆ (step n).2
    rw [step_succ]
    split
    · exact sdiff_subset
    · exact inter_subset_left
  have hR_anti : Antitone R := antitone_nat_of_succ_le hR_step_le
  have hR_inter_sub : Set.Subsingleton (⋂ n, R n) := by
    intro x hx y hy
    apply hC_sep x (mem_univ _) y (mem_univ _)
    intro n
    have hx_succ : x ∈ (step (n + 1)).2 := mem_iInter.mp hx (n + 1)
    have hy_succ : y ∈ (step (n + 1)).2 := mem_iInter.mp hy (n + 1)
    rw [step_succ] at hx_succ hy_succ
    split at hx_succ
    ·
      split at hy_succ
      · exact iff_of_false hx_succ.2 hy_succ.2
      ·
        contradiction
    ·
      split at hy_succ
      · contradiction
      · exact iff_of_true hx_succ.2 hy_succ.2
  have hR_inter_zero : μ (⋂ n, R n) = 0 := hR_inter_sub.measure_zero μ
  have hR_tendsto : Filter.Tendsto (μ ∘ R) Filter.atTop (nhds 0) := by
    rw [← hR_inter_zero]
    exact tendsto_measure_iInter_atTop
      (fun n => (inv n).1.nullMeasurableSet) hR_anti
      ⟨0, by show μ (step 0).2 ≠ ⊤; rw [step_zero]; exact measure_ne_top μ S⟩
  have hacc_sup : ⨆ n, acc n = r := by
    apply le_antisymm
    · exact iSup_le fun n => (inv n).2.2.1
    · apply ENNReal.le_of_forall_pos_le_add
      intro ε hε _
      rw [ENNReal.tendsto_atTop_zero] at hR_tendsto
      obtain ⟨N, hN⟩ := hR_tendsto ε (ENNReal.coe_pos.mpr hε)
      have hN' := hN N (le_refl _)
      have hacc_le_r := (inv N).2.2.1
      have hgap := (inv N).2.2.2
      calc r = (r - acc N) + acc N := (tsub_add_cancel_of_le hacc_le_r).symm
        _ ≤ μ (R N) + acc N := by gcongr
        _ ≤ ↑ε + acc N := by gcongr; exact hN'
        _ ≤ ↑ε + ⨆ n, acc n := by gcongr; exact le_iSup acc N
        _ = (⨆ n, acc n) + ↑ε := add_comm _ _
  let sel (n : ℕ) : Set α :=
    if (step n).1 + μ ((step n).2 ∩ C n) ≤ r then (step n).2 ∩ C n else ∅
  have hsel_meas : ∀ n, MeasurableSet (sel n) := by
    intro n; simp only [sel]; split
    · exact (inv n).1.inter (hC_meas n)
    · exact MeasurableSet.empty
  have hsel_sub_R : ∀ n, sel n ⊆ R n := by
    intro n; simp only [sel]; split
    · exact inter_subset_left
    · exact empty_subset _
  have hsel_sub_S : ∀ n, sel n ⊆ S := fun n => (hsel_sub_R n).trans (inv n).2.1
  have hsel_disj_R : ∀ n, Disjoint (sel n) (R (n + 1)) := by
    intro n
    simp only [sel]
    split
    · case isTrue h =>
      have hR_next : (step (n + 1)).2 = (step n).2 \ C n := by
        rw [step_succ]; simp [h]
      show Disjoint ((step n).2 ∩ C n) (step (n + 1)).2
      rw [hR_next]
      exact disjoint_of_subset_left inter_subset_right disjoint_sdiff_right
    ·
      exact empty_disjoint _
  have hsel_pairwise : Pairwise fun i j => Disjoint (sel i) (sel j) := by
    intro m n hmn
    rcases Nat.lt_or_gt_of_ne hmn with h | h
    · exact Disjoint.mono_right (hsel_sub_R n)
        (Disjoint.mono_right (hR_anti (Nat.succ_le_of_lt h)) (hsel_disj_R m))
    · exact (Disjoint.mono_right (hsel_sub_R m)
        (Disjoint.mono_right (hR_anti (Nat.succ_le_of_lt h)) (hsel_disj_R n))).symm
  have hacc_step : ∀ n, acc (n + 1) = acc n + μ (sel n) := by
    intro n
    show (step (n + 1)).1 = (step n).1 + μ (sel n)
    rw [step_succ]
    simp only [sel]
    split
    · rfl
    · simp [measure_empty]
  refine ⟨⋃ n, sel n, MeasurableSet.iUnion hsel_meas,
    iUnion_subset hsel_sub_S, ?_⟩
  rw [measure_iUnion (fun i j hij => hsel_pairwise hij) hsel_meas]
  have : ∑' n, μ (sel n) = ⨆ n, acc n := by
    have hpartial : ∀ n, ∑ i ∈ Finset.range n, μ (sel i) = acc n := by
      intro n
      induction n with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        show (0 : ℝ≥0∞) = (step 0).1
        rw [step_zero]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, hacc_step]
    rw [ENNReal.tsum_eq_iSup_nat]
    congr 1; ext n; exact hpartial n
  rw [this, hacc_sup]
theorem exists_equal_chunks_inside [StandardBorelSpace α] [NullSingletonClass μ]
    {S : Set α} (hS : MeasurableSet S) {q : ℕ} (hq : 0 < q) :
    ∀ n : ℕ, (n : ℝ≥0∞) / q ≤ μ S →
    ∃ A : Fin n → Set α, (∀ i, MeasurableSet (A i)) ∧ (∀ i, A i ⊆ S) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ (∀ i, μ (A i) = 1 / q) := by
  intro n
  induction n generalizing S with
  | zero => intro _; exact ⟨Fin.elim0, (·.elim0), (·.elim0), (fun a _ _ => a.elim0), (·.elim0)⟩
  | succ n ih =>
    intro hqn
    have hqE : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq.ne'
    have h1q_top : (1 : ℝ≥0∞) / q ≠ ⊤ := by simp [hqE]
    have hsucc : ((n + 1 : ℕ) : ℝ≥0∞) / q = (n : ℝ≥0∞) / q + 1 / q := by
      rw [← ENNReal.add_div]; norm_cast
    have h1q_le : (1 : ℝ≥0∞) / q ≤ μ S :=
      le_trans (by rw [hsucc]; exact le_add_self) hqn
    obtain ⟨A0, hA0_meas, hA0_sub, hA0_mu⟩ := exists_measurable_subset_of_measure hS h1q_le
    have hS'_meas : MeasurableSet (S \ A0) := hS.diff hA0_meas
    have hS'_mu : μ (S \ A0) = μ S - 1 / q := by
      rw [measure_sdiff hA0_sub hA0_meas.nullMeasurableSet (by rw [hA0_mu]; exact h1q_top), hA0_mu]
    have hqn' : (n : ℝ≥0∞) / q ≤ μ (S \ A0) := by
      rw [hS'_mu]
      refine ENNReal.le_sub_of_add_le_left h1q_top ?_
      rw [add_comm, ← hsucc]; exact hqn
    obtain ⟨A', hA'_meas, hA'_sub, hA'_disj, hA'_mu⟩ := ih hS'_meas hqn'
    have hA0_disj_A' : ∀ l, Disjoint A0 (A' l) := fun l =>
      Set.disjoint_left.mpr (fun x hx0 hxl => (hA'_sub l hxl).2 hx0)
    refine ⟨Fin.cons A0 A', Fin.cases hA0_meas hA'_meas,
      Fin.cases hA0_sub (fun j => (hA'_sub j).trans Set.sdiff_subset), ?_, Fin.cases hA0_mu hA'_mu⟩
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ l => simpa using hA0_disj_A' l
    | succ k =>
      induction j using Fin.cases with
      | zero => simpa using (hA0_disj_A' k).symm
      | succ l =>
        simp only [Fin.cons_succ]
        exact hA'_disj (fun h => hij (congrArg Fin.succ h))
theorem exists_one_over_q_chunks_with_remainder [StandardBorelSpace α] [NullSingletonClass μ]
    {P : Set α} (hP : MeasurableSet P) {q : ℕ} (hq : 0 < q) :
    ∃ (n : ℕ) (A : Fin n → Set α),
      (∀ i, MeasurableSet (A i)) ∧ (∀ i, A i ⊆ P) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ (∀ i, μ (A i) = 1 / q) ∧
      μ (P \ ⋃ i, A i) < 1 / q := by
  have hPfin : μ P ≠ ⊤ := measure_ne_top μ P
  have hqE : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq.ne'
  have hqT : (q : ℝ≥0∞) ≠ ⊤ := by simp
  set x : ℝ := (μ P).toReal * q with hx_def
  set n : ℕ := ⌊x⌋₊ with hn_def
  have hx_nn : 0 ≤ x := by positivity
  have hPq : μ P * q = ENNReal.ofReal x := by
    rw [hx_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hPfin,
      ENNReal.ofReal_natCast]
  have hnP : (n : ℝ≥0∞) ≤ μ P * q := by
    rw [hPq]
    calc (n : ℝ≥0∞) = ENNReal.ofReal n := (ENNReal.ofReal_natCast n).symm
      _ ≤ ENNReal.ofReal x := ENNReal.ofReal_le_ofReal (Nat.floor_le hx_nn)
  have hle : (n : ℝ≥0∞) / q ≤ μ P := (ENNReal.div_le_iff hqE hqT).mpr hnP
  obtain ⟨A, hA_meas, hA_sub, hA_disj, hA_mu⟩ := exists_equal_chunks_inside hP hq n hle
  have hUmeas : MeasurableSet (⋃ i, A i) := MeasurableSet.iUnion hA_meas
  have hUsub : (⋃ i, A i) ⊆ P := Set.iUnion_subset hA_sub
  have hUmu : μ (⋃ i, A i) = (n : ℝ≥0∞) / q := by
    rw [measure_iUnion (fun i j hij => hA_disj hij) hA_meas, tsum_fintype]
    simp only [hA_mu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div]
  have hUne : μ (⋃ i, A i) ≠ ⊤ := by rw [hUmu]; exact ENNReal.div_ne_top (by simp) hqE
  refine ⟨n, A, hA_meas, hA_sub, hA_disj, hA_mu, ?_⟩
  rw [measure_sdiff hUsub hUmeas.nullMeasurableSet hUne, hUmu]
  have hlt : μ P < ((n : ℝ≥0∞) + 1) / q := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hqE) (Or.inl hqT), hPq]
    calc ENNReal.ofReal x < ENNReal.ofReal (n + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx_nn).mpr (Nat.lt_floor_add_one x)
      _ = (n : ℝ≥0∞) + 1 := by rw [ENNReal.ofReal_add (by positivity) zero_le_one]; norm_num
  have hkey : μ P < (n : ℝ≥0∞) / q + 1 / q := by rw [ENNReal.div_add_div_same]; exact hlt
  exact (ENNReal.sub_lt_iff_lt_left (ENNReal.div_ne_top (by simp) hqE) hle).mpr hkey
private lemma sum_measure_parts_eq_one (P : MeasurablePartition α μ) :
    ∑ S ∈ P.parts, μ S = 1 := by
  have hcov : (⋃ S ∈ P.parts, S) =ᵐ[μ] (Set.univ : Set α) := by
    rw [ae_eq_univ]
    have hsub : {x | x ∉ ⋃ S ∈ P.parts, S} ⊆ {x | ¬ ∃ S ∈ P.parts, x ∈ S} := by
      intro x hx hcon
      exact hx (Set.mem_biUnion hcon.choose_spec.1 hcon.choose_spec.2)
    apply measure_mono_null hsub
    rw [← ae_iff]; exact P.ae_covers
  calc ∑ S ∈ P.parts, μ S
      = μ (⋃ S ∈ P.parts, S) :=
        (measure_biUnion_finset (f := id) P.pairwiseDisjoint P.measurable_parts).symm
    _ = μ Set.univ := measure_congr hcov
    _ = 1 := measure_univ
omit [IsProbabilityMeasure μ] in
private lemma partition_of_disjoint_family {ι : Type*} [Fintype ι] {q : ℕ}
    (C : ι → Set α) (hmeas : ∀ i, MeasurableSet (C i))
    (hdisj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hmu : ∀ i, μ (C i) = 1 / q)
    (hcov : ∀ᵐ x ∂μ, ∃ i, x ∈ C i) :
    ∃ Q : MeasurablePartition α μ,
      Q.parts = Finset.image C Finset.univ ∧
      Q.parts.card = Fintype.card ι ∧
      (∀ A ∈ Q.parts, μ A = 1 / q) := by
  have hne : ∀ i, (C i).Nonempty := by
    intro i
    apply nonempty_of_measure_ne_zero (μ := μ)
    rw [hmu i]
    exact (ENNReal.div_pos one_ne_zero (ENNReal.natCast_ne_top q)).ne'
  have hinj : Function.Injective C := by
    intro i j hij
    by_contra hne'
    have hd : Disjoint (C i) (C j) := hdisj hne'
    rw [hij, disjoint_self] at hd
    exact (hne j).ne_empty hd
  refine ⟨{
    parts := Finset.image C Finset.univ
    measurable_parts := ?_
    pairwiseDisjoint := ?_
    ae_covers := ?_ }, rfl, ?_, ?_⟩
  · intro A hA
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hA
    obtain ⟨i, rfl⟩ := hA
    exact hmeas i
  · intro A hA B hB hAB
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hA hB
    obtain ⟨i, rfl⟩ := hA
    obtain ⟨j, rfl⟩ := hB
    exact hdisj (fun h => hAB (by rw [h]))
  · filter_upwards [hcov] with x ⟨i, hxi⟩
    exact ⟨C i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hxi⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  · intro A hA
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hA
    obtain ⟨i, rfl⟩ := hA
    exact hmu i
set_option maxHeartbeats 1600000 in
theorem exists_equipartition_almost_refining [StandardBorelSpace α] [NullSingletonClass μ]
    (P : MeasurablePartition α μ) {q : ℕ} (hq : 0 < q) :
    ∃ Q : MeasurablePartition α μ,
      Q.parts.card = q ∧
      (∀ A ∈ Q.parts, μ A = (1 : ℝ≥0∞) / q) ∧
      ∃ bad : Set α, MeasurableSet bad ∧ μ bad ≤ (P.parts.card : ℝ≥0∞) / q ∧
        ∀ A ∈ Q.parts, ∃ S ∈ P.parts, A \ bad ⊆ S := by
  classical
  have hqE : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq.ne'
  have hqT : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  have hnq_top : ∀ k : ℕ, (k : ℝ≥0∞) / q ≠ ⊤ :=
    fun k => ENNReal.div_ne_top (ENNReal.natCast_ne_top k) hqE
  have hchunks : ∀ S : {S // S ∈ P.parts}, ∃ (n : ℕ) (A : Fin n → Set α),
      (∀ i, MeasurableSet (A i)) ∧ (∀ i, A i ⊆ S.1) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ (∀ i, μ (A i) = 1 / q) ∧
      μ (S.1 \ ⋃ i, A i) < 1 / q :=
    fun S => exists_one_over_q_chunks_with_remainder (P.measurableSet_part S.2) hq
  choose n ch hch_meas hch_sub hch_disj hch_mu hch_rem using hchunks
  set m := P.parts.card with hm_def
  set C₁ : ((S : {S // S ∈ P.parts}) × Fin (n S)) → Set α := fun p => ch p.1 p.2 with hC₁_def
  set N := Fintype.card ((S : {S // S ∈ P.parts}) × Fin (n S)) with hN_def
  have hN_sum : N = ∑ S : {S // S ∈ P.parts}, n S := by rw [hN_def, Fintype.card_sigma]; simp
  have hC₁_meas : ∀ p, MeasurableSet (C₁ p) := fun p => hch_meas p.1 p.2
  have hC₁_mu : ∀ p, μ (C₁ p) = 1 / q := fun p => hch_mu p.1 p.2
  have hC₁_disj : Pairwise (fun p q => Disjoint (C₁ p) (C₁ q)) := by
    rintro ⟨S, i⟩ ⟨S', i'⟩ hpp'
    by_cases hS : S = S'
    · subst hS
      have hii : i ≠ i' := by rintro rfl; exact hpp' rfl
      exact hch_disj S hii
    · have hSS : S.1 ≠ S'.1 := fun h => hS (Subtype.ext h)
      exact (P.pairwiseDisjoint (Finset.mem_coe.mpr S.2) (Finset.mem_coe.mpr S'.2) hSS).mono
        (hch_sub S i) (hch_sub S' i')
  set Chunks := ⋃ p, C₁ p with hChunks_def
  have hChunks_meas : MeasurableSet Chunks := MeasurableSet.iUnion hC₁_meas
  have hChunks_mu : μ Chunks = (N : ℝ≥0∞) / q := by
    rw [hChunks_def, measure_iUnion hC₁_disj hC₁_meas, tsum_fintype]
    simp only [hC₁_mu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, hN_def]
  have hChunks_le : (N : ℝ≥0∞) / q ≤ 1 := by
    rw [← hChunks_mu, ← measure_univ (μ := μ)]; exact measure_mono (subset_univ _)
  have hNq : N ≤ q := by
    have hle : (N : ℝ≥0∞) ≤ q := by
      have := (ENNReal.div_le_iff hqE hqT).mp hChunks_le; rwa [one_mul] at this
    exact_mod_cast hle
  have hcell : ∀ S : {S // S ∈ P.parts}, μ S.1 < (↑(n S) + 1) / q := by
    intro S
    have hUsub : (⋃ i, ch S i) ⊆ S.1 := Set.iUnion_subset (hch_sub S)
    have hUmu : μ (⋃ i, ch S i) = ↑(n S) / q := by
      rw [measure_iUnion (fun i j hij => hch_disj S hij) (hch_meas S), tsum_fintype]
      simp only [hch_mu S, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div]
    calc μ S.1 = μ ((⋃ i, ch S i) ∪ (S.1 \ ⋃ i, ch S i)) := by rw [Set.union_sdiff_cancel hUsub]
      _ ≤ μ (⋃ i, ch S i) + μ (S.1 \ ⋃ i, ch S i) := measure_union_le _ _
      _ < ↑(n S) / q + 1 / q := by
          rw [hUmu]; exact ENNReal.add_lt_add_left (hnq_top _) (hch_rem S)
      _ = (↑(n S) + 1) / q := by rw [ENNReal.div_add_div_same]
  have hqNm : (q : ℝ≥0∞) ≤ (N : ℝ≥0∞) + m := by
    have hsum1 : ∑ S : {S // S ∈ P.parts}, μ S.1 = 1 := by
      rw [Finset.sum_coe_sort P.parts (fun S => μ S)]; exact sum_measure_parts_eq_one P
    have hstep : ∀ S : {S // S ∈ P.parts}, μ S.1 * q ≤ ↑(n S) + 1 :=
      fun S => le_of_lt ((ENNReal.lt_div_iff_mul_lt (Or.inl hqE) (Or.inl hqT)).mp (hcell S))
    calc (q : ℝ≥0∞) = (∑ S : {S // S ∈ P.parts}, μ S.1) * q := by rw [hsum1, one_mul]
      _ = ∑ S : {S // S ∈ P.parts}, μ S.1 * q := by rw [Finset.sum_mul]
      _ ≤ ∑ S : {S // S ∈ P.parts}, (↑(n S) + 1) := Finset.sum_le_sum (fun S _ => hstep S)
      _ = (N : ℝ≥0∞) + m := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
            hN_sum, Nat.cast_sum]
          simp [hm_def]
  have hqNm_nat : q ≤ N + m := by
    have : (q : ℝ≥0∞) ≤ ((N + m : ℕ) : ℝ≥0∞) := by push_cast; exact hqNm
    exact_mod_cast this
  have hqNm' : q - N ≤ m := by omega
  set bad := Chunksᶜ with hbad_def
  have hbad_meas : MeasurableSet bad := hChunks_meas.compl
  have hChunks_ne_top : μ Chunks ≠ ⊤ := by rw [hChunks_mu]; exact hnq_top N
  have hbad_mu : μ bad = ((q - N : ℕ) : ℝ≥0∞) / q := by
    have hadd : ((q - N : ℕ) : ℝ≥0∞) / q + (N : ℝ≥0∞) / q = 1 := by
      rw [ENNReal.div_add_div_same, ← Nat.cast_add, Nat.sub_add_cancel hNq,
        ENNReal.div_self hqE hqT]
    rw [hbad_def, measure_compl hChunks_meas hChunks_ne_top, measure_univ, hChunks_mu, ← hadd,
      ENNReal.add_sub_cancel_right (hnq_top N)]
  have hbad_ge : ((q - N : ℕ) : ℝ≥0∞) / q ≤ μ bad := le_of_eq hbad_mu.symm
  obtain ⟨f, hf_meas, hf_sub, hf_disj, hf_mu⟩ :=
    exists_equal_chunks_inside hbad_meas hq (q - N) hbad_ge
  have hUfill_sub : (⋃ k, f k) ⊆ bad := Set.iUnion_subset hf_sub
  have hUfill_meas : MeasurableSet (⋃ k, f k) := MeasurableSet.iUnion hf_meas
  have hfill_mu : μ (⋃ k, f k) = ((q - N : ℕ) : ℝ≥0∞) / q := by
    rw [measure_iUnion (fun i j hij => hf_disj hij) hf_meas, tsum_fintype]
    simp only [hf_mu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div]
  have hbadfill_null : μ (bad \ ⋃ k, f k) = 0 := by
    rw [measure_sdiff hUfill_sub hUfill_meas.nullMeasurableSet (by rw [hfill_mu]; exact hnq_top _),
      hbad_mu, hfill_mu, tsub_self]
  set C : (((S : {S // S ∈ P.parts}) × Fin (n S)) ⊕ Fin (q - N)) → Set α :=
    Sum.elim C₁ f with hC_def
  have hC_meas : ∀ i, MeasurableSet (C i) := by rintro (p | k); exacts [hC₁_meas p, hf_meas k]
  have hC_mu : ∀ i, μ (C i) = 1 / q := by rintro (p | k); exacts [hC₁_mu p, hf_mu k]
  have hC₁_sub_Chunks : ∀ p, C₁ p ⊆ Chunks := fun p => Set.subset_iUnion C₁ p
  have hC_disj : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    rintro (p | k) (p' | k') hij
    · exact hC₁_disj (fun h => hij (by rw [h]))
    · exact Disjoint.mono (hC₁_sub_Chunks p) (hf_sub k') disjoint_compl_right
    · exact (Disjoint.mono (hC₁_sub_Chunks p') (hf_sub k) disjoint_compl_right).symm
    · exact hf_disj (fun h => hij (by rw [h]))
  have hC_cov : ∀ᵐ x ∂μ, ∃ i, x ∈ C i := by
    rw [ae_iff]
    refine measure_mono_null ?_ hbadfill_null
    intro x hx
    refine ⟨fun hxCh => ?_, fun hxf => ?_⟩
    · obtain ⟨p, hxp⟩ := Set.mem_iUnion.mp hxCh
      exact hx ⟨Sum.inl p, hxp⟩
    · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxf
      exact hx ⟨Sum.inr k, hxk⟩
  obtain ⟨Q, hQparts, hQcard, hQmu⟩ :=
    partition_of_disjoint_family C hC_meas hC_disj hC_mu hC_cov
  have hQcard_q : Q.parts.card = q := by
    rw [hQcard, Fintype.card_sum, Fintype.card_fin, ← hN_def]; omega
  have hPne : P.parts.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sum_measure_parts_eq_one P
    rw [h, Finset.sum_empty] at this
    exact one_ne_zero this.symm
  obtain ⟨S₀, hS₀⟩ := hPne
  refine ⟨Q, hQcard_q, hQmu, bad, hbad_meas, ?_, ?_⟩
  · rw [hbad_mu]; gcongr
  · intro A hA
    rw [hQparts] at hA
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hA
    obtain ⟨i, rfl⟩ := hA
    rcases i with p | k
    · exact ⟨p.1.1, p.1.2, Set.sdiff_subset.trans (hch_sub p.1 p.2)⟩
    · exact ⟨S₀, hS₀, fun x hx => absurd (hf_sub k hx.1) hx.2⟩
private theorem exists_equal_measure_partition [StandardBorelSpace α] [NullSingletonClass μ]
    {S : Set α} (hS : MeasurableSet S) (hfin : μ S ≠ ⊤) (hne : μ S ≠ 0)
    {n : ℕ} (hn : 0 < n) :
    ∃ pieces : Finset (Set α),
      pieces.card = n ∧
      (∀ T ∈ pieces, MeasurableSet T) ∧
      (∀ T ∈ pieces, T ⊆ S) ∧
      (pieces : Set (Set α)).PairwiseDisjoint id ∧
      (∀ T ∈ pieces, μ T = μ S / n) ∧
      (∀ᵐ x ∂μ, x ∈ S → ∃ T ∈ pieces, x ∈ T) := by
  set q := μ S / (n : ℝ≥0∞) with hq_def
  have hn_ne : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hn_top : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hq_ne_top : q ≠ ⊤ := ENNReal.div_ne_top hfin hn_ne
  have hq_pos : 0 < q := ENNReal.div_pos hne hn_top
  suffices h_helper : ∀ (m : ℕ) (R : Set α),
      MeasurableSet R → R ⊆ S → μ R = ↑m * q →
      ∃ pieces : Finset (Set α),
        pieces.card = m ∧
        (∀ T ∈ pieces, MeasurableSet T) ∧
        (∀ T ∈ pieces, T ⊆ R) ∧
        (pieces : Set (Set α)).PairwiseDisjoint id ∧
        (∀ T ∈ pieces, μ T = q) ∧
        (∀ᵐ x ∂μ, x ∈ R → ∃ T ∈ pieces, x ∈ T) by
    have hmuS : μ S = ↑n * q := (ENNReal.mul_div_cancel hn_ne hn_top).symm
    obtain ⟨pieces, hcard, hmeas, hsub, hdisj, hmu, hcov⟩ := h_helper n S hS Subset.rfl hmuS
    exact ⟨pieces, hcard, hmeas, hsub, hdisj, hmu, hcov⟩
  intro m
  induction m with
  | zero =>
    intro R hR_meas _hR_sub hR_mu
    refine ⟨∅, Finset.card_empty, by simp, by simp, by simp, by simp, ?_⟩
    simp only [Nat.cast_zero, zero_mul] at hR_mu
    rw [ae_iff]
    refine measure_mono_null ?_ hR_mu
    intro x hx
    exact (Classical.not_imp.mp hx).1
  | succ m ih =>
    intro R hR_meas hR_sub hR_mu
    have hq_le : q ≤ μ R := by
      rw [hR_mu]
      exact le_mul_of_one_le_left (zero_le)
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero m))
    obtain ⟨T, hT_meas, hT_sub, hT_mu⟩ := exists_measurable_subset_of_measure hR_meas hq_le
    set R' := R \ T with hR'_def
    have hR'_meas : MeasurableSet R' := hR_meas.diff hT_meas
    have hR'_sub : R' ⊆ S := sdiff_subset.trans hR_sub
    have hT_mu_ne_top : μ T ≠ ⊤ := by rw [hT_mu]; exact hq_ne_top
    have hR'_mu : μ R' = ↑m * q := by
      have h_diff := measure_sdiff hT_sub hT_meas.nullMeasurableSet hT_mu_ne_top
      rw [h_diff, hR_mu, hT_mu]
      rw [show (↑(m + 1) : ℝ≥0∞) = ↑m + 1 from by push_cast; ring]
      rw [add_mul, one_mul]
      exact ENNReal.add_sub_cancel_right hq_ne_top
    obtain ⟨pieces_old, hcard_old, hmeas_old, hsub_old, hdisj_old, hmu_old, hcov_old⟩ :=
      ih R' hR'_meas hR'_sub hR'_mu
    have hT_notin : T ∉ pieces_old := by
      intro hT_in
      have hT_sub_R' : T ⊆ R' := hsub_old T hT_in
      have hT_ne : μ T ≠ 0 := by rw [hT_mu]; exact ne_of_gt hq_pos
      have hT_nonempty : T.Nonempty := nonempty_of_measure_ne_zero hT_ne
      obtain ⟨x, hx⟩ := hT_nonempty
      exact (hT_sub_R' hx).2 hx
    refine ⟨Finset.cons T pieces_old hT_notin, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ·
      rw [Finset.card_cons, hcard_old]
    ·
      intro U hU
      rw [Finset.mem_cons] at hU
      rcases hU with rfl | hU
      · exact hT_meas
      · exact hmeas_old U hU
    ·
      intro U hU
      rw [Finset.mem_cons] at hU
      rcases hU with rfl | hU
      · exact hT_sub
      · exact (hsub_old U hU).trans sdiff_subset
    ·
      intro U₁ hU₁ U₂ hU₂ hne₁₂
      rw [Finset.mem_coe, Finset.mem_cons] at hU₁ hU₂
      rcases hU₁ with rfl | hU₁ <;> rcases hU₂ with rfl | hU₂
      · exact absurd rfl hne₁₂
      ·
        exact disjoint_sdiff_self_right.mono_right (hsub_old U₂ hU₂)
      ·
        exact (disjoint_sdiff_self_right.mono_right (hsub_old U₁ hU₁)).symm
      ·
        exact hdisj_old (Finset.mem_coe.mpr hU₁) (Finset.mem_coe.mpr hU₂) hne₁₂
    ·
      intro U hU
      rw [Finset.mem_cons] at hU
      rcases hU with rfl | hU
      · exact hT_mu
      · exact hmu_old U hU
    ·
      have hcov_old' := hcov_old
      rw [ae_iff] at hcov_old' ⊢
      refine measure_mono_null ?_ hcov_old'
      intro x hx
      have ⟨hxR, hx_none⟩ := Classical.not_imp.mp hx
      apply Classical.not_imp.mpr
      exact ⟨⟨hxR, fun hxT => hx_none ⟨T, Finset.mem_cons_self T pieces_old, hxT⟩⟩,
        fun ⟨U, hU, hxU⟩ => hx_none ⟨U, Finset.mem_cons_of_mem hU, hxU⟩⟩
private theorem exists_equitable_refinement_construction [StandardBorelSpace α] [NullSingletonClass μ]
    (P : MeasurablePartition α μ) (ε : ℝ) (hε : ε > 0) :
    ∃ Q : MeasurablePartition α μ,
      Refines Q P ∧
      IsEquitable Q ε ∧
      Q.parts.card ≤ P.parts.card * ⌈1 / ε⌉₊ := by
  set m := ⌈1 / ε⌉₊ with hm_def
  have hm_pos : 0 < m := by
    rw [hm_def]; exact Nat.ceil_pos.mpr (div_pos one_pos hε)
  have hm_inv_le : (1 : ℝ) / m ≤ ε := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]
    calc (1 : ℝ) = (1 / ε) * ε := by field_simp
      _ ≤ ↑m * ε := by
        apply mul_le_mul_of_nonneg_right _ hε.le
        exact Nat.le_ceil (1 / ε)
      _ = ε * ↑m := by ring
  classical
  have h_split_pos : ∀ S ∈ P.parts, μ S ≠ 0 → ∃ pieces : Finset (Set α),
      pieces.card = m ∧
      (∀ T ∈ pieces, MeasurableSet T) ∧
      (∀ T ∈ pieces, T ⊆ S) ∧
      (pieces : Set (Set α)).PairwiseDisjoint id ∧
      (∀ T ∈ pieces, μ T = μ S / m) ∧
      (∀ᵐ x ∂μ, x ∈ S → ∃ T ∈ pieces, x ∈ T) := by
    intro S hS hμS
    exact exists_equal_measure_partition (P.measurableSet_part hS)
      (measure_ne_top μ S) hμS hm_pos
  choose gp hgp_card hgp_meas hgp_sub hgp_disj hgp_measure hgp_covers
    using h_split_pos
  let g : (S : Set α) → S ∈ P.parts → Finset (Set α) :=
    fun S hS => if hμS : μ S = 0 then {S} else gp S hS hμS
  have hg_meas : ∀ S (hS : S ∈ P.parts), ∀ T ∈ g S hS, MeasurableSet T := by
    intro S hS T hT
    by_cases hμS : μ S = 0
    · simp only [g, dif_pos hμS, Finset.mem_singleton] at hT; subst hT
      exact P.measurableSet_part hS
    · exact hgp_meas S hS hμS T (by simp only [g, dif_neg hμS] at hT; exact hT)
  have hg_sub : ∀ S (hS : S ∈ P.parts), ∀ T ∈ g S hS, T ⊆ S := by
    intro S hS T hT
    by_cases hμS : μ S = 0
    · simp only [g, dif_pos hμS, Finset.mem_singleton] at hT; subst hT; exact Set.Subset.rfl
    · exact hgp_sub S hS hμS T (by simp only [g, dif_neg hμS] at hT; exact hT)
  have hg_disj : ∀ S (hS : S ∈ P.parts),
      ((g S hS : Set (Set α)).PairwiseDisjoint id) := by
    intro S hS
    by_cases hμS : μ S = 0
    · simp only [g, dif_pos hμS]; intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    · simp only [g, dif_neg hμS]; exact hgp_disj S hS hμS
  have hg_measure : ∀ S (hS : S ∈ P.parts), ∀ T ∈ g S hS, μ T = μ S / m := by
    intro S hS T hT
    by_cases hμS : μ S = 0
    · simp only [g, dif_pos hμS, Finset.mem_singleton] at hT; subst hT
      rw [hμS]; simp only [ENNReal.zero_div]
    · exact hgp_measure S hS hμS T (by simp only [g, dif_neg hμS] at hT; exact hT)
  have hg_covers : ∀ S (hS : S ∈ P.parts),
      ∀ᵐ x ∂μ, x ∈ S → ∃ T ∈ g S hS, x ∈ T := by
    intro S hS
    by_cases hμS : μ S = 0
    · simp only [g, dif_pos hμS]
      filter_upwards with x hxS
      exact ⟨S, Finset.mem_singleton_self S, hxS⟩
    · simp only [g, dif_neg hμS]; exact hgp_covers S hS hμS
  have hg_card_le : ∀ S (hS : S ∈ P.parts), (g S hS).card ≤ m := by
    intro S hS
    by_cases hμS : μ S = 0
    · simp only [g, dif_pos hμS, Finset.card_singleton]; omega
    · simp only [g, dif_neg hμS]; exact le_of_eq (hgp_card S hS hμS)
  let f : Set α → Finset (Set α) := fun S => if h : S ∈ P.parts then g S h else ∅
  have hf_eq : ∀ S (hS : S ∈ P.parts), f S = g S hS := fun S hS => dif_pos hS
  refine ⟨{
    parts := P.parts.biUnion f
    measurable_parts := ?_
    pairwiseDisjoint := ?_
    ae_covers := ?_
  }, ?_, ?_, ?_⟩
  · intro T hT
    rw [Finset.mem_biUnion] at hT
    obtain ⟨S, hS, hTf⟩ := hT
    rw [hf_eq S hS] at hTf
    exact hg_meas S hS T hTf
  · intro T₁ hT₁ T₂ hT₂ hne
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe] at hT₁ hT₂
    obtain ⟨S₁, hS₁, hT₁f⟩ := hT₁
    obtain ⟨S₂, hS₂, hT₂f⟩ := hT₂
    rw [hf_eq S₁ hS₁] at hT₁f
    rw [hf_eq S₂ hS₂] at hT₂f
    by_cases hS : S₁ = S₂
    · subst hS
      exact hg_disj S₁ hS₁ hT₁f hT₂f hne
    · exact (P.pairwiseDisjoint hS₁ hS₂ hS).mono
        (hg_sub S₁ hS₁ T₁ hT₁f) (hg_sub S₂ hS₂ T₂ hT₂f)
  · have h_ae_list : ∀ S ∈ P.parts,
        ∀ᵐ x ∂μ, x ∈ S → ∃ T ∈ P.parts.biUnion f, x ∈ T := by
      intro S hS
      filter_upwards [hg_covers S hS] with x hx hxS
      obtain ⟨T, hTf, hxT⟩ := hx hxS
      exact ⟨T, Finset.mem_biUnion.mpr ⟨S, hS, by rw [hf_eq S hS]; exact hTf⟩, hxT⟩
    filter_upwards [P.ae_covers, (Filter.eventually_all_finset P.parts).mpr h_ae_list]
        with x ⟨S, hS, hxS⟩ h_all
    exact h_all S hS hxS
  · intro T hT
    rw [Finset.mem_biUnion] at hT
    obtain ⟨S, hS, hTf⟩ := hT
    rw [hf_eq S hS] at hTf
    exact ⟨S, hS, hg_sub S hS T hTf⟩
  · intro T hT
    rw [Finset.mem_biUnion] at hT
    obtain ⟨S, hS, hTf⟩ := hT
    rw [hf_eq S hS] at hTf
    have hT_meas_le : (μ T).toReal ≤ 1 / (m : ℝ) := by
      rw [hg_measure S hS T hTf, ENNReal.toReal_div, ENNReal.toReal_natCast]
      apply div_le_div_of_nonneg_right _ (Nat.cast_pos.mpr hm_pos).le
      calc (μ S).toReal ≤ (μ Set.univ).toReal :=
            ENNReal.toReal_mono (measure_ne_top μ _) (μ.mono (Set.subset_univ _))
        _ = 1 := by simp [measure_univ]
    have hT_meas_nonneg : 0 ≤ (μ T).toReal := ENNReal.toReal_nonneg
    have hcard_ge_m : m ≤ (P.parts.biUnion f).card := by
      obtain ⟨S₀, hS₀, hμS₀⟩ : ∃ S₀ ∈ P.parts, μ S₀ ≠ 0 := by
        by_contra h_all; push Not at h_all
        have h_not_in : ∀ S ∈ P.parts, ∀ᵐ x ∂μ, x ∉ S := by
          intro S' hS'
          rw [ae_iff, show ({x : α | ¬x ∉ S'} : Set α) = S' from Set.ext (fun _ => not_not)]
          exact h_all S' hS'
        have h_false : ∀ᵐ x ∂μ, False := by
          filter_upwards [P.ae_covers,
            (Filter.eventually_all_finset P.parts).mpr h_not_in]
            with x ⟨S', hS', hxS'⟩ h_all'
          exact h_all' S' hS' hxS'
        rw [ae_iff, show ({x : α | ¬False} : Set α) = Set.univ from
          Set.ext (fun _ => ⟨fun _ => trivial, fun _ => not_false⟩),
          measure_univ] at h_false
        exact one_ne_zero h_false
      calc m = (f S₀).card := by
              rw [hf_eq S₀ hS₀]; simp only [g, dif_neg hμS₀]
              exact (hgp_card S₀ hS₀ hμS₀).symm
        _ ≤ (P.parts.biUnion f).card :=
          Finset.card_le_card (Finset.subset_biUnion_of_mem f hS₀)
    have hinv_card_le : 1 / ((P.parts.biUnion f).card : ℝ) ≤ 1 / (m : ℝ) := by
      exact div_le_div_of_nonneg_left one_pos.le (Nat.cast_pos.mpr hm_pos)
        (Nat.cast_le.mpr hcard_ge_m)
    have hinv_card_nonneg : 0 ≤ 1 / ((P.parts.biUnion f).card : ℝ) := by positivity
    rw [abs_le]
    constructor
    · linarith
    · linarith
  · calc (P.parts.biUnion f).card
        ≤ P.parts.sum (fun S => (f S).card) := Finset.card_biUnion_le
      _ ≤ P.parts.sum (fun _ => m) :=
          Finset.sum_le_sum (fun S hS => by rw [hf_eq S hS]; exact hg_card_le S hS)
      _ = P.parts.card * m := by simp [Finset.sum_const]
theorem exists_equitable_refinement [StandardBorelSpace α] [NullSingletonClass μ] (P : MeasurablePartition α μ) (ε : ℝ) (hε : ε > 0) :
    ∃ Q : MeasurablePartition α μ,
      Refines Q P ∧
      IsEquitable Q ε ∧
      Q.parts.card ≤ P.parts.card * ⌈1 / ε⌉₊ :=
  exists_equitable_refinement_construction P ε hε
end Equitable
end Graphon
end
-- Overlay
section
open MeasureTheory Set Filter Finset
open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
namespace Graphon
section Carving
variable [IsProbabilityMeasure μ]
theorem exists_disjoint_subsets_of_measures [StandardBorelSpace α] [NullSingletonClass μ] :
    ∀ {n : ℕ} {C : Set α}, MeasurableSet C → ∀ r : Fin n → ℝ≥0∞, ∑ i, r i ≤ μ C →
    ∃ A : Fin n → Set α, (∀ i, MeasurableSet (A i)) ∧ (∀ i, A i ⊆ C) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧ ∀ i, μ (A i) = r i := by
  intro n
  induction n with
  | zero =>
    intro C _ r _
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro C hC r hr
    have hr0 : r 0 ≤ μ C :=
      le_trans (Finset.single_le_sum (fun i _ => zero_le) (Finset.mem_univ 0)) hr
    obtain ⟨A₀, hA₀meas, hA₀sub, hA₀μ⟩ := exists_measurable_subset_of_measure hC hr0
    have hC' : MeasurableSet (C \ A₀) := hC.diff hA₀meas
    have hsum' : ∑ i : Fin n, r i.succ ≤ μ (C \ A₀) := by
      have hdiff : μ (C \ A₀) = μ C - r 0 := by
        rw [measure_sdiff hA₀sub hA₀meas.nullMeasurableSet (measure_ne_top μ A₀), hA₀μ]
      have h := hr
      rw [Fin.sum_univ_succ] at h
      rw [hdiff]
      exact ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top (measure_ne_top μ C) hr0) h
    obtain ⟨A', hA'meas, hA'sub, hA'disj, hA'μ⟩ := ih hC' (fun i => r i.succ) hsum'
    refine ⟨Fin.cons A₀ A', fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
    · obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ i
      · simpa using hA₀meas
      · simpa using hA'meas a
    · obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ i
      · simpa using hA₀sub
      · simpa using (hA'sub a).trans sdiff_subset
    · have hdisj₀ : ∀ a : Fin n, Disjoint A₀ (A' a) := fun a =>
        disjoint_sdiff_right.mono_right (hA'sub a)
      obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ i <;>
        obtain rfl | ⟨b, rfl⟩ := Fin.eq_zero_or_eq_succ j
      · exact absurd rfl hij
      · simpa using hdisj₀ b
      · simpa using (hdisj₀ a).symm
      · simpa using hA'disj (fun h => hij (congrArg Fin.succ h))
    · obtain rfl | ⟨a, rfl⟩ := Fin.eq_zero_or_eq_succ i
      · simpa using hA₀μ
      · simpa using hA'μ a
end Carving
end Graphon
noncomputable def MeasurablePartition.ofCells {n : ℕ} (A : Fin n → Set α)
    (hmeas : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j))) :
    MeasurablePartition α μ where
  parts := insert ((⋃ i, A i)ᶜ) (Finset.univ.image A)
  measurable_parts := by
    intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hS
    · exact (MeasurableSet.iUnion hmeas).compl
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS
      exact hmeas i
  pairwiseDisjoint := by
    intro S hS T hT hST
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.coe_image,
      Finset.coe_univ, Set.image_univ, Set.mem_range] at hS hT
    rcases hS with rfl | ⟨i, rfl⟩ <;> rcases hT with rfl | ⟨j, rfl⟩
    · exact absurd rfl hST
    · exact disjoint_compl_left.mono_right (Set.subset_iUnion A j)
    · exact disjoint_compl_right.mono_left (Set.subset_iUnion A i)
    · exact hdisj fun h => hST (congrArg A h)
  ae_covers := Eventually.of_forall fun x => by
    by_cases hx : x ∈ ⋃ i, A i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact ⟨A i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem A (Finset.mem_univ i)), hi⟩
    · exact ⟨_, Finset.mem_insert_self _ _, hx⟩
theorem MeasurablePartition.mem_ofCells_parts {n : ℕ} {A : Fin n → Set α}
    {hmeas : ∀ i, MeasurableSet (A i)}
    {hdisj : Pairwise (fun i j => Disjoint (A i) (A j))} (i : Fin n) :
    A i ∈ (MeasurablePartition.ofCells (μ := μ) A hmeas hdisj).parts :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem A (Finset.mem_univ i))
namespace Graphon
section StepOverlay
variable [IsProbabilityMeasure μ]
omit [IsProbabilityMeasure μ] in
theorem sum_measure_inter_preimage_parts (Q : MeasurablePartition α μ) {ψ : α → α}
    (hψ : MeasurePreserving ψ μ μ) {X : Set α} (hX : MeasurableSet X) :
    ∑ T ∈ Q.parts, μ (X ∩ ψ ⁻¹' T) = μ X := by
  have hdisj : (Q.parts : Set (Set α)).PairwiseDisjoint (fun T => X ∩ ψ ⁻¹' T) := by
    intro S hS T hT hST
    exact ((Q.pairwiseDisjoint hS hT hST).preimage ψ).mono
      Set.inter_subset_right Set.inter_subset_right
  have hmeas : ∀ T ∈ Q.parts, MeasurableSet (X ∩ ψ ⁻¹' T) := fun T hT =>
    hX.inter (hψ.measurable (Q.measurableSet_part hT))
  rw [← measure_biUnion_finset hdisj hmeas]
  have hUeq : (⋃ T ∈ Q.parts, X ∩ ψ ⁻¹' T) = X ∩ ⋃ T ∈ Q.parts, ψ ⁻¹' T := by
    simp [Set.inter_iUnion]
  rw [hUeq]
  have hU_meas : MeasurableSet (⋃ T ∈ Q.parts, ψ ⁻¹' T) :=
    Q.parts.measurableSet_biUnion fun T hT => hψ.measurable (Q.measurableSet_part hT)
  have hnull : μ ((⋃ T ∈ Q.parts, ψ ⁻¹' T)ᶜ) = 0 := by
    have hcov : ∀ᵐ x ∂μ, ∃ T ∈ Q.parts, ψ x ∈ T := hψ.quasiMeasurePreserving.ae Q.ae_covers
    have hsub : (⋃ T ∈ Q.parts, ψ ⁻¹' T)ᶜ ⊆ {x | ¬ ∃ T ∈ Q.parts, ψ x ∈ T} := by
      intro x hx ⟨T, hT, hxT⟩
      exact hx (Set.mem_biUnion hT hxT)
    apply measure_mono_null hsub
    rw [← ae_iff]
    exact hcov
  have hsplit := measure_inter_add_sdiff (μ := μ) X hU_meas
  have hdiff : μ (X \ ⋃ T ∈ Q.parts, ψ ⁻¹' T) = 0 :=
    measure_mono_null (Set.sdiff_subset_compl _ _) hnull
  rw [hdiff, add_zero] at hsplit
  exact hsplit
theorem pullback_stepify_congr (P : MeasurablePartition α μ) (U : Graphon α μ)
    {f g : α → α} (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ)
    (h : ∀ᵐ x ∂μ, ∃ S ∈ P.parts, f x ∈ S ∧ g x ∈ S) :
    pullback (stepify P U) f hf = pullback (stepify P U) g hg := by
  apply Graphon.ext
  apply SymmKernel.ext
  apply AEEqFun.ext
  have h_pf := pullback_ae (stepify P U) f hf
  have h_pg := pullback_ae (stepify P U) g hg
  have h_sf : ∀ᵐ p ∂(μ.prod μ),
      (stepify P U).toAEEqFun (f p.1, f p.2) = stepifyFun P U (f p.1, f p.2) :=
    (SymmKernel.measurePreserving_prodMap_self hf).quasiMeasurePreserving.ae (stepify_ae P U)
  have h_sg : ∀ᵐ p ∂(μ.prod μ),
      (stepify P U).toAEEqFun (g p.1, g p.2) = stepifyFun P U (g p.1, g p.2) :=
    (SymmKernel.measurePreserving_prodMap_self hg).quasiMeasurePreserving.ae (stepify_ae P U)
  have h_fst : ∀ᵐ p ∂(μ.prod μ), ∃ S ∈ P.parts, f p.1 ∈ S ∧ g p.1 ∈ S :=
    Measure.quasiMeasurePreserving_fst.ae h
  have h_snd : ∀ᵐ p ∂(μ.prod μ), ∃ S ∈ P.parts, f p.2 ∈ S ∧ g p.2 ∈ S :=
    Measure.quasiMeasurePreserving_snd.ae h
  filter_upwards [h_pf, h_pg, h_sf, h_sg, h_fst, h_snd] with p hpf hpg hsf hsg h1 h2
  obtain ⟨S₁, hS₁, hf1, hg1⟩ := h1
  obtain ⟨S₂, hS₂, hf2, hg2⟩ := h2
  rw [hpf, hsf, hpg, hsg,
    stepifyFun_eq_rectAverage P U hS₁ hS₂ (Set.mem_prod.mpr ⟨hf1, hf2⟩),
    stepifyFun_eq_rectAverage P U hS₁ hS₂ (Set.mem_prod.mpr ⟨hg1, hg2⟩)]
theorem exists_mpEquiv_pullback_stepify_eq [StandardBorelSpace α] [NullSingletonClass μ]
    (P Q : MeasurablePartition α μ) (U W : Graphon α μ)
    {φ ψ : α → α} (hφ : MeasurePreserving φ μ μ) (hψ : MeasurePreserving ψ μ μ) :
    ∃ (σ : α ≃ᵐ α) (hσ : MeasurePreserving σ μ μ),
      cutNormDiff (pullback (stepify P U) σ hσ) (stepify Q W) =
        cutNormDiff (pullback (stepify P U) φ hφ) (pullback (stepify Q W) ψ hψ) := by
  classical
  let Sc : Fin P.parts.card → Set α := fun i => (P.parts.equivFin.symm i : Set α)
  let Tc : Fin Q.parts.card → Set α := fun k => (Q.parts.equivFin.symm k : Set α)
  have hSc_mem : ∀ i, Sc i ∈ P.parts := fun i => (P.parts.equivFin.symm i).2
  have hTc_mem : ∀ k, Tc k ∈ Q.parts := fun k => (Q.parts.equivFin.symm k).2
  have hSc_meas : ∀ i, MeasurableSet (Sc i) := fun i => P.measurableSet_part (hSc_mem i)
  have hTc_meas : ∀ k, MeasurableSet (Tc k) := fun k => Q.measurableSet_part (hTc_mem k)
  have hSc_inj : Function.Injective Sc := fun i j h =>
    P.parts.equivFin.symm.injective (Subtype.ext h)
  have hTc_inj : Function.Injective Tc := fun i j h =>
    Q.parts.equivFin.symm.injective (Subtype.ext h)
  have hSc_sum : ∀ F : Set α → ℝ≥0∞, ∑ i, F (Sc i) = ∑ S ∈ P.parts, F S := fun F => by
    rw [← Finset.sum_coe_sort P.parts F]
    exact Equiv.sum_comp P.parts.equivFin.symm fun s => F s
  have hTc_sum : ∀ F : Set α → ℝ≥0∞, ∑ k, F (Tc k) = ∑ T ∈ Q.parts, F T := fun F => by
    rw [← Finset.sum_coe_sort Q.parts F]
    exact Equiv.sum_comp Q.parts.equivFin.symm fun t => F t
  set ℓ : Fin P.parts.card × Fin Q.parts.card → ℝ≥0∞ :=
    fun ik => μ (φ ⁻¹' Sc ik.1 ∩ ψ ⁻¹' Tc ik.2) with hℓ
  have hrow : ∀ i, ∑ k, ℓ (i, k) = μ (Sc i) := fun i =>
    calc ∑ k, ℓ (i, k) = ∑ T ∈ Q.parts, μ (φ ⁻¹' Sc i ∩ ψ ⁻¹' T) :=
          hTc_sum fun T => μ (φ ⁻¹' Sc i ∩ ψ ⁻¹' T)
      _ = μ (φ ⁻¹' Sc i) :=
          sum_measure_inter_preimage_parts Q hψ (hφ.measurable (hSc_meas i))
      _ = μ (Sc i) := hφ.measure_preimage (hSc_meas i).nullMeasurableSet
  have hcol : ∀ k, ∑ i, ℓ (i, k) = μ (Tc k) := fun k =>
    calc ∑ i, ℓ (i, k) = ∑ i, μ (ψ ⁻¹' Tc k ∩ φ ⁻¹' Sc i) := by
          simp only [hℓ, Set.inter_comm]
      _ = ∑ S ∈ P.parts, μ (ψ ⁻¹' Tc k ∩ φ ⁻¹' S) :=
          hSc_sum fun S => μ (ψ ⁻¹' Tc k ∩ φ ⁻¹' S)
      _ = μ (ψ ⁻¹' Tc k) :=
          sum_measure_inter_preimage_parts P hφ (hψ.measurable (hTc_meas k))
      _ = μ (Tc k) := hψ.measure_preimage (hTc_meas k).nullMeasurableSet
  choose TT hTT_meas hTT_sub hTT_disj hTT_μ using fun k =>
    exists_disjoint_subsets_of_measures (hTc_meas k) (fun i => ℓ (i, k)) (hcol k).le
  choose SS hSS_meas hSS_sub hSS_disj hSS_μ using fun i =>
    exists_disjoint_subsets_of_measures (hSc_meas i) (fun k => ℓ (i, k)) (hrow i).le
  set R : Fin P.parts.card × Fin Q.parts.card → Set α :=
    fun ik => φ ⁻¹' Sc ik.1 ∩ ψ ⁻¹' Tc ik.2 with hR
  have hR_meas : ∀ ik, MeasurableSet (R ik) := fun ik =>
    (hφ.measurable (hSc_meas ik.1)).inter (hψ.measurable (hTc_meas ik.2))
  have hTT_gdisj : Pairwise fun ik ik' : Fin P.parts.card × Fin Q.parts.card =>
      Disjoint (TT ik.2 ik.1) (TT ik'.2 ik'.1) := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ hne
    by_cases hk : k = k'
    · subst hk
      exact hTT_disj k fun h => hne (congrArg (fun z => (z, k)) h)
    · exact (Q.pairwiseDisjoint (hTc_mem k) (hTc_mem k') fun h => hk (hTc_inj h)).mono
        (hTT_sub k i) (hTT_sub k' i')
  have hSS_gdisj : Pairwise fun ik ik' : Fin P.parts.card × Fin Q.parts.card =>
      Disjoint (SS ik.1 ik.2) (SS ik'.1 ik'.2) := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ hne
    by_cases hi : i = i'
    · subst hi
      exact hSS_disj i fun h => hne (congrArg (fun z => (i, z)) h)
    · exact (P.pairwiseDisjoint (hSc_mem i) (hSc_mem i') fun h => hi (hSc_inj h)).mono
        (hSS_sub i k) (hSS_sub i' k')
  have hR_gdisj : Pairwise fun ik ik' : Fin P.parts.card × Fin Q.parts.card =>
      Disjoint (R ik) (R ik') := by
    rintro ⟨i, k⟩ ⟨i', k'⟩ hne
    by_cases hi : i = i'
    · subst hi
      have hk : k ≠ k' := fun h => hne (congrArg (fun z => (i, z)) h)
      exact ((Q.pairwiseDisjoint (hTc_mem k) (hTc_mem k') fun h => hk (hTc_inj h)).preimage
        ψ).mono Set.inter_subset_right Set.inter_subset_right
    · exact ((P.pairwiseDisjoint (hSc_mem i) (hSc_mem i') fun h => hi (hSc_inj h)).preimage
        φ).mono Set.inter_subset_left Set.inter_subset_left
  set good : Finset (Fin P.parts.card × Fin Q.parts.card) :=
    Finset.univ.filter fun ik => ℓ ik ≠ 0 with hgood
  obtain ⟨eG⟩ : Nonempty (Fin good.card ≃ {ik // ik ∈ good}) := ⟨good.equivFin.symm⟩
  set ιT : Fin good.card → Set α := fun j => TT (eG j).1.2 (eG j).1.1 with hιT
  set ιS : Fin good.card → Set α := fun j => SS (eG j).1.1 (eG j).1.2 with hιS
  set ιR : Fin good.card → Set α := fun j => R (eG j).1 with hιR
  have hgood_ne : ∀ j, ℓ (eG j).1 ≠ 0 := fun j => (Finset.mem_filter.mp (eG j).2).2
  have heG_inj : Function.Injective fun j => (eG j).1 := fun a b h =>
    eG.injective (Subtype.ext h)
  have hιT_μ : ∀ j, μ (ιT j) = ℓ (eG j).1 := fun j => hTT_μ (eG j).1.2 (eG j).1.1
  have hιS_μ : ∀ j, μ (ιS j) = ℓ (eG j).1 := fun j => hSS_μ (eG j).1.1 (eG j).1.2
  have hιR_μ : ∀ j, μ (ιR j) = ℓ (eG j).1 := fun j => rfl
  have hιT_disj : Pairwise fun a b => Disjoint (ιT a) (ιT b) := fun a b hab =>
    hTT_gdisj (heG_inj.ne hab)
  have hιS_disj : Pairwise fun a b => Disjoint (ιS a) (ιS b) := fun a b hab =>
    hSS_gdisj (heG_inj.ne hab)
  have hιR_disj : Pairwise fun a b => Disjoint (ιR a) (ιR b) := fun a b hab =>
    hR_gdisj (heG_inj.ne hab)
  have hinj_of : ∀ (ι : Fin good.card → Set α), (∀ j, μ (ι j) = ℓ (eG j).1) →
      Pairwise (fun a b => Disjoint (ι a) (ι b)) → Function.Injective ι := by
    intro ι hμι hdisj a b hab
    by_contra hne
    have hd : Disjoint (ι a) (ι b) := hdisj hne
    rw [hab, disjoint_self] at hd
    exact (nonempty_of_measure_ne_zero
      (show μ (ι b) ≠ 0 by rw [hμι]; exact hgood_ne b)).ne_empty hd
  have hιT_inj : Function.Injective ιT := hinj_of ιT hιT_μ hιT_disj
  have hιS_inj : Function.Injective ιS := hinj_of ιS hιS_μ hιS_disj
  have hιR_inj : Function.Injective ιR := hinj_of ιR hιR_μ hιR_disj
  obtain ⟨σ, hσ, hσ_cell⟩ := MeasurePreserving.exists_controlled_cell_alignment
    (MeasurablePartition.ofCells (μ := μ) ιT (fun j => hTT_meas _ _) hιT_disj)
    (MeasurablePartition.ofCells (μ := μ) ιS (fun j => hSS_meas _ _) hιS_disj)
    ιT ιS (fun j => MeasurablePartition.mem_ofCells_parts j)
    (fun j => MeasurablePartition.mem_ofCells_parts j) hιT_inj hιS_inj
    (fun j => by rw [hιT_μ, hιS_μ])
  obtain ⟨τ, hτ, hτ_cell⟩ := MeasurePreserving.exists_controlled_cell_alignment
    (MeasurablePartition.ofCells (μ := μ) ιT (fun j => hTT_meas _ _) hιT_disj)
    (MeasurablePartition.ofCells (μ := μ) ιR (fun j => hR_meas _) hιR_disj)
    ιT ιR (fun j => MeasurablePartition.mem_ofCells_parts j)
    (fun j => MeasurablePartition.mem_ofCells_parts j) hιT_inj hιR_inj
    (fun j => by rw [hιT_μ, hιR_μ])
  have hae_good : ∀ᵐ x ∂μ, ∃ j, x ∈ ιT j := by
    have hμU : μ (⋃ j, ιT j) = 1 := by
      rw [measure_iUnion hιT_disj fun j => hTT_meas _ _, tsum_fintype]
      calc ∑ j, μ (ιT j) = ∑ j, ℓ (eG j).1 := by simp_rw [hιT_μ]
        _ = ∑ ik ∈ good, ℓ ik := by
            rw [← Finset.sum_coe_sort good ℓ]
            exact Fintype.sum_equiv eG (fun j => ℓ (eG j).1) (fun x => ℓ x.1) fun j => rfl
        _ = ∑ ik, ℓ ik := Finset.sum_subset (Finset.subset_univ good) fun ik _ hik => by
            simp only [hgood, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hik
            exact hik
        _ = ∑ i, ∑ k, ℓ (i, k) := by rw [Fintype.sum_prod_type]
        _ = ∑ i, μ (Sc i) := by simp_rw [hrow]
        _ = ∑ S ∈ P.parts, μ S := hSc_sum μ
        _ = 1 := by
            have h1 := sum_measure_inter_preimage_parts P (MeasurePreserving.id μ)
              MeasurableSet.univ
            simpa using h1
    have hU_ae : (⋃ j, ιT j) ∈ ae μ := by
      rw [mem_ae_iff]
      exact (prob_compl_eq_zero_iff (MeasurableSet.iUnion fun j => hTT_meas _ _)).mpr hμU
    filter_upwards [hU_ae] with x hx
    exact Set.mem_iUnion.mp hx
  have hσ_all : ∀ᵐ x ∂μ, ∀ j, x ∈ ιT j → σ x ∈ ιS j := by
    rw [Filter.eventually_all]; exact hσ_cell
  have hτ_all : ∀ᵐ x ∂μ, ∀ j, x ∈ ιT j → τ x ∈ ιR j := by
    rw [Filter.eventually_all]; exact hτ_cell
  have h1 : ∀ᵐ x ∂μ, ∃ S ∈ P.parts, (φ ∘ ⇑τ) x ∈ S ∧ σ x ∈ S := by
    filter_upwards [hae_good, hσ_all, hτ_all] with x hx hσx hτx
    obtain ⟨j, hxj⟩ := hx
    refine ⟨Sc (eG j).1.1, hSc_mem _, ?_, ?_⟩
    · exact (hτx j hxj).1
    · exact hSS_sub _ _ (hσx j hxj)
  have h2 : ∀ᵐ x ∂μ, ∃ T ∈ Q.parts, (ψ ∘ ⇑τ) x ∈ T ∧ id x ∈ T := by
    filter_upwards [hae_good, hτ_all] with x hx hτx
    obtain ⟨j, hxj⟩ := hx
    exact ⟨Tc (eG j).1.2, hTc_mem _, (hτx j hxj).2, hTT_sub _ _ hxj⟩
  refine ⟨σ, hσ, ?_⟩
  have e1 : pullback (pullback (stepify P U) φ hφ) (⇑τ) hτ
      = pullback (stepify P U) (⇑σ) hσ := by
    rw [pullback_pullback]
    exact pullback_stepify_congr P U (hφ.comp hτ) hσ h1
  have e2 : pullback (pullback (stepify Q W) ψ hψ) (⇑τ) hτ = stepify Q W := by
    rw [pullback_pullback]
    have h := pullback_stepify_congr Q W (hψ.comp hτ) (MeasurePreserving.id μ) h2
    rw [h, pullback_id]
  calc cutNormDiff (pullback (stepify P U) σ hσ) (stepify Q W)
      = cutNormDiff (pullback (pullback (stepify P U) φ hφ) (⇑τ) hτ)
          (pullback (pullback (stepify Q W) ψ hψ) (⇑τ) hτ) := by rw [e1, e2]
    _ = cutNormDiff (pullback (stepify P U) φ hφ) (pullback (stepify Q W) ψ hψ) :=
        cutNormDiff_pullback_measurableEquiv _ _ τ hτ
end StepOverlay
section OverlayTheorem
variable [IsProbabilityMeasure μ]
theorem exists_mpEquiv_cutNormDiff_lt_add [StandardBorelSpace α] [NullSingletonClass μ]
    (U W : Graphon α μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (σ : α ≃ᵐ α) (hσ : MeasurePreserving σ μ μ),
      cutNormDiff (pullback U σ hσ) W < cutDistance U W + ε := by
  have hε8 : 0 < ε / 8 := by linarith
  obtain ⟨P, -, hP⟩ := regularity U (ε / 8) hε8
  obtain ⟨Q, -, hQ⟩ := regularity W (ε / 8) hε8
  obtain ⟨φ, ψ, hφ, hψ, hopt⟩ := cutDistance_lt_add_of_pos U W hε8
  obtain ⟨σ, hσ, heq⟩ := exists_mpEquiv_pullback_stepify_eq P Q U W hφ hψ
  refine ⟨σ, hσ, ?_⟩
  have c1 : cutNormDiff (pullback (stepify P U) φ hφ) (pullback U φ hφ) ≤ ε / 8 :=
    (cutNormDiff_pullback_le (stepify P U) U φ hφ).trans
      ((cutNormDiff_symm (stepify P U) U).trans_le hP)
  have c2 : cutNormDiff (pullback W ψ hψ) (pullback (stepify Q W) ψ hψ) ≤ ε / 8 :=
    (cutNormDiff_pullback_le W (stepify Q W) ψ hψ).trans hQ
  have E1 : cutNormDiff (pullback U σ hσ) (pullback (stepify P U) σ hσ) ≤ ε / 8 :=
    (cutNormDiff_pullback_measurableEquiv U (stepify P U) σ hσ).trans_le hP
  have E2 : cutNormDiff (stepify Q W) W ≤ ε / 8 :=
    (cutNormDiff_symm (stepify Q W) W).trans_le hQ
  have t1 := cutNormDiff_triangle (pullback (stepify P U) φ hφ) (pullback U φ hφ)
    (pullback (stepify Q W) ψ hψ)
  have t2 := cutNormDiff_triangle (pullback U φ hφ) (pullback W ψ hψ)
    (pullback (stepify Q W) ψ hψ)
  have T1 := cutNormDiff_triangle (pullback U σ hσ) (pullback (stepify P U) σ hσ) W
  have T2 := cutNormDiff_triangle (pullback (stepify P U) σ hσ) (stepify Q W) W
  linarith [heq, hopt, t1, t2, c1, c2, T1, T2, E1, E2]
end OverlayTheorem
end Graphon
end
