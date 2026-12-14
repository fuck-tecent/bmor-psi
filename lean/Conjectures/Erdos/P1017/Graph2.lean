import Conjectures.Erdos.P1017.Graph1
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.
-- Graphon portions copyright (c) 2026 Cameron Freer. Apache-2.0. Adapted.

-- CutDistance
section
open MeasureTheory Set Filter
open scoped ENNReal
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β}
namespace Graphon
section RectIntegralDiff
variable [IsProbabilityMeasure μ]
noncomputable def rectIntegralDiff (U W : Graphon α μ) (S T : Set α) : ℝ :=
  ∫ p in S ×ˢ T, (U.toAEEqFun p - W.toAEEqFun p) ∂(μ.prod μ)
theorem rectIntegralDiff_eq (U W : Graphon α μ) (S T : Set α) :
    rectIntegralDiff U W S T =
      SymmKernel.rectIntegral U.toSymmKernel S T - SymmKernel.rectIntegral W.toSymmKernel S T := by
  unfold rectIntegralDiff SymmKernel.rectIntegral
  rw [← integral_sub]
  ·
    exact (SymmKernel.graphon_integrable U).integrableOn
  ·
    exact (SymmKernel.graphon_integrable W).integrableOn
end RectIntegralDiff
section CutNormDiff
variable [IsProbabilityMeasure μ]
noncomputable def cutNormDiff (U W : Graphon α μ) : ℝ :=
  ⨆ (S : Set α) (hS : MeasurableSet S) (T : Set α) (hT : MeasurableSet T),
    |rectIntegralDiff U W S T|
theorem cutNormDiff_nonneg (U W : Graphon α μ) : 0 ≤ cutNormDiff U W := by
  unfold cutNormDiff
  apply Real.iSup_nonneg
  intro S
  apply Real.iSup_nonneg
  intro _
  apply Real.iSup_nonneg
  intro T
  apply Real.iSup_nonneg
  intro _
  exact abs_nonneg _
theorem abs_rectIntegralDiff_le_one (U W : Graphon α μ) (S T : Set α) :
    |rectIntegralDiff U W S T| ≤ 1 := by
  unfold rectIntegralDiff
  calc |∫ p in S ×ˢ T, (U.toAEEqFun p - W.toAEEqFun p) ∂(μ.prod μ)|
      ≤ ∫ p in S ×ˢ T, |U.toAEEqFun p - W.toAEEqFun p| ∂(μ.prod μ) := abs_integral_le_integral_abs
    _ ≤ ∫ _ in S ×ˢ T, (1 : ℝ) ∂(μ.prod μ) := by
        apply setIntegral_mono_ae_restrict
        · exact (SymmKernel.graphon_integrable U).sub (SymmKernel.graphon_integrable W) |>.abs.integrableOn
        · exact integrable_const 1
        · have hU_bound := U.ae_mem_Icc
          have hW_bound := W.ae_mem_Icc
          have h_diff_bound : ∀ᵐ p ∂(μ.prod μ), |U.toAEEqFun p - W.toAEEqFun p| ≤ 1 := by
            filter_upwards [hU_bound, hW_bound] with p hU_p hW_p
            rw [abs_le]
            constructor
            · linarith [hU_p.1, hW_p.2]
            · linarith [hU_p.2, hW_p.1]
          exact ae_restrict_of_ae h_diff_bound
    _ ≤ 1 := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
        have h_prob : IsProbabilityMeasure (μ.prod μ) := inferInstance
        have h_le : (μ.prod μ) (S ×ˢ T) ≤ 1 := by
          calc (μ.prod μ) (S ×ˢ T) ≤ (μ.prod μ) univ := measure_mono (subset_univ _)
            _ = 1 := h_prob.measure_univ
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simp only [ENNReal.ofReal_one]; exact h_le)
theorem abs_rectIntegralDiff_le (U W : Graphon α μ) {S T : Set α}
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    |rectIntegralDiff U W S T| ≤ cutNormDiff U W := by
  unfold cutNormDiff
  have h_bddS : BddAbove (Set.range fun S' =>
      ⨆ (_ : MeasurableSet S'), ⨆ T', ⨆ (_ : MeasurableSet T'), |rectIntegralDiff U W S' T'|) := by
    use 1
    rintro _ ⟨S', rfl⟩
    apply Real.iSup_le _ (by norm_num : (0:ℝ) ≤ 1)
    intro _
    apply Real.iSup_le _ (by norm_num : (0:ℝ) ≤ 1)
    intro T'
    apply Real.iSup_le _ (by norm_num : (0:ℝ) ≤ 1)
    intro _
    exact abs_rectIntegralDiff_le_one U W S' T'
  apply le_ciSup_of_le h_bddS S
  have h_bdd_hS : BddAbove (Set.range fun _ : MeasurableSet S =>
      ⨆ T', ⨆ (_ : MeasurableSet T'), |rectIntegralDiff U W S T'|) := by
    use 1
    rintro _ ⟨_, rfl⟩
    apply Real.iSup_le _ (by norm_num : (0:ℝ) ≤ 1)
    intro T'
    apply Real.iSup_le _ (by norm_num : (0:ℝ) ≤ 1)
    intro _
    exact abs_rectIntegralDiff_le_one U W S T'
  apply le_ciSup_of_le h_bdd_hS hS
  have h_bddT : BddAbove (Set.range fun T' =>
      ⨆ (_ : MeasurableSet T'), |rectIntegralDiff U W S T'|) := by
    use 1
    rintro _ ⟨T', rfl⟩
    apply Real.iSup_le _ (by norm_num : (0:ℝ) ≤ 1)
    intro _
    exact abs_rectIntegralDiff_le_one U W S T'
  apply le_ciSup_of_le h_bddT T
  have h_bddT' : BddAbove (Set.range fun _ : MeasurableSet T => |rectIntegralDiff U W S T|) := by
    use 1
    rintro x ⟨_, rfl⟩
    exact abs_rectIntegralDiff_le_one U W S T
  exact le_ciSup h_bddT' hT
theorem cutNormDiff_self (W : Graphon α μ) : cutNormDiff W W = 0 := by
  unfold cutNormDiff rectIntegralDiff
  simp only [sub_self, integral_zero, abs_zero]
  apply le_antisymm
  · apply Real.iSup_le _ (le_refl 0)
    intro S
    apply Real.iSup_le _ (le_refl 0)
    intro _
    apply Real.iSup_le _ (le_refl 0)
    intro T
    apply Real.iSup_le _ (le_refl 0)
    intro _
    exact le_refl 0
  · apply Real.iSup_nonneg
    intro S
    apply Real.iSup_nonneg
    intro _
    apply Real.iSup_nonneg
    intro T
    apply Real.iSup_nonneg
    intro _
    exact le_refl 0
theorem cutNormDiff_symm (U W : Graphon α μ) : cutNormDiff U W = cutNormDiff W U := by
  unfold cutNormDiff rectIntegralDiff
  congr 1
  ext S
  congr 1
  ext hS
  congr 1
  ext T
  congr 1
  ext hT
  rw [show (∫ p in S ×ˢ T, (U.toAEEqFun p - W.toAEEqFun p) ∂(μ.prod μ)) =
          -(∫ p in S ×ˢ T, (W.toAEEqFun p - U.toAEEqFun p) ∂(μ.prod μ)) by
    rw [← integral_neg]
    congr 1
    ext p
    ring]
  rw [abs_neg]
theorem cutNormDiff_le_one (U W : Graphon α μ) : cutNormDiff U W ≤ 1 := by
  unfold cutNormDiff
  apply Real.iSup_le _ (by norm_num : (0:ℝ) ≤ 1)
  intro S
  apply Real.iSup_le _ (by norm_num : (0:ℝ) ≤ 1)
  intro _
  apply Real.iSup_le _ (by norm_num : (0:ℝ) ≤ 1)
  intro T
  apply Real.iSup_le _ (by norm_num : (0:ℝ) ≤ 1)
  intro _
  simp only [rectIntegralDiff]
  calc |∫ p in S ×ˢ T, (U.toAEEqFun p - W.toAEEqFun p) ∂(μ.prod μ)|
      ≤ ∫ p in S ×ˢ T, |U.toAEEqFun p - W.toAEEqFun p| ∂(μ.prod μ) := abs_integral_le_integral_abs
    _ ≤ ∫ _ in S ×ˢ T, (1 : ℝ) ∂(μ.prod μ) := by
        apply setIntegral_mono_ae_restrict
        ·
          have hU := SymmKernel.graphon_integrable U
          have hW := SymmKernel.graphon_integrable W
          exact (hU.sub hW).abs.integrableOn
        · exact integrable_const 1
        ·
          have hU_bound := U.ae_mem_Icc
          have hW_bound := W.ae_mem_Icc
          have h_diff_bound : ∀ᵐ p ∂(μ.prod μ), |U.toAEEqFun p - W.toAEEqFun p| ≤ 1 := by
            filter_upwards [hU_bound, hW_bound] with p hU_p hW_p
            rw [abs_le]
            constructor
            · linarith [hU_p.1, hW_p.2]
            · linarith [hU_p.2, hW_p.1]
          exact ae_restrict_of_ae h_diff_bound
    _ = ((μ.prod μ) (S ×ˢ T)).toReal := by
        rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
    _ ≤ 1 := by
        have h_prob : IsProbabilityMeasure (μ.prod μ) := inferInstance
        have h_le : (μ.prod μ) (S ×ˢ T) ≤ 1 := by
          calc (μ.prod μ) (S ×ˢ T) ≤ (μ.prod μ) univ := measure_mono (subset_univ _)
            _ = 1 := h_prob.measure_univ
        exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simp only [ENNReal.ofReal_one]; exact h_le)
theorem rectIntegralDiff_triangle (U V W : Graphon α μ) (S T : Set α) :
    |rectIntegralDiff U W S T| ≤ |rectIntegralDiff U V S T| + |rectIntegralDiff V W S T| := by
  unfold rectIntegralDiff
  have h_decomp : ∀ p, U.toAEEqFun p - W.toAEEqFun p =
      (U.toAEEqFun p - V.toAEEqFun p) + (V.toAEEqFun p - W.toAEEqFun p) := by
    intro p; ring
  have h_eq : ∫ p in S ×ˢ T, (U.toAEEqFun p - W.toAEEqFun p) ∂(μ.prod μ) =
      ∫ p in S ×ˢ T, ((U.toAEEqFun p - V.toAEEqFun p) + (V.toAEEqFun p - W.toAEEqFun p)) ∂(μ.prod μ) := by
    congr 1
    ext p
    exact h_decomp p
  rw [h_eq, integral_add]
  · exact abs_add_le _ _
  · exact (SymmKernel.graphon_integrable U).sub (SymmKernel.graphon_integrable V) |>.integrableOn
  · exact (SymmKernel.graphon_integrable V).sub (SymmKernel.graphon_integrable W) |>.integrableOn
theorem cutNormDiff_triangle (U V W : Graphon α μ) :
    cutNormDiff U W ≤ cutNormDiff U V + cutNormDiff V W := by
  have hUV := cutNormDiff_nonneg U V
  have hVW := cutNormDiff_nonneg V W
  have hsum : 0 ≤ cutNormDiff U V + cutNormDiff V W := by linarith
  unfold cutNormDiff
  apply Real.iSup_le _ hsum
  intro S
  apply Real.iSup_le _ hsum
  intro hS
  apply Real.iSup_le _ hsum
  intro T
  apply Real.iSup_le _ hsum
  intro hT
  calc |rectIntegralDiff U W S T|
      ≤ |rectIntegralDiff U V S T| + |rectIntegralDiff V W S T| := rectIntegralDiff_triangle U V W S T
    _ ≤ cutNormDiff U V + cutNormDiff V W := by
        apply add_le_add
        · exact abs_rectIntegralDiff_le U V hS hT
        · exact abs_rectIntegralDiff_le V W hS hT
private lemma layer_cake_Icc (a : ℝ) (ha : a ∈ Set.Icc 0 1) :
    a = ∫ s in Set.Ioc 0 1, Set.indicator (Set.Iic a) (fun _ => (1:ℝ)) s := by
  rw [setIntegral_indicator measurableSet_Iic]
  have h_inter : Set.Ioc (0:ℝ) 1 ∩ Set.Iic a = Set.Ioc 0 (min a 1) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
    constructor
    · intro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, le_min h3 h2⟩
    · intro ⟨h1, h2⟩
      have ht_le_1 : t ≤ 1 := h2.trans (min_le_right a 1)
      exact ⟨⟨h1, ht_le_1⟩, (min_le_left a 1).trans' h2⟩
  rw [h_inter, min_eq_left ha.2]
  by_cases ha0 : a ≤ 0
  · rw [le_antisymm ha0 ha.1, Set.Ioc_self]; simp
  · push Not at ha0
    rw [setIntegral_const, smul_eq_mul, mul_one]
    unfold Measure.real
    rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ha0.le]
theorem abs_weighted_integral_diff_indicator_le (U W : Graphon α μ) (S T : Set α)
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    |∫ x, ∫ y, S.indicator (fun _ => (1:ℝ)) x * T.indicator (fun _ => (1:ℝ)) y *
      (U.toAEEqFun (x, y) - W.toAEEqFun (x, y)) ∂μ ∂μ| ≤ cutNormDiff U W := by
  have h1 : ∀ x, ∫ y, S.indicator (fun _ => (1:ℝ)) x * T.indicator (fun _ => (1:ℝ)) y *
      (U.toAEEqFun (x, y) - W.toAEEqFun (x, y)) ∂μ =
      S.indicator (fun x => ∫ y, T.indicator (fun _ => (1:ℝ)) y *
        (U.toAEEqFun (x, y) - W.toAEEqFun (x, y)) ∂μ) x := by
    intro x
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx, one_mul]
    · simp only [Set.indicator_of_notMem hx, zero_mul, integral_zero]
  simp_rw [h1]
  rw [MeasureTheory.integral_indicator hS]
  have h2 : ∀ x, ∫ y, T.indicator (fun _ => (1:ℝ)) y *
      (U.toAEEqFun (x, y) - W.toAEEqFun (x, y)) ∂μ =
      ∫ y in T, (U.toAEEqFun (x, y) - W.toAEEqFun (x, y)) ∂μ := by
    intro x
    rw [← MeasureTheory.integral_indicator hT]
    congr 1
    ext y
    by_cases hy : y ∈ T
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy]
  simp_rw [h2]
  have h_int : IntegrableOn (fun p => U.toAEEqFun p - W.toAEEqFun p) (S ×ˢ T) (μ.prod μ) :=
    ((SymmKernel.graphon_integrable U).sub (SymmKernel.graphon_integrable W)).integrableOn
  rw [← MeasureTheory.setIntegral_prod _ h_int]
  have h_eq : ∫ p in S ×ˢ T, (U.toAEEqFun p - W.toAEEqFun p) ∂(μ.prod μ) = rectIntegralDiff U W S T := rfl
  rw [h_eq]
  exact abs_rectIntegralDiff_le U W hS hT
private lemma layer_cake_simple_eq (U W : Graphon α μ) (S : Set α) (hS : MeasurableSet S)
    (g : α → ℝ) (hg_meas : Measurable g) (hg_bound : ∀ y, g y ∈ Set.Icc 0 1)
    (hg_simple : ∃ (n : ℕ) (c : Fin n → ℝ) (T : Fin n → Set α),
      (∀ i, MeasurableSet (T i)) ∧ (∀ i, c i ∈ Set.Icc 0 1) ∧
      (∀ y, g y = ∑ i, c i * (T i).indicator (fun _ => (1:ℝ)) y) ∧
      (∀ i j, i ≠ j → Disjoint (T i) (T j))) :
    ∫ p, S.indicator (fun _ => (1:ℝ)) p.1 * g p.2 *
      (U.toAEEqFun p - W.toAEEqFun p) ∂(μ.prod μ) =
    ∫ t in Set.Ioc 0 1, rectIntegralDiff U W S {y | t ≤ g y} := by
  obtain ⟨n, c, T, hT_meas, hc_bound, hg_eq, hT_disj⟩ := hg_simple
  set K : α × α → ℝ := fun p => U.toAEEqFun p - W.toAEEqFun p with hK_def
  have hK_int : Integrable K (μ.prod μ) :=
    (SymmKernel.graphon_integrable U).sub (SymmKernel.graphon_integrable W)
  have hg_val : ∀ j, ∀ y ∈ T j, g y = c j := by
    intro j y hy
    rw [hg_eq y, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp [Set.indicator_of_mem hy]
    · intro i _ hi
      have : y ∉ T i := Set.disjoint_right.mp (hT_disj i j hi) hy
      simp [Set.indicator_of_notMem this]
  have h_term : ∀ p : α × α, S.indicator (fun _ => (1:ℝ)) p.1 * g p.2 * K p =
      ∑ i : Fin n, c i * (S ×ˢ T i).indicator K p := by
    intro p
    rw [hg_eq p.2]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    congr 1; ext i
    have h1 : S.indicator (fun _ => (1:ℝ)) p.1 *
        (c i * (T i).indicator (fun _ => (1:ℝ)) p.2) * K p =
        c i * (S.indicator (fun _ => (1:ℝ)) p.1 *
        (T i).indicator (fun _ => (1:ℝ)) p.2 * K p) := by ring
    rw [h1]; congr 1
    by_cases hp : p ∈ S ×ˢ T i
    · rw [Set.indicator_of_mem hp]
      obtain ⟨hp1, hp2⟩ := Set.mem_prod.mp hp
      simp [Set.indicator_of_mem hp1, Set.indicator_of_mem hp2]
    · rw [Set.indicator_of_notMem hp]
      rw [Set.mem_prod, not_and_or] at hp
      rcases hp with hp1 | hp2
      · simp [Set.indicator_of_notMem hp1]
      · simp [Set.indicator_of_notMem hp2]
  have h_lhs_eq : ∫ p, S.indicator (fun _ => (1:ℝ)) p.1 * g p.2 * K p ∂(μ.prod μ) =
      ∫ p, ∑ i : Fin n, c i * (S ×ˢ T i).indicator K p ∂(μ.prod μ) :=
    integral_congr_ae (Filter.Eventually.of_forall (fun p => h_term p))
  rw [h_lhs_eq]
  have h_lhs : ∫ p, ∑ i : Fin n, c i * (S ×ˢ T i).indicator K p ∂(μ.prod μ) =
      ∑ i : Fin n, c i * rectIntegralDiff U W S (T i) := by
    rw [integral_finsetSum]
    · congr 1; ext i
      rw [integral_const_mul, integral_indicator (hS.prod (hT_meas i))]
      rfl
    · intro i _
      exact (hK_int.indicator (hS.prod (hT_meas i))).const_mul _
  rw [h_lhs]
  have h_level : ∀ t : ℝ, 0 < t →
      {y | t ≤ g y} = ⋃ (i : Fin n) (_ : t ≤ c i), T i := by
    intro t ht
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro hty
      by_contra h_none
      push Not at h_none
      have hgy0 : g y = 0 := by
        rw [hg_eq]
        apply Finset.sum_eq_zero
        intro i _
        by_cases hy : y ∈ T i
        ·
          exfalso
          exact h_none i (hty.trans (le_of_eq (hg_val i y hy))) hy
        · simp [Set.indicator_of_notMem hy]
      linarith
    · intro ⟨i, hci, hyi⟩
      rw [hg_val i y hyi]
      exact hci
  have h_rect_union : ∀ t : ℝ, 0 < t →
      rectIntegralDiff U W S (⋃ (i : Fin n) (_ : t ≤ c i), T i) =
      ∑ i : Fin n, if t ≤ c i then rectIntegralDiff U W S (T i) else 0 := by
    intro t ht
    have h_eq_union : (⋃ (i : Fin n) (_ : t ≤ c i), T i) =
        ⋃ i ∈ Finset.univ.filter (fun i => t ≤ c i), T i := by
      ext y; simp [Finset.mem_filter]
    rw [h_eq_union]
    unfold rectIntegralDiff
    rw [Set.prod_iUnion₂]
    have h_disj : Set.Pairwise
        (Finset.univ.filter (fun i => t ≤ c i) : Set (Fin n)) (fun i j => Disjoint (S ×ˢ T i) (S ×ˢ T j)) := by
      intro i _ j _ hij
      exact (hT_disj i j hij).set_prod_right S S
    rw [integral_biUnion_finset _ (fun i _ => hS.prod (hT_meas i)) h_disj
        (fun i _ => hK_int.integrableOn)]
    rw [Finset.sum_filter]
  have h_rhs_eq : ∫ t in Set.Ioc 0 1, rectIntegralDiff U W S {y | t ≤ g y} =
      ∫ t in Set.Ioc 0 1, ∑ i : Fin n,
        if t ≤ c i then rectIntegralDiff U W S (T i) else 0 := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [h_level t ht.1, h_rect_union t ht.1]
  rw [h_rhs_eq]
  rw [integral_finsetSum]
  ·
    congr 1; ext i
    have h_ite_eq : ∀ t : ℝ,
        (if t ≤ c i then rectIntegralDiff U W S (T i) else 0) =
        (Set.Iic (c i)).indicator (fun _ => rectIntegralDiff U W S (T i)) t := by
      intro t
      by_cases h : t ≤ c i
      · simp [Set.mem_Iic.mpr h, h]
      · have : t ∉ Set.Iic (c i) := by simp [Set.mem_Iic]; linarith [not_le.mp h]
        simp [this, h]
    simp_rw [h_ite_eq]
    rw [setIntegral_indicator measurableSet_Iic]
    rw [Set.Ioc_inter_Iic, min_eq_right (hc_bound i).2]
    by_cases hci0 : c i ≤ 0
    · rw [le_antisymm hci0 (hc_bound i).1, Set.Ioc_self, setIntegral_empty, zero_mul]
    · push Not at hci0
      rw [setIntegral_const, smul_eq_mul]
      congr 1
      unfold Measure.real
      rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hci0.le]
  · intro i _
    have : (fun t => if t ≤ c i then rectIntegralDiff U W S (T i) else 0) =
        (Set.Iic (c i)).indicator (fun _ => rectIntegralDiff U W S (T i)) := by
      ext t; by_cases h : t ≤ c i
      · simp [Set.mem_Iic.mpr h, h]
      · have : t ∉ Set.Iic (c i) := by simp [Set.mem_Iic]; linarith [not_le.mp h]
        simp [this, h]
    rw [this]
    exact (integrable_const _).indicator measurableSet_Iic
private lemma abs_weighted_integral_diff_indicator_general_le (U W : Graphon α μ)
    (S : Set α) (hS : MeasurableSet S) (g : α → ℝ)
    (hg_meas : Measurable g) (hg_bound : ∀ y, g y ∈ Set.Icc 0 1) :
    |∫ x, ∫ y, S.indicator (fun _ => (1:ℝ)) x * g y *
      (U.toAEEqFun (x, y) - W.toAEEqFun (x, y)) ∂μ ∂μ| ≤ cutNormDiff U W := by
  have hT_meas : ∀ t, MeasurableSet {y | t ≤ g y} := fun t => hg_meas measurableSet_Ici
  have h_rect_bound : ∀ t, |rectIntegralDiff U W S {y | t ≤ g y}| ≤ cutNormDiff U W :=
    fun t => abs_rectIntegralDiff_le U W hS (hT_meas t)
  have h_diff_int : Integrable (fun p => U.toAEEqFun p - W.toAEEqFun p) (μ.prod μ) :=
    (SymmKernel.graphon_integrable U).sub (SymmKernel.graphon_integrable W)
  have h_1g_bound : ∀ p : α × α, ‖S.indicator (fun _ => (1:ℝ)) p.1 * g p.2‖ ≤ 1 := fun p => by
    rw [Real.norm_eq_abs]
    by_cases hx : p.1 ∈ S
    · simp only [Set.indicator_of_mem hx]
      rw [one_mul, abs_of_nonneg (hg_bound p.2).1]
      exact (hg_bound p.2).2
    · simp only [Set.indicator_of_notMem hx, zero_mul, abs_zero, zero_le_one]
  have h_int : Integrable (fun p => S.indicator (fun _ => (1:ℝ)) p.1 * g p.2 *
      (U.toAEEqFun p - W.toAEEqFun p)) (μ.prod μ) := by
    apply Integrable.bdd_mul h_diff_int
    · exact ((measurable_const.indicator hS).comp measurable_fst).mul
        (hg_meas.comp measurable_snd) |>.aestronglyMeasurable
    · exact Filter.Eventually.of_forall h_1g_bound
  have h_fubini : ∫ x, ∫ y, S.indicator (fun _ => (1:ℝ)) x * g y *
      (U.toAEEqFun (x, y) - W.toAEEqFun (x, y)) ∂μ ∂μ =
      ∫ p, S.indicator (fun _ => (1:ℝ)) p.1 * g p.2 * (U.toAEEqFun p - W.toAEEqFun p) ∂(μ.prod μ) :=
    (integral_prod _ h_int).symm
  rw [h_fubini]
  set K : α × α → ℝ := fun p => U.toAEEqFun p - W.toAEEqFun p with hK_def
  set F : ℝ → α × α → ℝ :=
    fun t p => S.indicator (fun _ => (1:ℝ)) p.1 *
      ({y : α | t ≤ g y}).indicator (fun _ => (1:ℝ)) p.2 * K p with hF_def
  have abs_ind_le_one : ∀ (A : Set α) (x : α),
      |A.indicator (fun _ => (1:ℝ)) x| ≤ 1 := by
    intro A x
    by_cases hx : x ∈ A
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  have hF_le_K : ∀ t p, |F t p| ≤ |K p| := by
    intro t p; simp only [hF_def]; rw [abs_mul, abs_mul]
    calc |S.indicator (fun _ => (1:ℝ)) p.1| *
          |({y : α | t ≤ g y}).indicator (fun _ => (1:ℝ)) p.2| * |K p|
        ≤ 1 * 1 * |K p| := by
          gcongr; exact abs_ind_le_one _ _; exact abs_ind_le_one _ _
      _ = |K p| := by ring
  have hK_int : Integrable K (μ.prod μ) := h_diff_int
  have hF_meas : Measurable (Function.uncurry F) := by
    simp only [hF_def]
    apply Measurable.mul
    · apply Measurable.mul
      ·
        exact (measurable_const.indicator hS).comp (measurable_fst.comp measurable_snd)
      ·
        exact (measurable_const (a := (1 : ℝ))).indicator
          (measurableSet_le measurable_fst (hg_meas.comp (measurable_snd.comp measurable_snd)))
    · exact (U.toAEEqFun.measurable.sub W.toAEEqFun.measurable).comp measurable_snd
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc (0:ℝ) 1)).prod (μ.prod μ)) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    constructor
    ·
      apply Filter.Eventually.of_forall
      intro t
      apply Integrable.bdd_mul hK_int
      · exact ((measurable_const.indicator hS).comp measurable_fst).mul
            ((measurable_const.indicator (hT_meas t)).comp measurable_snd)
          |>.aestronglyMeasurable
      · apply Filter.Eventually.of_forall
        intro p; rw [Real.norm_eq_abs, abs_mul]
        calc |S.indicator (fun _ => (1:ℝ)) p.1| *
              |({y | t ≤ g y}).indicator (fun _ => (1:ℝ)) p.2|
            ≤ 1 * 1 := by gcongr; exact abs_ind_le_one _ _; exact abs_ind_le_one _ _
          _ = 1 := one_mul 1
    ·
      have hF_norm_bound : ∀ t : ℝ,
          ∫ p, ‖Function.uncurry F (t, p)‖ ∂(μ.prod μ) ≤ ∫ p, |K p| ∂(μ.prod μ) := by
        intro t
        apply integral_mono_of_nonneg
        · apply Filter.Eventually.of_forall; intro p; exact norm_nonneg _
        · exact hK_int.abs
        · apply Filter.Eventually.of_forall; intro p
          simp only [Function.uncurry, Real.norm_eq_abs]
          exact hF_le_K t p
      have hF_norm_aesm : AEStronglyMeasurable
          (fun t => ∫ p, ‖Function.uncurry F (t, p)‖ ∂(μ.prod μ))
          (volume.restrict (Set.Ioc 0 1)) :=
        hF_meas.norm.aestronglyMeasurable.integral_prod_right'
      exact Integrable.of_bound hF_norm_aesm (∫ p, |K p| ∂(μ.prod μ))
        (Filter.Eventually.of_forall (fun t => by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun p => norm_nonneg _))]
          exact hF_norm_bound t))
  have h_swap : ∫ t, ∫ p, F t p ∂(μ.prod μ) ∂(volume.restrict (Set.Ioc 0 1)) =
      ∫ p, ∫ t, F t p ∂(volume.restrict (Set.Ioc 0 1)) ∂(μ.prod μ) :=
    integral_integral_swap hF_int
  have h_inner_t : ∀ p, ∫ t, F t p ∂(volume.restrict (Set.Ioc 0 1)) =
      S.indicator (fun _ => (1:ℝ)) p.1 * g p.2 * K p := by
    intro p; simp only [hF_def]
    rw [show (fun t => S.indicator (fun _ => (1:ℝ)) p.1 *
        ({y | t ≤ g y}).indicator (fun _ => (1:ℝ)) p.2 * K p) =
        (fun t => (S.indicator (fun _ => (1:ℝ)) p.1 * K p) *
        ({y | t ≤ g y}).indicator (fun _ => (1:ℝ)) p.2) from funext (fun t => by ring)]
    rw [integral_const_mul]
    have h_gp : g p.2 ∈ Set.Icc 0 1 := hg_bound p.2
    have h_layer : ∫ t in Set.Ioc 0 1,
        ({y : α | t ≤ g y}).indicator (fun _ => (1:ℝ)) p.2 = g p.2 := by
      have h_ind_eq : (fun t : ℝ => ({y : α | t ≤ g y}).indicator (fun _ => (1:ℝ)) p.2) =
          (fun t : ℝ => (Set.Iic (g p.2)).indicator (fun _ => (1:ℝ)) t) := by
        funext t
        by_cases h : t ≤ g p.2
        · simp [Set.indicator_of_mem (show p.2 ∈ {y : α | t ≤ g y} from h),
                Set.indicator_of_mem (Set.mem_Iic.mpr h)]
        · push Not at h
          simp [Set.indicator_of_notMem (show p.2 ∉ {y : α | t ≤ g y} from not_le.mpr h),
                Set.indicator_of_notMem (show t ∉ Set.Iic (g p.2) from not_le.mpr h)]
      rw [h_ind_eq]
      exact (layer_cake_Icc (g p.2) h_gp).symm
    rw [h_layer]; ring
  have h_inner_p : ∀ t, ∫ p, F t p ∂(μ.prod μ) =
      rectIntegralDiff U W S {y | t ≤ g y} := by
    intro t
    have h_eq : F t = (S ×ˢ {y | t ≤ g y}).indicator K := by
      ext p
      simp only [hF_def]
      by_cases hpS : p.1 ∈ S <;> by_cases hpT : p.2 ∈ {y | t ≤ g y}
      · simp [Set.indicator_of_mem hpS, Set.indicator_of_mem hpT,
              Set.indicator_of_mem (Set.mem_prod.mpr ⟨hpS, hpT⟩)]
      · have : p ∉ S ×ˢ {y | t ≤ g y} := by
              rw [Set.mem_prod, not_and_or]; exact Or.inr hpT
        simp [Set.indicator_of_mem hpS, Set.indicator_of_notMem hpT,
              Set.indicator_of_notMem this]
      · have : p ∉ S ×ˢ {y | t ≤ g y} := by
              rw [Set.mem_prod, not_and_or]; exact Or.inl hpS
        simp [Set.indicator_of_notMem hpS, Set.indicator_of_notMem this]
      · have : p ∉ S ×ˢ {y | t ≤ g y} := by
              rw [Set.mem_prod, not_and_or]; exact Or.inl hpS
        simp [Set.indicator_of_notMem hpS, Set.indicator_of_notMem this]
    rw [h_eq, integral_indicator (hS.prod (hT_meas t))]
    rfl
  have h_eq_layer : ∫ p, S.indicator (fun _ => (1:ℝ)) p.1 * g p.2 * K p ∂(μ.prod μ) =
      ∫ t in Set.Ioc 0 1, rectIntegralDiff U W S {y | t ≤ g y} := by
    have h1 : ∫ p, S.indicator (fun _ => (1:ℝ)) p.1 * g p.2 * K p ∂(μ.prod μ) =
        ∫ p, (∫ t, F t p ∂(volume.restrict (Set.Ioc 0 1))) ∂(μ.prod μ) := by
      congr 1; ext p; exact (h_inner_t p).symm
    rw [h1, ← h_swap]
    congr 1; ext t; exact h_inner_p t
  change |∫ p, S.indicator (fun _ => (1:ℝ)) p.1 * g p.2 * K p ∂(μ.prod μ)| ≤ _
  rw [h_eq_layer]
  have h_vol_Ioc : (volume (Set.Ioc (0:ℝ) 1)).toReal = 1 := by
    rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1)]
  have h_Ioc_finite : (volume (Set.Ioc (0:ℝ) 1)) < ⊤ := by
    rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_lt_top
  calc |∫ t in Set.Ioc 0 1, rectIntegralDiff U W S {y | t ≤ g y}|
      = ‖∫ t in Set.Ioc 0 1, rectIntegralDiff U W S {y | t ≤ g y}‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ cutNormDiff U W * (volume (Set.Ioc (0:ℝ) 1)).toReal :=
        norm_setIntegral_le_of_norm_le_const h_Ioc_finite
          (fun t _ => by rw [Real.norm_eq_abs]; exact h_rect_bound t)
    _ = cutNormDiff U W * 1 := by rw [h_vol_Ioc]
    _ = cutNormDiff U W := mul_one _
theorem abs_weighted_integral_diff_le (U W : Graphon α μ) (f g : α → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bound : ∀ x, f x ∈ Set.Icc 0 1) (hg_bound : ∀ x, g x ∈ Set.Icc 0 1) :
    |∫ x, ∫ y, f x * g y * (U.toAEEqFun (x, y) - W.toAEEqFun (x, y)) ∂μ ∂μ| ≤
      cutNormDiff U W := by
  have hS_meas : ∀ s, MeasurableSet {x | s ≤ f x} := fun s => hf_meas measurableSet_Ici
  have hT_meas : ∀ t, MeasurableSet {y | t ≤ g y} := fun t => hg_meas measurableSet_Ici
  have h_indicator_bound : ∀ s t, |rectIntegralDiff U W {x | s ≤ f x} {y | t ≤ g y}| ≤
      cutNormDiff U W := fun s t => abs_rectIntegralDiff_le U W (hS_meas s) (hT_meas t)
  have h_diff_int : Integrable (fun p => U.toAEEqFun p - W.toAEEqFun p) (μ.prod μ) :=
    (SymmKernel.graphon_integrable U).sub (SymmKernel.graphon_integrable W)
  have h_fg_bound : ∀ p : α × α, ‖f p.1 * g p.2‖ ≤ 1 := fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_bound p.1).1 (hg_bound p.2).1)]
    exact mul_le_one₀ (hf_bound p.1).2 (hg_bound p.2).1 (hg_bound p.2).2
  have h_fgK_int : Integrable (fun p => f p.1 * g p.2 * (U.toAEEqFun p - W.toAEEqFun p)) (μ.prod μ) := by
    apply Integrable.bdd_mul h_diff_int
    · exact (hf_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd) |>.aestronglyMeasurable
    · exact Filter.Eventually.of_forall h_fg_bound
  have h_fubini : ∫ x, ∫ y, f x * g y * (U.toAEEqFun (x, y) - W.toAEEqFun (x, y)) ∂μ ∂μ =
      ∫ p, f p.1 * g p.2 * (U.toAEEqFun p - W.toAEEqFun p) ∂(μ.prod μ) := (integral_prod _ h_fgK_int).symm
  rw [h_fubini]
  set K : α × α → ℝ := fun p => U.toAEEqFun p - W.toAEEqFun p with hK_def
  set F : ℝ → α × α → ℝ :=
    fun s p => ({x : α | s ≤ f x}).indicator (fun _ => (1:ℝ)) p.1 * g p.2 * K p with hF_def
  have abs_ind_le_one : ∀ (A : Set α) (x : α),
      |A.indicator (fun _ => (1:ℝ)) x| ≤ 1 := by
    intro A x
    by_cases hx : x ∈ A
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  have hF_le_K : ∀ s p, |F s p| ≤ |K p| := by
    intro s p; simp only [hF_def]; rw [abs_mul, abs_mul]
    calc |({x : α | s ≤ f x}).indicator (fun _ => (1:ℝ)) p.1| * |g p.2| * |K p|
        ≤ 1 * 1 * |K p| := by
          gcongr
          · exact abs_ind_le_one _ _
          · rw [abs_of_nonneg (hg_bound p.2).1]; exact (hg_bound p.2).2
      _ = |K p| := by ring
  have hK_int : Integrable K (μ.prod μ) := h_diff_int
  have hF_meas : Measurable (Function.uncurry F) := by
    simp only [hF_def]
    apply Measurable.mul
    · apply Measurable.mul
      ·
        exact (measurable_const (a := (1 : ℝ))).indicator
          (measurableSet_le measurable_fst (hf_meas.comp (measurable_fst.comp measurable_snd)))
      ·
        exact hg_meas.comp (measurable_snd.comp measurable_snd)
    · exact (U.toAEEqFun.measurable.sub W.toAEEqFun.measurable).comp measurable_snd
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc (0:ℝ) 1)).prod (μ.prod μ)) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    constructor
    ·
      apply Filter.Eventually.of_forall
      intro s
      apply Integrable.bdd_mul hK_int
      · exact ((measurable_const.indicator (hS_meas s)).comp measurable_fst).mul
            (hg_meas.comp measurable_snd)
          |>.aestronglyMeasurable
      · apply Filter.Eventually.of_forall
        intro p; rw [Real.norm_eq_abs, abs_mul]
        calc |({x | s ≤ f x}).indicator (fun _ => (1:ℝ)) p.1| * |g p.2|
            ≤ 1 * 1 := by
              gcongr
              · exact abs_ind_le_one _ _
              · rw [abs_of_nonneg (hg_bound p.2).1]; exact (hg_bound p.2).2
          _ = 1 := one_mul 1
    ·
      have hF_norm_bound : ∀ s : ℝ,
          ∫ p, ‖Function.uncurry F (s, p)‖ ∂(μ.prod μ) ≤ ∫ p, |K p| ∂(μ.prod μ) := by
        intro s
        apply integral_mono_of_nonneg
        · apply Filter.Eventually.of_forall; intro p; exact norm_nonneg _
        · exact hK_int.abs
        · apply Filter.Eventually.of_forall; intro p
          simp only [Function.uncurry, Real.norm_eq_abs]
          exact hF_le_K s p
      have hF_norm_aesm : AEStronglyMeasurable
          (fun s => ∫ p, ‖Function.uncurry F (s, p)‖ ∂(μ.prod μ))
          (volume.restrict (Set.Ioc 0 1)) :=
        hF_meas.norm.aestronglyMeasurable.integral_prod_right'
      exact Integrable.of_bound hF_norm_aesm (∫ p, |K p| ∂(μ.prod μ))
        (Filter.Eventually.of_forall (fun s => by
          rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun p => norm_nonneg _))]
          exact hF_norm_bound s))
  have h_swap : ∫ s, ∫ p, F s p ∂(μ.prod μ) ∂(volume.restrict (Set.Ioc 0 1)) =
      ∫ p, ∫ s, F s p ∂(volume.restrict (Set.Ioc 0 1)) ∂(μ.prod μ) :=
    integral_integral_swap hF_int
  have h_inner_s : ∀ p, ∫ s, F s p ∂(volume.restrict (Set.Ioc 0 1)) =
      f p.1 * g p.2 * K p := by
    intro p; simp only [hF_def]
    rw [show (fun s => ({x | s ≤ f x}).indicator (fun _ => (1:ℝ)) p.1 * g p.2 * K p) =
        (fun s => (g p.2 * K p) *
        ({x | s ≤ f x}).indicator (fun _ => (1:ℝ)) p.1) from funext (fun s => by ring)]
    rw [integral_const_mul]
    have h_fp : f p.1 ∈ Set.Icc 0 1 := hf_bound p.1
    have h_layer : ∫ s in Set.Ioc 0 1,
        ({x : α | s ≤ f x}).indicator (fun _ => (1:ℝ)) p.1 = f p.1 := by
      have h_ind_eq : (fun s : ℝ => ({x : α | s ≤ f x}).indicator (fun _ => (1:ℝ)) p.1) =
          (fun s : ℝ => (Set.Iic (f p.1)).indicator (fun _ => (1:ℝ)) s) := by
        funext s
        by_cases h : s ≤ f p.1
        · simp [Set.indicator_of_mem (show p.1 ∈ {x : α | s ≤ f x} from h),
                Set.indicator_of_mem (Set.mem_Iic.mpr h)]
        · push Not at h
          simp [Set.indicator_of_notMem (show p.1 ∉ {x : α | s ≤ f x} from not_le.mpr h),
                Set.indicator_of_notMem (show s ∉ Set.Iic (f p.1) from not_le.mpr h)]
      rw [h_ind_eq]
      exact (layer_cake_Icc (f p.1) h_fp).symm
    rw [h_layer]; ring
  have hF_s_int : ∀ s, Integrable (F s) (μ.prod μ) := by
    intro s
    apply Integrable.bdd_mul hK_int
    · exact ((measurable_const.indicator (hS_meas s)).comp measurable_fst).mul
          (hg_meas.comp measurable_snd)
        |>.aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro p; rw [Real.norm_eq_abs, abs_mul]
      calc |({x | s ≤ f x}).indicator (fun _ => (1:ℝ)) p.1| * |g p.2|
          ≤ 1 * 1 := by
            gcongr
            · exact abs_ind_le_one _ _
            · rw [abs_of_nonneg (hg_bound p.2).1]; exact (hg_bound p.2).2
        _ = 1 := one_mul 1
  have h_bound_s : ∀ s, |∫ p, F s p ∂(μ.prod μ)| ≤ cutNormDiff U W := by
    intro s
    have h_fubini_s : ∫ p, F s p ∂(μ.prod μ) =
        ∫ x, ∫ y, ({x : α | s ≤ f x}).indicator (fun _ => (1:ℝ)) x * g y *
          (U.toAEEqFun (x, y) - W.toAEEqFun (x, y)) ∂μ ∂μ := by
      rw [integral_prod _ (hF_s_int s)]
    rw [h_fubini_s]
    exact abs_weighted_integral_diff_indicator_general_le U W _ (hS_meas s) g hg_meas hg_bound
  have h_eq_layer : ∫ p, f p.1 * g p.2 * K p ∂(μ.prod μ) =
      ∫ s in Set.Ioc 0 1, (∫ p, F s p ∂(μ.prod μ)) := by
    have h1 : ∫ p, f p.1 * g p.2 * K p ∂(μ.prod μ) =
        ∫ p, (∫ s, F s p ∂(volume.restrict (Set.Ioc 0 1))) ∂(μ.prod μ) := by
      congr 1; ext p; exact (h_inner_s p).symm
    rw [h1, ← h_swap]
  change |∫ p, f p.1 * g p.2 * K p ∂(μ.prod μ)| ≤ _
  rw [h_eq_layer]
  have h_vol_Ioc : (volume (Set.Ioc (0:ℝ) 1)).toReal = 1 := by
    rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1)]
  have h_Ioc_finite : (volume (Set.Ioc (0:ℝ) 1)) < ⊤ := by
    rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_lt_top
  calc |∫ s in Set.Ioc 0 1, ∫ p, F s p ∂(μ.prod μ)|
      = ‖∫ s in Set.Ioc 0 1, ∫ p, F s p ∂(μ.prod μ)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ cutNormDiff U W * (volume (Set.Ioc (0:ℝ) 1)).toReal :=
        norm_setIntegral_le_of_norm_le_const h_Ioc_finite
          (fun s _ => by rw [Real.norm_eq_abs]; exact h_bound_s s)
    _ = cutNormDiff U W * 1 := by rw [h_vol_Ioc]
    _ = cutNormDiff U W := mul_one _
end CutNormDiff
section CutDistance
variable [IsProbabilityMeasure μ]
noncomputable def cutDistance (U W : Graphon α μ) : ℝ :=
  sInf {d : ℝ | ∃ (φ ψ : α → α) (hφ : MeasurePreserving φ μ μ) (hψ : MeasurePreserving ψ μ μ),
        d = cutNormDiff (pullback U φ hφ) (pullback W ψ hψ)}
theorem cutDistance_nonneg (U W : Graphon α μ) : 0 ≤ cutDistance U W := by
  unfold cutDistance
  apply Real.sInf_nonneg
  intro d ⟨φ, ψ, hφ, hψ, hd⟩
  rw [hd]
  exact cutNormDiff_nonneg (pullback U φ hφ) (pullback W ψ hψ)
theorem cutDistance_set_nonempty (U W : Graphon α μ) :
    {d : ℝ | ∃ (φ ψ : α → α) (hφ : MeasurePreserving φ μ μ) (hψ : MeasurePreserving ψ μ μ),
        d = cutNormDiff (pullback U φ hφ) (pullback W ψ hψ)}.Nonempty :=
  ⟨cutNormDiff (pullback U id (MeasurePreserving.id μ)) (pullback W id (MeasurePreserving.id μ)),
   id, id, MeasurePreserving.id μ, MeasurePreserving.id μ, rfl⟩
theorem cutDistance_self (W : Graphon α μ) : cutDistance W W = 0 := by
  unfold cutDistance
  apply le_antisymm
  ·
    apply csInf_le
    ·
      use 0
      intro d ⟨φ, ψ, hφ, hψ, hd⟩
      rw [hd]
      exact cutNormDiff_nonneg (pullback W φ hφ) (pullback W ψ hψ)
    ·
      refine ⟨id, id, MeasurePreserving.id μ, MeasurePreserving.id μ, ?_⟩
      simp only [pullback_id]
      exact (cutNormDiff_self W).symm
  · exact cutDistance_nonneg W W
theorem cutDistance_le_cutNormDiff (U W : Graphon α μ) :
    cutDistance U W ≤ cutNormDiff U W := by
  unfold cutDistance
  apply csInf_le
  · use 0
    intro d ⟨φ, ψ, hφ, hψ, hd⟩
    rw [hd]
    exact cutNormDiff_nonneg (pullback U φ hφ) (pullback W ψ hψ)
  · exact ⟨id, id, MeasurePreserving.id μ, MeasurePreserving.id μ, by rw [pullback_id, pullback_id]⟩
theorem cutDistance_le_one (U W : Graphon α μ) : cutDistance U W ≤ 1 := by
  unfold cutDistance
  have h_bdd : BddBelow {d : ℝ | ∃ (φ ψ : α → α) (hφ : MeasurePreserving φ μ μ)
      (hψ : MeasurePreserving ψ μ μ), d = cutNormDiff (pullback U φ hφ) (pullback W ψ hψ)} := by
    use 0
    intro d ⟨φ, ψ, hφ, hψ, hd⟩
    rw [hd]
    exact cutNormDiff_nonneg (pullback U φ hφ) (pullback W ψ hψ)
  have h_in_set : cutNormDiff U W ∈ {d : ℝ | ∃ (φ ψ : α → α) (hφ : MeasurePreserving φ μ μ)
      (hψ : MeasurePreserving ψ μ μ), d = cutNormDiff (pullback U φ hφ) (pullback W ψ hψ)} := by
    refine ⟨id, id, MeasurePreserving.id μ, MeasurePreserving.id μ, ?_⟩
    rw [pullback_id, pullback_id]
  calc sInf {d : ℝ | ∃ (φ ψ : α → α) (hφ : MeasurePreserving φ μ μ)
        (hψ : MeasurePreserving ψ μ μ), d = cutNormDiff (pullback U φ hφ) (pullback W ψ hψ)}
      ≤ cutNormDiff U W := csInf_le h_bdd h_in_set
    _ ≤ 1 := cutNormDiff_le_one U W
theorem mp_align_forces_equal_measure
    {e : α ≃ᵐ α} (he : MeasurePreserving e μ μ) {S T : Set α} (hT : MeasurableSet T)
    (h1 : μ (S \ e ⁻¹' T) = 0) (h2 : μ (e ⁻¹' T \ S) = 0) :
    μ S = μ T := by
  have hae : S =ᵐ[μ] e ⁻¹' T := by rw [ae_eq_set]; exact ⟨h1, h2⟩
  rw [measure_congr hae, he.measure_preimage hT.nullMeasurableSet]
theorem mp_maps_into_forces_measure_le
    {e : α ≃ᵐ α} (he : MeasurePreserving e μ μ) {S T : Set α} (hT : MeasurableSet T)
    (h : ∀ᵐ x ∂μ, x ∈ S → e x ∈ T) :
    μ S ≤ μ T := by
  have hsub : S ≤ᵐ[μ] e ⁻¹' T := h
  calc μ S ≤ μ (e ⁻¹' T) := measure_mono_ae hsub
    _ = μ T := he.measure_preimage hT.nullMeasurableSet
open ProbabilityTheory Graphon.MeasureIso in
theorem MeasurePreserving.exists_common_coupling_maps [StandardBorelSpace α] [NullSingletonClass μ]
    (ψ₁ : α → α) (hψ₁ : MeasurePreserving ψ₁ μ μ)
    (φ₂ : α → α) (hφ₂ : MeasurePreserving φ₂ μ μ) :
    ∃ (χ₁ χ₂ : α → α)
      (hχ₁ : MeasurePreserving χ₁ μ μ) (hχ₂ : MeasurePreserving χ₂ μ μ),
      ψ₁ ∘ χ₁ =ᵐ[μ] φ₂ ∘ χ₂ := by
  classical
  haveI : Nonempty α := by
    by_contra h
    simp only [not_nonempty_iff] at h
    exact zero_ne_one (by rw [← measure_univ (μ := μ), Set.univ_eq_empty_iff.mpr h, measure_empty])
  set g₁ : α → α × α := fun x ↦ (ψ₁ x, x) with hg₁def
  set g₂ : α → α × α := fun x ↦ (φ₂ x, x) with hg₂def
  have hg₁ : Measurable g₁ := hψ₁.measurable.prodMk measurable_id
  have hg₂ : Measurable g₂ := hφ₂.measurable.prodMk measurable_id
  set G₁ : Measure (α × α) := μ.map g₁ with hG₁
  set G₂ : Measure (α × α) := μ.map g₂ with hG₂
  haveI : IsProbabilityMeasure G₁ := inferInstance
  haveI : IsProbabilityMeasure G₂ := inferInstance
  have hfst1 : G₁.fst = μ := by
    rw [hG₁, Measure.fst, Measure.map_map measurable_fst hg₁, hg₁def]; exact hψ₁.map_eq
  have hfst2 : G₂.fst = μ := by
    rw [hG₂, Measure.fst, Measure.map_map measurable_fst hg₂, hg₂def]; exact hφ₂.map_eq
  have hsnd1 : G₁.snd = μ := by
    rw [hG₁, Measure.snd, Measure.map_map measurable_snd hg₁, hg₁def]; exact Measure.map_id
  have hsnd2 : G₂.snd = μ := by
    rw [hG₂, Measure.snd, Measure.map_map measurable_snd hg₂, hg₂def]; exact Measure.map_id
  set κ₁ : Kernel α α := G₁.condKernel with hκ₁
  set κ₂ : Kernel α α := G₂.condKernel with hκ₂
  haveI : IsMarkovKernel κ₁ := by rw [hκ₁]; infer_instance
  haveI : IsMarkovKernel κ₂ := by rw [hκ₂]; infer_instance
  have hdis1 : μ ⊗ₘ κ₁ = G₁ := by rw [← hfst1]; exact Measure.disintegrate G₁ κ₁
  have hdis2 : μ ⊗ₘ κ₂ = G₂ := by rw [← hfst2]; exact Measure.disintegrate G₂ κ₂
  have hmeasset1 : MeasurableSet {q : α × α | ψ₁ q.2 = q.1} :=
    measurableSet_eq_fun (hψ₁.measurable.comp measurable_snd) measurable_fst
  have hmeasset2 : MeasurableSet {q : α × α | φ₂ q.2 = q.1} :=
    measurableSet_eq_fun (hφ₂.measurable.comp measurable_snd) measurable_fst
  have hG1supp : ∀ᵐ q ∂G₁, ψ₁ q.2 = q.1 := by
    rw [hG₁, ae_map_iff hg₁.aemeasurable hmeasset1]
    exact ae_of_all _ fun x ↦ rfl
  have hG2supp : ∀ᵐ q ∂G₂, φ₂ q.2 = q.1 := by
    rw [hG₂, ae_map_iff hg₂.aemeasurable hmeasset2]
    exact ae_of_all _ fun x ↦ rfl
  have hκ1supp : ∀ᵐ v ∂μ, ∀ᵐ b ∂κ₁ v, ψ₁ b = v := by
    have h : ∀ᵐ q ∂(μ ⊗ₘ κ₁), ψ₁ q.2 = q.1 := by rw [hdis1]; exact hG1supp
    exact (Measure.ae_compProd_iff hmeasset1).mp h
  have hκ2supp : ∀ᵐ v ∂μ, ∀ᵐ b ∂κ₂ v, φ₂ b = v := by
    have h : ∀ᵐ q ∂(μ ⊗ₘ κ₂), φ₂ q.2 = q.1 := by rw [hdis2]; exact hG2supp
    exact (Measure.ae_compProd_iff hmeasset2).mp h
  set Ω : Measure (α × (α × α)) := μ ⊗ₘ (κ₁ ×ₖ κ₂) with hΩ
  haveI : IsProbabilityMeasure Ω := by rw [hΩ]; infer_instance
  set ρ : Measure (α × α) := Ω.snd with hρ
  haveI : IsProbabilityMeasure ρ := by rw [hρ]; infer_instance
  have hkfst : (κ₁ ×ₖ κ₂).map Prod.fst = κ₁ := by rw [← Kernel.fst_eq]; exact Kernel.fst_prod κ₁ κ₂
  have hksnd : (κ₁ ×ₖ κ₂).map Prod.snd = κ₂ := by rw [← Kernel.snd_eq]; exact Kernel.snd_prod κ₁ κ₂
  have marg1 : Ω.map (fun q : α × (α × α) ↦ q.2.1) = μ := by
    have e1 : Ω.map (Prod.map id Prod.fst) = G₁ := by
      rw [hΩ, ← Measure.compProd_map measurable_fst, hkfst, hdis1]
    calc Ω.map (fun q : α × (α × α) ↦ q.2.1)
        = (Ω.map (Prod.map id Prod.fst)).map Prod.snd := by
          rw [Measure.map_map measurable_snd (measurable_id.prodMap measurable_fst)]; rfl
      _ = G₁.map Prod.snd := by rw [e1]
      _ = μ := hsnd1
  have marg2 : Ω.map (fun q : α × (α × α) ↦ q.2.2) = μ := by
    have e2 : Ω.map (Prod.map id Prod.snd) = G₂ := by
      rw [hΩ, ← Measure.compProd_map measurable_snd, hksnd, hdis2]
    calc Ω.map (fun q : α × (α × α) ↦ q.2.2)
        = (Ω.map (Prod.map id Prod.snd)).map Prod.snd := by
          rw [Measure.map_map measurable_snd (measurable_id.prodMap measurable_snd)]; rfl
      _ = G₂.map Prod.snd := by rw [e2]
      _ = μ := hsnd2
  have hρfst : ρ.fst = μ := by
    rw [hρ]
    show (Ω.map Prod.snd).map Prod.fst = μ
    rw [Measure.map_map measurable_fst measurable_snd]; exact marg1
  have hρsnd : ρ.snd = μ := by
    rw [hρ]
    show (Ω.map Prod.snd).map Prod.snd = μ
    rw [Measure.map_map measurable_snd measurable_snd]; exact marg2
  haveI : NullSingletonClass ρ := by
    refine ⟨fun p ↦ ?_⟩
    have hle : ρ {p} ≤ ρ.fst {p.1} := by
      rw [Measure.fst_apply (measurableSet_singleton p.1)]
      exact measure_mono (by rintro q rfl; exact rfl)
    rw [hρfst] at hle
    exact le_antisymm (hle.trans (measure_singleton p.1).le) bot_le
  have hmeassetρ : MeasurableSet {w : α × α | ψ₁ w.1 = φ₂ w.2} :=
    measurableSet_eq_fun (hψ₁.measurable.comp measurable_fst) (hφ₂.measurable.comp measurable_snd)
  have hΩsupp : ∀ᵐ q ∂Ω, ψ₁ q.2.1 = φ₂ q.2.2 := by
    have hmeassetΩ : MeasurableSet {q : α × (α × α) | ψ₁ q.2.1 = φ₂ q.2.2} :=
      measurableSet_eq_fun (hψ₁.measurable.comp (measurable_fst.comp measurable_snd))
        (hφ₂.measurable.comp (measurable_snd.comp measurable_snd))
    rw [hΩ, Measure.ae_compProd_iff hmeassetΩ]
    filter_upwards [hκ1supp, hκ2supp] with v hv1 hv2
    rw [Kernel.prod_apply]
    have ha1 : ∀ᵐ w ∂(κ₁ v).prod (κ₂ v), ψ₁ w.1 = v :=
      Measure.quasiMeasurePreserving_fst.ae hv1
    have ha2 : ∀ᵐ w ∂(κ₁ v).prod (κ₂ v), φ₂ w.2 = v :=
      Measure.quasiMeasurePreserving_snd.ae hv2
    filter_upwards [ha1, ha2] with w hw1 hw2
    rw [hw1, hw2]
  have hρsupp : ∀ᵐ w ∂ρ, ψ₁ w.1 = φ₂ w.2 := by
    rw [hρ, Measure.snd, ae_map_iff measurable_snd.aemeasurable hmeassetρ]
    exact hΩsupp
  obtain ⟨eα⟩ := atomless_standardBorel_mod0MeasureIso_unitInterval α μ
  obtain ⟨eρ⟩ := atomless_standardBorel_mod0MeasureIso_unitInterval (α × α) ρ
  let eρsymm : Mod0MeasureIso ℝ (α × α) (volume.restrict (Set.Icc 0 1)) ρ :=
    ⟨eρ.invFun, eρ.toFun, eρ.measurable_invFun, eρ.measurable_toFun,
      eρ.map_invFun, eρ.map_toFun, eρ.right_inv_ae, eρ.left_inv_ae⟩
  let tiso : Mod0MeasureIso α (α × α) μ ρ := eα.trans eρsymm
  set t : α → α × α := tiso.toFun with htdef
  have htmeas : Measurable t := tiso.measurable_toFun
  have htmap : Measure.map t μ = ρ := tiso.map_toFun
  refine ⟨fun x ↦ (t x).1, fun x ↦ (t x).2, ?_, ?_, ?_⟩
  · refine ⟨measurable_fst.comp htmeas, ?_⟩
    rw [show (fun x ↦ (t x).1) = Prod.fst ∘ t from rfl,
      ← Measure.map_map measurable_fst htmeas, htmap, ← Measure.fst, hρfst]
  · refine ⟨measurable_snd.comp htmeas, ?_⟩
    rw [show (fun x ↦ (t x).2) = Prod.snd ∘ t from rfl,
      ← Measure.map_map measurable_snd htmeas, htmap, ← Measure.snd, hρsnd]
  · have htqmp : QuasiMeasurePreserving t μ ρ := ⟨htmeas.aemeasurable, by rw [htmap]⟩
    filter_upwards [htqmp.ae hρsupp] with x hx
    exact hx
section Mod0Alignment
open Graphon.MeasureIso
private lemma equalMeasure_restrict_mod0iso [StandardBorelSpace α] [NullSingletonClass μ]
    {A B : Set α} (hAB : μ A = μ B) :
    Nonempty (Mod0MeasureIso α α (μ.restrict A) (μ.restrict B)) := by
  rcases eq_or_ne (μ A) 0 with hA0 | hApos
  · have hB0 : μ B = 0 := hAB ▸ hA0
    have hrA : μ.restrict A = 0 := Measure.restrict_eq_zero.mpr hA0
    have hrB : μ.restrict B = 0 := Measure.restrict_eq_zero.mpr hB0
    refine ⟨⟨id, id, measurable_id, measurable_id, ?_, ?_,
      Filter.EventuallyEq.rfl, Filter.EventuallyEq.rfl⟩⟩
    · rw [Measure.map_id, hrA, hrB]
    · rw [Measure.map_id, hrB, hrA]
  · have hmtop : μ A ≠ ∞ := measure_ne_top μ A
    set νA := (μ A)⁻¹ • μ.restrict A with hνAdef
    set νB := (μ A)⁻¹ • μ.restrict B with hνBdef
    haveI : IsProbabilityMeasure νA := by
      refine ⟨?_⟩
      rw [hνAdef, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hApos hmtop
    haveI : IsProbabilityMeasure νB := by
      refine ⟨?_⟩
      rw [hνBdef, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ← hAB]
      exact ENNReal.inv_mul_cancel hApos hmtop
    haveI : NullSingletonClass νA := by
      refine ⟨fun x => ?_⟩
      rw [hνAdef, Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton x),
        smul_eq_mul, measure_mono_null Set.inter_subset_left (measure_singleton x), mul_zero]
    haveI : NullSingletonClass νB := by
      refine ⟨fun x => ?_⟩
      rw [hνBdef, Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton x),
        smul_eq_mul, measure_mono_null Set.inter_subset_left (measure_singleton x), mul_zero]
    obtain ⟨eA⟩ := atomless_standardBorel_mod0MeasureIso_unitInterval α νA
    obtain ⟨eB⟩ := atomless_standardBorel_mod0MeasureIso_unitInterval α νB
    let eBsymm : Mod0MeasureIso ℝ α (volume.restrict (Set.Icc 0 1)) νB :=
      ⟨eB.invFun, eB.toFun, eB.measurable_invFun, eB.measurable_toFun,
        eB.map_invFun, eB.map_toFun, eB.right_inv_ae, eB.left_inv_ae⟩
    let σ0 : Mod0MeasureIso α α νA νB := eA.trans eBsymm
    have hinv0 : (μ A)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hmtop
    refine ⟨⟨σ0.toFun, σ0.invFun, σ0.measurable_toFun, σ0.measurable_invFun,
      ?_, ?_, ?_, ?_⟩⟩
    · have h : (μ A)⁻¹ • Measure.map σ0.toFun (μ.restrict A) = (μ A)⁻¹ • μ.restrict B := by
        rw [← Measure.map_smul _ σ0.measurable_toFun.aemeasurable]; exact σ0.map_toFun
      have h2 := congrArg (fun ν => (μ A) • ν) h
      simpa only [smul_smul, ENNReal.mul_inv_cancel hApos hmtop, one_smul] using h2
    · have h : (μ A)⁻¹ • Measure.map σ0.invFun (μ.restrict B) = (μ A)⁻¹ • μ.restrict A := by
        rw [← Measure.map_smul _ σ0.measurable_invFun.aemeasurable]; exact σ0.map_invFun
      have h2 := congrArg (fun ν => (μ A) • ν) h
      simpa only [smul_smul, ENNReal.mul_inv_cancel hApos hmtop, one_smul] using h2
    · have h := σ0.left_inv_ae
      rw [show (ae νA) = ae (μ.restrict A) from
        Measure.ae_ennreal_smul_measure_eq hinv0 (μ.restrict A)] at h
      exact h
    · have h := σ0.right_inv_ae
      rw [show (ae νB) = ae (μ.restrict B) from
        Measure.ae_ennreal_smul_measure_eq hinv0 (μ.restrict B)] at h
      exact h
private theorem exists_mod0_self_iso_aligning_cells [StandardBorelSpace α] [NullSingletonClass μ]
    (P Q : MeasurablePartition α μ) {k : ℕ} (ι_S ι_T : Fin k → Set α)
    (hS : ∀ i, ι_S i ∈ P.parts) (hT : ∀ i, ι_T i ∈ Q.parts)
    (hS_inj : Function.Injective ι_S) (hT_inj : Function.Injective ι_T)
    (h_meas : ∀ i, μ (ι_S i) = μ (ι_T i)) :
    ∃ f : Graphon.MeasureIso.Mod0MeasureIso α α μ μ,
      ∀ i, ∀ᵐ x ∂μ, x ∈ ι_S i → f.toFun x ∈ ι_T i := by
  classical
  have hmeasS : ∀ i, MeasurableSet (ι_S i) := fun i => P.measurable_parts _ (hS i)
  have hmeasT : ∀ i, MeasurableSet (ι_T i) := fun i => Q.measurable_parts _ (hT i)
  have hdisjS : Pairwise (Function.onFun Disjoint ι_S) := fun i j hij =>
    P.pairwiseDisjoint (Finset.mem_coe.mpr (hS i)) (Finset.mem_coe.mpr (hS j))
      (fun h => hij (hS_inj h))
  have hdisjT : Pairwise (Function.onFun Disjoint ι_T) := fun i j hij =>
    Q.pairwiseDisjoint (Finset.mem_coe.mpr (hT i)) (Finset.mem_coe.mpr (hT j))
      (fun h => hij (hT_inj h))
  set S : Option (Fin k) → Set α := fun o => o.elim ((⋃ i, ι_S i)ᶜ) ι_S with hSdef
  set T : Option (Fin k) → Set α := fun o => o.elim ((⋃ i, ι_T i)ᶜ) ι_T with hTdef
  have hSn : S none = (⋃ i, ι_S i)ᶜ := rfl
  have hSs : ∀ i, S (some i) = ι_S i := fun _ => rfl
  have hTn : T none = (⋃ i, ι_T i)ᶜ := rfl
  have hTs : ∀ i, T (some i) = ι_T i := fun _ => rfl
  have hSmeas : ∀ o, MeasurableSet (S o) := by
    rintro (_ | i)
    · rw [hSn]; exact (MeasurableSet.iUnion hmeasS).compl
    · rw [hSs]; exact hmeasS i
  have hTmeas : ∀ o, MeasurableSet (T o) := by
    rintro (_ | i)
    · rw [hTn]; exact (MeasurableSet.iUnion hmeasT).compl
    · rw [hTs]; exact hmeasT i
  have hReq : μ ((⋃ i, ι_S i)ᶜ) = μ ((⋃ i, ι_T i)ᶜ) := by
    rw [measure_compl (MeasurableSet.iUnion hmeasS) (measure_ne_top _ _),
      measure_compl (MeasurableSet.iUnion hmeasT) (measure_ne_top _ _),
      measure_iUnion hdisjS hmeasS, measure_iUnion hdisjT hmeasT, tsum_congr h_meas]
  have hmeasEq : ∀ o, μ (S o) = μ (T o) := by
    rintro (_ | i)
    · rw [hSn, hTn]; exact hReq
    · rw [hSs, hTs]; exact h_meas i
  let σ : ∀ o, Mod0MeasureIso α α (μ.restrict (S o)) (μ.restrict (T o)) :=
    fun o => (equalMeasure_restrict_mod0iso (hmeasEq o)).some
  let Gf : List (Fin k) → α → α := fun l =>
    List.foldr (fun i acc => (ι_S i).piecewise (σ (some i)).toFun acc) (σ none).toFun l
  let G : α → α := Gf (List.finRange k)
  let G'f : List (Fin k) → α → α := fun l =>
    List.foldr (fun i acc => (ι_T i).piecewise (σ (some i)).invFun acc) (σ none).invFun l
  let G' : α → α := G'f (List.finRange k)
  have hGfmeas : ∀ l, Measurable (Gf l) := by
    intro l; induction l with
    | nil => exact (σ none).measurable_toFun
    | cons i t ih => exact Measurable.piecewise (hmeasS i) (σ (some i)).measurable_toFun ih
  have hG'fmeas : ∀ l, Measurable (G'f l) := by
    intro l; induction l with
    | nil => exact (σ none).measurable_invFun
    | cons i t ih => exact Measurable.piecewise (hmeasT i) (σ (some i)).measurable_invFun ih
  have hGmeas : Measurable G := hGfmeas _
  have hG'meas : Measurable G' := hG'fmeas _
  have hGmem : ∀ (l : List (Fin k)) (x : α) (j : Fin k), j ∈ l → x ∈ ι_S j →
      Gf l x = (σ (some j)).toFun x := by
    intro l
    induction l with
    | nil => intro x j hj _; simp at hj
    | cons i t ih =>
      intro x j hj hxj
      show (ι_S i).piecewise (σ (some i)).toFun (Gf t) x = _
      by_cases hij : i = j
      · subst hij; exact Set.piecewise_eq_of_mem _ _ _ hxj
      · have hxi : x ∉ ι_S i := Set.disjoint_right.mp (hdisjS hij) hxj
        rw [Set.piecewise_eq_of_notMem _ _ _ hxi]
        exact ih x j ((List.mem_cons.mp hj).resolve_left (fun h => hij h.symm)) hxj
  have hGnot : ∀ (l : List (Fin k)) (x : α), (∀ j, x ∉ ι_S j) →
      Gf l x = (σ none).toFun x := by
    intro l x hx
    induction l with
    | nil => rfl
    | cons i t ih =>
      show (ι_S i).piecewise (σ (some i)).toFun (Gf t) x = _
      rw [Set.piecewise_eq_of_notMem _ _ _ (hx i)]; exact ih
  have hG'mem : ∀ (l : List (Fin k)) (y : α) (j : Fin k), j ∈ l → y ∈ ι_T j →
      G'f l y = (σ (some j)).invFun y := by
    intro l
    induction l with
    | nil => intro y j hj _; simp at hj
    | cons i t ih =>
      intro y j hj hyj
      show (ι_T i).piecewise (σ (some i)).invFun (G'f t) y = _
      by_cases hij : i = j
      · subst hij; exact Set.piecewise_eq_of_mem _ _ _ hyj
      · have hyi : y ∉ ι_T i := Set.disjoint_right.mp (hdisjT hij) hyj
        rw [Set.piecewise_eq_of_notMem _ _ _ hyi]
        exact ih y j ((List.mem_cons.mp hj).resolve_left (fun h => hij h.symm)) hyj
  have hG'not : ∀ (l : List (Fin k)) (y : α), (∀ j, y ∉ ι_T j) →
      G'f l y = (σ none).invFun y := by
    intro l y hy
    induction l with
    | nil => rfl
    | cons i t ih =>
      show (ι_T i).piecewise (σ (some i)).invFun (G'f t) y = _
      rw [Set.piecewise_eq_of_notMem _ _ _ (hy i)]; exact ih
  have hGeqS : ∀ o, ∀ x ∈ S o, G x = (σ o).toFun x := by
    rintro (_ | i) x hx
    · have hx' : ∀ j, x ∉ ι_S j := by
        intro j hj; rw [hSn] at hx; exact hx (Set.mem_iUnion.mpr ⟨j, hj⟩)
      exact hGnot _ x hx'
    · rw [hSs] at hx; exact hGmem _ x i (List.mem_finRange i) hx
  have hGeqT : ∀ o, ∀ y ∈ T o, G' y = (σ o).invFun y := by
    rintro (_ | i) y hy
    · have hy' : ∀ j, y ∉ ι_T j := by
        intro j hj; rw [hTn] at hy; exact hy (Set.mem_iUnion.mpr ⟨j, hj⟩)
      exact hG'not _ y hy'
    · rw [hTs] at hy; exact hG'mem _ y i (List.mem_finRange i) hy
  have hmapG : ∀ o, Measure.map G (μ.restrict (S o)) = μ.restrict (T o) := by
    intro o
    have hcongr : G =ᵐ[μ.restrict (S o)] (σ o).toFun :=
      (ae_restrict_iff' (hSmeas o)).mpr (Filter.Eventually.of_forall (hGeqS o))
    rw [Measure.map_congr hcongr, (σ o).map_toFun]
  have hmapG' : ∀ o, Measure.map G' (μ.restrict (T o)) = μ.restrict (S o) := by
    intro o
    have hcongr : G' =ᵐ[μ.restrict (T o)] (σ o).invFun :=
      (ae_restrict_iff' (hTmeas o)).mpr (Filter.Eventually.of_forall (hGeqT o))
    rw [Measure.map_congr hcongr, (σ o).map_invFun]
  have hmapCell : ∀ i, Measure.map G (μ.restrict (ι_S i)) = μ.restrict (ι_T i) := by
    intro i; have := hmapG (some i); rwa [hSs i, hTs i] at this
  have hSpwd : Pairwise (Function.onFun Disjoint S) := by
    rintro (_ | i) (_ | j) hne
    · exact absurd rfl hne
    · simp only [Function.onFun, hSn, hSs]
      exact (disjoint_compl_right_iff_subset.mpr (Set.subset_iUnion ι_S j)).symm
    · simp only [Function.onFun, hSn, hSs]
      exact disjoint_compl_right_iff_subset.mpr (Set.subset_iUnion ι_S i)
    · simp only [Function.onFun, hSs]
      exact hdisjS (fun h => hne (by rw [h]))
  have hTpwd : Pairwise (Function.onFun Disjoint T) := by
    rintro (_ | i) (_ | j) hne
    · exact absurd rfl hne
    · simp only [Function.onFun, hTn, hTs]
      exact (disjoint_compl_right_iff_subset.mpr (Set.subset_iUnion ι_T j)).symm
    · simp only [Function.onFun, hTn, hTs]
      exact disjoint_compl_right_iff_subset.mpr (Set.subset_iUnion ι_T i)
    · simp only [Function.onFun, hTs]
      exact hdisjT (fun h => hne (by rw [h]))
  have hμS : μ = Measure.sum (fun o => μ.restrict (S o)) := by
    have hcov : (⋃ o, S o) = Set.univ := by
      rw [Set.iUnion_option]
      show (⋃ i, ι_S i)ᶜ ∪ (⋃ i, ι_S i) = Set.univ
      exact compl_union_self _
    have h := Measure.restrict_iUnion (μ := μ) hSpwd hSmeas
    rw [hcov, Measure.restrict_univ] at h
    exact h
  have hμT : μ = Measure.sum (fun o => μ.restrict (T o)) := by
    have hcov : (⋃ o, T o) = Set.univ := by
      rw [Set.iUnion_option]
      show (⋃ i, ι_T i)ᶜ ∪ (⋃ i, ι_T i) = Set.univ
      exact compl_union_self _
    have h := Measure.restrict_iUnion (μ := μ) hTpwd hTmeas
    rw [hcov, Measure.restrict_univ] at h
    exact h
  have hmapGμ : Measure.map G μ = μ := by
    calc Measure.map G μ
        = Measure.map G (Measure.sum (fun o => μ.restrict (S o))) := by rw [← hμS]
      _ = Measure.sum (fun o => Measure.map G (μ.restrict (S o))) :=
          Measure.map_sum hGmeas.aemeasurable
      _ = Measure.sum (fun o => μ.restrict (T o)) := by rw [funext hmapG]
      _ = μ := hμT.symm
  have hmapG'μ : Measure.map G' μ = μ := by
    calc Measure.map G' μ
        = Measure.map G' (Measure.sum (fun o => μ.restrict (T o))) := by rw [← hμT]
      _ = Measure.sum (fun o => Measure.map G' (μ.restrict (T o))) :=
          Measure.map_sum hG'meas.aemeasurable
      _ = Measure.sum (fun o => μ.restrict (S o)) := by rw [funext hmapG']
      _ = μ := hμS.symm
  refine ⟨⟨G, G', hGmeas, hG'meas, hmapGμ, hmapG'μ, ?_, ?_⟩, ?_⟩
  · show (fun x => G' (G x)) =ᵐ[μ] id
    have key : ∀ o, ∀ᵐ x ∂(μ.restrict (S o)), G' (G x) = x := by
      intro o
      have h1 : ∀ᵐ x ∂(μ.restrict (S o)), G x = (σ o).toFun x :=
        (ae_restrict_iff' (hSmeas o)).mpr (Filter.Eventually.of_forall (hGeqS o))
      have h2 : ∀ᵐ x ∂(μ.restrict (S o)), (σ o).toFun x ∈ T o := by
        have hnull : (μ.restrict (S o)) {a | (σ o).toFun a ∉ T o} = 0 := by
          have hpre : {a | (σ o).toFun a ∉ T o} = (σ o).toFun ⁻¹' (T o)ᶜ := rfl
          rw [hpre, ← Measure.map_apply (σ o).measurable_toFun (hTmeas o).compl, (σ o).map_toFun,
            Measure.restrict_apply (hTmeas o).compl, Set.compl_inter_self, measure_empty]
        rw [ae_iff]; exact hnull
      have h3 : ∀ᵐ x ∂(μ.restrict (S o)), (σ o).invFun ((σ o).toFun x) = x := (σ o).left_inv_ae
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      rw [hx1, hGeqT o _ hx2]; exact hx3
    have hfull : ∀ᵐ x ∂μ, G' (G x) = x := by
      rw [hμS, Measure.ae_sum_iff]; exact key
    exact hfull
  · show (fun y => G (G' y)) =ᵐ[μ] id
    have key : ∀ o, ∀ᵐ y ∂(μ.restrict (T o)), G (G' y) = y := by
      intro o
      have h1 : ∀ᵐ y ∂(μ.restrict (T o)), G' y = (σ o).invFun y :=
        (ae_restrict_iff' (hTmeas o)).mpr (Filter.Eventually.of_forall (hGeqT o))
      have h2 : ∀ᵐ y ∂(μ.restrict (T o)), (σ o).invFun y ∈ S o := by
        have hnull : (μ.restrict (T o)) {a | (σ o).invFun a ∉ S o} = 0 := by
          have hpre : {a | (σ o).invFun a ∉ S o} = (σ o).invFun ⁻¹' (S o)ᶜ := rfl
          rw [hpre, ← Measure.map_apply (σ o).measurable_invFun (hSmeas o).compl, (σ o).map_invFun,
            Measure.restrict_apply (hSmeas o).compl, Set.compl_inter_self, measure_empty]
        rw [ae_iff]; exact hnull
      have h3 : ∀ᵐ y ∂(μ.restrict (T o)), (σ o).toFun ((σ o).invFun y) = y := (σ o).right_inv_ae
      filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
      rw [hy1, hGeqS o _ hy2]; exact hy3
    have hfull : ∀ᵐ y ∂μ, G (G' y) = y := by
      rw [hμT, Measure.ae_sum_iff]; exact key
    exact hfull
  · intro i
    rw [ae_iff]
    have hset : {x | ¬ (x ∈ ι_S i → G x ∈ ι_T i)} = ι_S i ∩ G ⁻¹' (ι_T i)ᶜ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff]
      tauto
    rw [hset, Set.inter_comm, ← Measure.restrict_apply (hGmeas (hmeasT i).compl),
      ← Measure.map_apply hGmeas (hmeasT i).compl, hmapCell i,
      Measure.restrict_apply (hmeasT i).compl, Set.compl_inter_self, measure_empty]
end Mod0Alignment
theorem MeasurePreserving.exists_controlled_cell_alignment [StandardBorelSpace α] [NullSingletonClass μ]
    (P Q : MeasurablePartition α μ)
    {k : ℕ} (ι_S ι_T : Fin k → Set α)
    (hS : ∀ i, ι_S i ∈ P.parts) (hT : ∀ i, ι_T i ∈ Q.parts)
    (hS_inj : Function.Injective ι_S) (hT_inj : Function.Injective ι_T)
    (h_meas : ∀ i, μ (ι_S i) = μ (ι_T i)) :
    ∃ (e : α ≃ᵐ α) (he : MeasurePreserving e μ μ),
      ∀ i, ∀ᵐ x ∂μ, x ∈ ι_S i → e x ∈ ι_T i := by
  obtain ⟨f, hf⟩ :=
    exists_mod0_self_iso_aligning_cells P Q ι_S ι_T hS hT hS_inj hT_inj h_meas
  obtain ⟨e, he, hae, _⟩ := f.toMeasurableEquiv
  refine ⟨e, he, fun i => ?_⟩
  filter_upwards [hae, hf i] with x hx hbound hmem
  rw [hx]; exact hbound hmem
theorem cutNormDiff_pullback_measurableEquiv (U W : Graphon α μ)
    (e : α ≃ᵐ α) (he : MeasurePreserving e μ μ) :
    cutNormDiff (pullback U e he) (pullback W e he) = cutNormDiff U W := by
  have hee : MeasurePreserving (Prod.map (⇑e) (⇑e)) (μ.prod μ) (μ.prod μ) := he.prod he
  have hemb : MeasurableEmbedding (Prod.map (⇑e) (⇑e)) :=
    e.measurableEmbedding.prodMap e.measurableEmbedding
  have rect_eq : ∀ {S T : Set α}, MeasurableSet S → MeasurableSet T →
      rectIntegralDiff (pullback U e he) (pullback W e he) S T =
      rectIntegralDiff U W (e '' S) (e '' T) := by
    intro S T hS hT
    unfold rectIntegralDiff
    have h_integrand_ae : ∀ᵐ p ∂(μ.prod μ), p ∈ S ×ˢ T →
        ((pullback U e he).toAEEqFun p - (pullback W e he).toAEEqFun p) =
        (U.toAEEqFun (Prod.map e e p) - W.toAEEqFun (Prod.map e e p)) := by
      filter_upwards [pullback_ae U (⇑e) he, pullback_ae W (⇑e) he] with p hpU hpW _
      simp only [Prod.map, hpU, hpW]
    rw [setIntegral_congr_ae (hS.prod hT) h_integrand_ae]
    rw [show (e '' S) ×ˢ (e '' T) = Prod.map (⇑e) (⇑e) '' (S ×ˢ T) from
        (Set.prodMap_image_prod (⇑e) (⇑e) S T).symm]
    exact (hee.setIntegral_image_emb hemb
      (fun p => U.toAEEqFun p - W.toAEEqFun p) (S ×ˢ T)).symm
  apply le_antisymm
  ·
    unfold cutNormDiff
    apply Real.iSup_le _ (cutNormDiff_nonneg U W)
    intro S; apply Real.iSup_le _ (cutNormDiff_nonneg U W)
    intro hS; apply Real.iSup_le _ (cutNormDiff_nonneg U W)
    intro T; apply Real.iSup_le _ (cutNormDiff_nonneg U W)
    intro hT
    rw [rect_eq hS hT]
    exact abs_rectIntegralDiff_le U W
      (e.measurableEmbedding.measurableSet_image.mpr hS)
      (e.measurableEmbedding.measurableSet_image.mpr hT)
  ·
    unfold cutNormDiff
    apply Real.iSup_le _ (cutNormDiff_nonneg (pullback U e he) (pullback W e he))
    intro S; apply Real.iSup_le _ (cutNormDiff_nonneg (pullback U e he) (pullback W e he))
    intro hS; apply Real.iSup_le _ (cutNormDiff_nonneg (pullback U e he) (pullback W e he))
    intro T; apply Real.iSup_le _ (cutNormDiff_nonneg (pullback U e he) (pullback W e he))
    intro hT
    have hS₀ : MeasurableSet (e ⁻¹' S) := e.measurable hS
    have hT₀ : MeasurableSet (e ⁻¹' T) := e.measurable hT
    rw [show S = e '' (e ⁻¹' S) from (e.surjective.image_preimage S).symm,
        show T = e '' (e ⁻¹' T) from (e.surjective.image_preimage T).symm,
        ← rect_eq hS₀ hT₀]
    exact abs_rectIntegralDiff_le (pullback U e he) (pullback W e he) hS₀ hT₀
theorem cutNormDiff_pullback_le [StandardBorelSpace α] (U W : Graphon α μ)
    (φ : α → α) (hφ : MeasurePreserving φ μ μ) :
    cutNormDiff (pullback U φ hφ) (pullback W φ hφ) ≤ cutNormDiff U W := by
  classical
  unfold cutNormDiff
  apply Real.iSup_le _ (cutNormDiff_nonneg U W)
  intro S; apply Real.iSup_le _ (cutNormDiff_nonneg U W)
  intro hS; apply Real.iSup_le _ (cutNormDiff_nonneg U W)
  intro T; apply Real.iSup_le _ (cutNormDiff_nonneg U W)
  intro hT
  set D : α × α → ℝ := fun q ↦ U.toAEEqFun q - W.toAEEqFun q with hD
  have hD_sm : StronglyMeasurable D :=
    U.toAEEqFun.stronglyMeasurable.sub W.toAEEqFun.stronglyMeasurable
  have hD_int : Integrable D (μ.prod μ) :=
    (SymmKernel.graphon_integrable U).sub (SymmKernel.graphon_integrable W)
  have hstep1 : rectIntegralDiff (pullback U φ hφ) (pullback W φ hφ) S T =
      ∫ p in S ×ˢ T, D (φ p.1, φ p.2) ∂(μ.prod μ) := by
    unfold rectIntegralDiff
    apply setIntegral_congr_ae (hS.prod hT)
    filter_upwards [pullback_ae U φ hφ, pullback_ae W φ hφ] with p hU hW _
    rw [hU, hW]
  set νS : Measure α := Measure.map φ (μ.restrict S) with hνS
  set νT : Measure α := Measure.map φ (μ.restrict T) with hνT
  have hle : ∀ R : Set α, Measure.map φ (μ.restrict R) ≤ μ := by
    intro R
    refine Measure.le_iff.mpr fun E hE ↦ ?_
    rw [Measure.map_apply hφ.measurable hE, Measure.restrict_apply (hφ.measurable hE)]
    calc μ (φ ⁻¹' E ∩ R) ≤ μ (φ ⁻¹' E) := measure_mono Set.inter_subset_left
      _ = μ E := hφ.measure_preimage hE.nullMeasurableSet
  have hleS : νS ≤ μ := hνS ▸ hle S
  have hleT : νT ≤ μ := hνT ▸ hle T
  have hacS : νS ≪ μ := Measure.absolutelyContinuous_of_le hleS
  have hacT : νT ≪ μ := Measure.absolutelyContinuous_of_le hleT
  haveI : IsFiniteMeasure νS := ⟨lt_of_le_of_lt (hleS Set.univ) (measure_lt_top μ _)⟩
  haveI : IsFiniteMeasure νT := ⟨lt_of_le_of_lt (hleT Set.univ) (measure_lt_top μ _)⟩
  set f0 : α → ℝ := fun a ↦ (νS.rnDeriv μ a).toReal with hf0
  set g0 : α → ℝ := fun b ↦ (νT.rnDeriv μ b).toReal with hg0
  have hf0_meas : Measurable f0 := (Measure.measurable_rnDeriv νS μ).ennreal_toReal
  have hg0_meas : Measurable g0 := (Measure.measurable_rnDeriv νT μ).ennreal_toReal
  have hf0_le : ∀ᵐ a ∂μ, f0 a ≤ 1 := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hleS] with a ha
    calc (νS.rnDeriv μ a).toReal ≤ (1 : ℝ≥0∞).toReal :=
          ENNReal.toReal_mono ENNReal.one_ne_top ha
      _ = 1 := ENNReal.toReal_one
  have hg0_le : ∀ᵐ b ∂μ, g0 b ≤ 1 := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hleT] with b hb
    calc (νT.rnDeriv μ b).toReal ≤ (1 : ℝ≥0∞).toReal :=
          ENNReal.toReal_mono ENNReal.one_ne_top hb
      _ = 1 := ENNReal.toReal_one
  have hkey : ∫ p in S ×ˢ T, D (φ p.1, φ p.2) ∂(μ.prod μ) =
      ∫ x, ∫ y, f0 x * g0 y * D (x, y) ∂μ ∂μ := by
    have hΦmeas : Measurable (Prod.map φ φ) := hφ.measurable.prodMap hφ.measurable
    have hmapΦ : Measure.map (Prod.map φ φ) ((μ.prod μ).restrict (S ×ˢ T)) = νS.prod νT := by
      rw [← Measure.prod_restrict, ← Measure.map_prod_map _ _ hφ.measurable hφ.measurable]
    have hF_int : Integrable (fun q : α × α ↦ f0 q.1 * g0 q.2 * D q) (μ.prod μ) := by
      refine Integrable.mono' hD_int.abs
        ((((hf0_meas.comp measurable_fst).mul (hg0_meas.comp measurable_snd)).mul
          hD_sm.measurable).aestronglyMeasurable) ?_
      have h1 : ∀ᵐ q ∂(μ.prod μ), f0 q.1 ≤ 1 :=
        Measure.quasiMeasurePreserving_fst.ae hf0_le
      have h2 : ∀ᵐ q ∂(μ.prod μ), g0 q.2 ≤ 1 :=
        Measure.quasiMeasurePreserving_snd.ae hg0_le
      filter_upwards [h1, h2] with q hq1 hq2
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |f0 q.1| * |g0 q.2| * |D q| ≤ 1 * 1 * |D q| := by
            gcongr
            · exact ((abs_of_nonneg ENNReal.toReal_nonneg).le.trans hq1)
            · exact ((abs_of_nonneg ENNReal.toReal_nonneg).le.trans hq2)
        _ = |D q| := by ring
    calc ∫ p in S ×ˢ T, D (φ p.1, φ p.2) ∂(μ.prod μ)
        = ∫ p, D (Prod.map φ φ p) ∂((μ.prod μ).restrict (S ×ˢ T)) := rfl
      _ = ∫ q, D q ∂(Measure.map (Prod.map φ φ) ((μ.prod μ).restrict (S ×ˢ T))) :=
          (integral_map hΦmeas.aemeasurable hD_sm.aestronglyMeasurable).symm
      _ = ∫ q, D q ∂(νS.prod νT) := by rw [hmapΦ]
      _ = ∫ q, D q
            ∂((μ.prod μ).withDensity fun q ↦ νS.rnDeriv μ q.1 * νT.rnDeriv μ q.2) := by
          rw [← MeasureTheory.prod_withDensity (Measure.measurable_rnDeriv νS μ)
              (Measure.measurable_rnDeriv νT μ),
            Measure.withDensity_rnDeriv_eq νS μ hacS, Measure.withDensity_rnDeriv_eq νT μ hacT]
      _ = ∫ q, (νS.rnDeriv μ q.1 * νT.rnDeriv μ q.2).toReal • D q ∂(μ.prod μ) := by
          refine integral_withDensity_eq_integral_toReal_smul
            (((Measure.measurable_rnDeriv νS μ).comp measurable_fst).mul
              ((Measure.measurable_rnDeriv νT μ).comp measurable_snd)) ?_ D
          have h1 : ∀ᵐ q ∂(μ.prod μ), νS.rnDeriv μ q.1 < ∞ :=
            Measure.quasiMeasurePreserving_fst.ae (Measure.rnDeriv_lt_top νS μ)
          have h2 : ∀ᵐ q ∂(μ.prod μ), νT.rnDeriv μ q.2 < ∞ :=
            Measure.quasiMeasurePreserving_snd.ae (Measure.rnDeriv_lt_top νT μ)
          filter_upwards [h1, h2] with q hq1 hq2
          exact ENNReal.mul_lt_top hq1 hq2
      _ = ∫ q : α × α, f0 q.1 * g0 q.2 * D q ∂(μ.prod μ) := by
          congr 1; funext q
          rw [smul_eq_mul, ENNReal.toReal_mul]
      _ = ∫ x, ∫ y, f0 x * g0 y * D (x, y) ∂μ ∂μ := integral_prod _ hF_int
  set f : α → ℝ := fun a ↦ min (f0 a) 1 with hf
  set g : α → ℝ := fun b ↦ min (g0 b) 1 with hg
  have hf_meas : Measurable f := hf0_meas.min measurable_const
  have hg_meas : Measurable g := hg0_meas.min measurable_const
  have hf_bound : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_min ENNReal.toReal_nonneg zero_le_one, min_le_right _ _⟩
  have hg_bound : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_min ENNReal.toReal_nonneg zero_le_one, min_le_right _ _⟩
  have hf_ae : (f : α → ℝ) =ᵐ[μ] f0 := by
    filter_upwards [hf0_le] with a ha using min_eq_left ha
  have hg_ae : (g : α → ℝ) =ᵐ[μ] g0 := by
    filter_upwards [hg0_le] with b hb using min_eq_left hb
  have hcongr : ∫ x, ∫ y, f0 x * g0 y * D (x, y) ∂μ ∂μ =
      ∫ x, ∫ y, f x * g y * D (x, y) ∂μ ∂μ := by
    apply integral_congr_ae
    filter_upwards [hf_ae] with x hx
    apply integral_congr_ae
    filter_upwards [hg_ae] with y hy
    rw [hx, hy]
  calc |rectIntegralDiff (pullback U φ hφ) (pullback W φ hφ) S T|
      = |∫ x, ∫ y, f x * g y * (U.toAEEqFun (x, y) - W.toAEEqFun (x, y)) ∂μ ∂μ| := by
        rw [hstep1, hkey, hcongr]
    _ ≤ cutNormDiff U W :=
        abs_weighted_integral_diff_le U W f g hf_meas hg_meas hf_bound hg_bound
theorem cutDistance_pullback_eq_zero (V : Graphon α μ) (e : α ≃ᵐ α)
    (he : MeasurePreserving e μ μ) :
    cutDistance V (pullback V e he) = 0 := by
  have he_symm : MeasurePreserving e.symm μ μ := he.symm e
  apply le_antisymm
  · have h_comp_eq : pullback V (↑e ∘ ↑e.symm) (he.comp he_symm) = V := by
      apply Graphon.ext; apply SymmKernel.ext; apply AEEqFun.ext
      filter_upwards [pullback_ae V (↑e ∘ ↑e.symm) (he.comp he_symm)] with p hp
      rw [hp]; simp
    unfold cutDistance
    apply csInf_le
    · use 0; intro d ⟨φ, ψ, hφ, hψ, hd⟩; rw [hd]; exact cutNormDiff_nonneg _ _
    · refine ⟨id, ↑e.symm, MeasurePreserving.id μ, he_symm, ?_⟩
      rw [pullback_id, pullback_pullback V (↑e) he (↑e.symm) he_symm, h_comp_eq,
          cutNormDiff_self]
  · exact cutDistance_nonneg _ _
theorem cutDistance_lt_add_of_pos (U W : Graphon α μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ ψ : α → α) (hφ : MeasurePreserving φ μ μ) (hψ : MeasurePreserving ψ μ μ),
      cutNormDiff (pullback U φ hφ) (pullback W ψ hψ) < cutDistance U W + ε := by
  unfold cutDistance
  have h_ne := cutDistance_set_nonempty U W
  have h_bdd : BddBelow {d : ℝ | ∃ (φ ψ : α → α) (hφ : MeasurePreserving φ μ μ)
      (hψ : MeasurePreserving ψ μ μ), d = cutNormDiff (pullback U φ hφ) (pullback W ψ hψ)} := by
    use 0; intro d ⟨φ, ψ, hφ, hψ, hd⟩; rw [hd]; exact cutNormDiff_nonneg _ _
  obtain ⟨d, hd_mem, hd_lt⟩ := exists_lt_of_csInf_lt h_ne (by linarith : sInf _ < sInf _ + ε)
  obtain ⟨φ, ψ, hφ, hψ, rfl⟩ := hd_mem
  exact ⟨φ, ψ, hφ, hψ, hd_lt⟩
theorem cutDistance_triangle [StandardBorelSpace α] [NullSingletonClass μ] (U V W : Graphon α μ) :
    cutDistance U W ≤ cutDistance U V + cutDistance V W := by
  rw [← sub_nonneg]
  by_contra h_neg
  push Not at h_neg
  set δ := cutDistance U W - cutDistance U V - cutDistance V W with hδ_def
  have hδ_pos : δ > 0 := by linarith
  obtain ⟨φ₁, ψ₁, hφ₁, hψ₁, h_UV⟩ := cutDistance_lt_add_of_pos U V (half_pos hδ_pos)
  obtain ⟨φ₂, ψ₂, hφ₂, hψ₂, h_VW⟩ := cutDistance_lt_add_of_pos V W (half_pos hδ_pos)
  obtain ⟨χ₁, χ₂, hχ₁, hχ₂, h_align⟩ :=
    MeasurePreserving.exists_common_coupling_maps ψ₁ hψ₁ φ₂ hφ₂
  have hφ₁χ₁ : MeasurePreserving (φ₁ ∘ χ₁) μ μ := hφ₁.comp hχ₁
  have hψ₂χ₂ : MeasurePreserving (ψ₂ ∘ χ₂) μ μ := hψ₂.comp hχ₂
  have h_inf_le : cutDistance U W ≤
      cutNormDiff (pullback U (φ₁ ∘ χ₁) hφ₁χ₁) (pullback W (ψ₂ ∘ χ₂) hψ₂χ₂) := by
    unfold cutDistance
    apply csInf_le
    · use 0; intro d ⟨φ, ψ, hφ, hψ, hd⟩; rw [hd]; exact cutNormDiff_nonneg _ _
    · exact ⟨φ₁ ∘ χ₁, ψ₂ ∘ χ₂, hφ₁χ₁, hψ₂χ₂, rfl⟩
  have hψ₁χ₁ : MeasurePreserving (ψ₁ ∘ χ₁) μ μ := hψ₁.comp hχ₁
  have hφ₂χ₂ : MeasurePreserving (φ₂ ∘ χ₂) μ μ := hφ₂.comp hχ₂
  have h_V_ae : pullback V (ψ₁ ∘ χ₁) hψ₁χ₁ = pullback V (φ₂ ∘ χ₂) hφ₂χ₂ := by
    apply Graphon.ext; apply SymmKernel.ext; apply AEEqFun.ext
    have h1 := pullback_ae V (ψ₁ ∘ χ₁) hψ₁χ₁
    have h2 := pullback_ae V (φ₂ ∘ χ₂) hφ₂χ₂
    have h_prod_ae : ∀ᵐ p ∂(μ.prod μ),
        (ψ₁ (χ₁ p.1), ψ₁ (χ₁ p.2)) = (φ₂ (χ₂ p.1), φ₂ (χ₂ p.2)) := by
      have h_fst : ∀ᵐ p ∂(μ.prod μ), ψ₁ (χ₁ p.1) = φ₂ (χ₂ p.1) :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h_align
      have h_snd : ∀ᵐ p ∂(μ.prod μ), ψ₁ (χ₁ p.2) = φ₂ (χ₂ p.2) :=
        QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h_align
      filter_upwards [h_fst, h_snd] with p hp1 hp2
      exact Prod.ext hp1 hp2
    filter_upwards [h1, h2, h_prod_ae] with p hp1 hp2 hp_eq
    rw [hp1, hp2]; simp only [Function.comp_apply] at hp_eq ⊢; rw [hp_eq]
  have h1 : cutNormDiff (pullback U (φ₁ ∘ χ₁) hφ₁χ₁) (pullback V (ψ₁ ∘ χ₁) hψ₁χ₁) ≤
      cutNormDiff (pullback U φ₁ hφ₁) (pullback V ψ₁ hψ₁) := by
    rw [show pullback U (φ₁ ∘ χ₁) hφ₁χ₁ = pullback (pullback U φ₁ hφ₁) χ₁ hχ₁ from
        (pullback_pullback U φ₁ hφ₁ χ₁ hχ₁).symm,
      show pullback V (ψ₁ ∘ χ₁) hψ₁χ₁ = pullback (pullback V ψ₁ hψ₁) χ₁ hχ₁ from
        (pullback_pullback V ψ₁ hψ₁ χ₁ hχ₁).symm]
    exact cutNormDiff_pullback_le _ _ χ₁ hχ₁
  have h2 : cutNormDiff (pullback V (ψ₁ ∘ χ₁) hψ₁χ₁) (pullback W (ψ₂ ∘ χ₂) hψ₂χ₂) ≤
      cutNormDiff (pullback V φ₂ hφ₂) (pullback W ψ₂ hψ₂) := by
    rw [h_V_ae,
      show pullback V (φ₂ ∘ χ₂) hφ₂χ₂ = pullback (pullback V φ₂ hφ₂) χ₂ hχ₂ from
        (pullback_pullback V φ₂ hφ₂ χ₂ hχ₂).symm,
      show pullback W (ψ₂ ∘ χ₂) hψ₂χ₂ = pullback (pullback W ψ₂ hψ₂) χ₂ hχ₂ from
        (pullback_pullback W ψ₂ hψ₂ χ₂ hχ₂).symm]
    exact cutNormDiff_pullback_le _ _ χ₂ hχ₂
  have h_tri := cutNormDiff_triangle
    (pullback U (φ₁ ∘ χ₁) hφ₁χ₁) (pullback V (ψ₁ ∘ χ₁) hψ₁χ₁) (pullback W (ψ₂ ∘ χ₂) hψ₂χ₂)
  linarith
theorem cutDistance_symm (U W : Graphon α μ) : cutDistance U W = cutDistance W U := by
  unfold cutDistance
  congr 1
  ext d
  constructor
  · rintro ⟨φ, ψ, hφ, hψ, hd⟩
    exact ⟨ψ, φ, hψ, hφ, by rw [hd, cutNormDiff_symm]⟩
  · rintro ⟨ψ, φ, hψ, hφ, hd⟩
    exact ⟨φ, ψ, hφ, hψ, by rw [hd, cutNormDiff_symm]⟩
end CutDistance
end Graphon
end
-- Approximation
section
open MeasureTheory Set Filter Finset
open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
namespace Graphon
section RectAverage
variable [IsProbabilityMeasure μ]
noncomputable def rectAverage (W : Graphon α μ) (S T : Set α) : ℝ :=
  if hS : μ S = 0 then 0
  else if hT : μ T = 0 then 0
  else (μ S).toReal⁻¹ * (μ T).toReal⁻¹ *
    ∫ p in S ×ˢ T, W.toAEEqFun p ∂(μ.prod μ)
theorem rectAverage_mem_Icc (W : Graphon α μ) (S T : Set α)
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    rectAverage W S T ∈ Set.Icc 0 1 := by
  unfold rectAverage
  split_ifs with hμS_zero hμT_zero
  · exact ⟨le_refl 0, zero_le_one⟩
  · exact ⟨le_refl 0, zero_le_one⟩
  ·
    have hS_pos : 0 < (μ S).toReal := ENNReal.toReal_pos hμS_zero (measure_lt_top μ S).ne
    have hT_pos : 0 < (μ T).toReal := ENNReal.toReal_pos hμT_zero (measure_lt_top μ T).ne
    have h_int_nonneg : 0 ≤ ∫ p in S ×ˢ T, W.toAEEqFun p ∂(μ.prod μ) := by
      apply setIntegral_nonneg_of_ae_restrict
      exact ae_restrict_of_ae (W.ae_mem_Icc.mono fun p hp => hp.1)
    have h_int_le : ∫ p in S ×ˢ T, W.toAEEqFun p ∂(μ.prod μ) ≤ (μ S).toReal * (μ T).toReal := by
      calc ∫ p in S ×ˢ T, W.toAEEqFun p ∂(μ.prod μ)
          ≤ ∫ _ in S ×ˢ T, (1 : ℝ) ∂(μ.prod μ) := by
            apply setIntegral_mono_ae_restrict
            · exact (SymmKernel.graphon_integrable W).integrableOn
            · exact integrable_const 1
            · exact ae_restrict_of_ae (W.ae_mem_Icc.mono fun p hp => hp.2)
        _ = ((μ.prod μ) (S ×ˢ T)).toReal := by
            rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
        _ = (μ S).toReal * (μ T).toReal := by
            rw [Measure.prod_prod]; simp only [ENNReal.toReal_mul]
    constructor
    ·
      apply mul_nonneg
      apply mul_nonneg (inv_nonneg.mpr hS_pos.le) (inv_nonneg.mpr hT_pos.le)
      exact h_int_nonneg
    ·
      calc (μ S).toReal⁻¹ * (μ T).toReal⁻¹ * ∫ p in S ×ˢ T, W.toAEEqFun p ∂(μ.prod μ)
          ≤ (μ S).toReal⁻¹ * (μ T).toReal⁻¹ * ((μ S).toReal * (μ T).toReal) := by
            apply mul_le_mul_of_nonneg_left h_int_le
            apply mul_nonneg (inv_nonneg.mpr hS_pos.le) (inv_nonneg.mpr hT_pos.le)
        _ = 1 := by field_simp
theorem rectAverage_symm (W : Graphon α μ) (S T : Set α)
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    rectAverage W S T = rectAverage W T S := by
  unfold rectAverage
  split_ifs with h1 h2 h3 _
  · rfl
  · rfl
  · rfl
  ·
    rw [mul_comm (μ S).toReal⁻¹ (μ T).toReal⁻¹]
    congr 1
    exact SymmKernel.rectIntegral_symm W.toSymmKernel hS hT
theorem rectAverage_zero (S T : Set α) : rectAverage (zero : Graphon α μ) S T = 0 := by
  unfold rectAverage
  split_ifs with hS hT
  · rfl
  · rfl
  · simp only [mul_eq_zero]
    right
    apply setIntegral_eq_zero_of_ae_eq_zero
    have h : ∀ᵐ p ∂(μ.prod μ), (zero : Graphon α μ).toAEEqFun p = 0 :=
      (AEEqFun.coeFn_const (α × α) (0 : ℝ))
    exact h.mono fun p hp _ => hp
theorem rectAverage_one {S T : Set α} (hS : μ S ≠ 0) (hT : μ T ≠ 0)
    (hSm : MeasurableSet S) (hTm : MeasurableSet T) :
    rectAverage (one : Graphon α μ) S T = 1 := by
  unfold rectAverage
  simp only [hS, hT, dite_false]
  have h_one : ∀ᵐ p ∂(μ.prod μ), (one : Graphon α μ).toAEEqFun p = 1 :=
    (AEEqFun.coeFn_const (α × α) (1 : ℝ))
  conv_lhs => rw [setIntegral_congr_ae (hSm.prod hTm) (h_one.mono fun p hp _ => hp)]
  rw [MeasureTheory.setIntegral_one_eq_measureReal, MeasureTheory.measureReal_prod_prod]
  simp only [Measure.real, ENNReal.toReal]
  have hS_nnreal : (0 : ℝ) < (μ S).toNNReal := ENNReal.toNNReal_pos hS (measure_lt_top μ S).ne
  have hT_nnreal : (0 : ℝ) < (μ T).toNNReal := ENNReal.toNNReal_pos hT (measure_lt_top μ T).ne
  field_simp [hS_nnreal.ne', hT_nnreal.ne']
end RectAverage
section Refinement
variable [IsProbabilityMeasure μ]
def Refines (Q P : MeasurablePartition α μ) : Prop :=
  ∀ T ∈ Q.parts, ∃ S ∈ P.parts, T ⊆ S
theorem Refines.refl (P : MeasurablePartition α μ) : Refines P P :=
  fun T hT => ⟨T, hT, Subset.refl T⟩
theorem Refines.trans {P Q R : MeasurablePartition α μ}
    (hPQ : Refines Q P) (hQR : Refines R Q) : Refines R P := by
  intro T hT
  obtain ⟨S, hS, hTS⟩ := hQR T hT
  obtain ⟨U, hU, hSU⟩ := hPQ S hS
  exact ⟨U, hU, hTS.trans hSU⟩
end Refinement
section Split
variable [IsProbabilityMeasure μ]
noncomputable def MeasurablePartition.splitPart (P : MeasurablePartition α μ)
    (S : Set α) (hS : S ∈ P.parts) (S₁ : Set α) (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ S) (_hS₁_pos : μ S₁ ≠ 0) (_hS₂_pos : μ (S \ S₁) ≠ 0) :
    MeasurablePartition α μ := by
  classical
  exact {
    parts := (P.parts.erase S) ∪ {S₁, S \ S₁}
    measurable_parts := fun T hT => by
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
          Finset.mem_singleton] at hT
      rcases hT with ⟨_, hT_in⟩ | (rfl | rfl)
      · exact P.measurableSet_part hT_in
      · exact hS₁_meas
      · exact (P.measurableSet_part hS).diff hS₁_meas
    pairwiseDisjoint := fun T₁ hT₁ T₂ hT₂ hne => by
      simp only [Finset.coe_union, Finset.coe_erase, Finset.coe_insert,
          Finset.coe_singleton, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
          Set.mem_insert_iff] at hT₁ hT₂
      rcases hT₁ with ⟨hT₁_in, hT₁_ne⟩ | (hT₁_eq | hT₁_eq)
      <;> rcases hT₂ with ⟨hT₂_in, hT₂_ne⟩ | (hT₂_eq | hT₂_eq)
      · exact P.pairwiseDisjoint hT₁_in hT₂_in hne
      · subst hT₂_eq; exact (P.pairwiseDisjoint hT₁_in hS hT₁_ne).mono_right hS₁_sub
      · subst hT₂_eq; exact (P.pairwiseDisjoint hT₁_in hS hT₁_ne).mono_right sdiff_subset
      · subst hT₁_eq; exact ((P.pairwiseDisjoint hT₂_in hS hT₂_ne).mono_right hS₁_sub).symm
      · subst hT₁_eq; subst hT₂_eq; exact absurd rfl hne
      · subst hT₁_eq; subst hT₂_eq; exact Set.disjoint_sdiff_right
      · subst hT₁_eq; exact ((P.pairwiseDisjoint hT₂_in hS hT₂_ne).mono_right sdiff_subset).symm
      · subst hT₁_eq; subst hT₂_eq; exact Set.disjoint_sdiff_right.symm
      · subst hT₁_eq; subst hT₂_eq; exact absurd rfl hne
    ae_covers := by
      filter_upwards [P.ae_covers] with x ⟨T, hT, hx⟩
      by_cases hTS : T = S
      · by_cases hx₁ : x ∈ S₁
        · exact ⟨S₁, Finset.mem_union_right _ (Finset.mem_insert_self _ _), hx₁⟩
        · exact ⟨S \ S₁, Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hTS ▸ hx, hx₁⟩
      · exact ⟨T, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hTS, hT⟩), hx⟩
  }
theorem MeasurablePartition.splitPart_refines (P : MeasurablePartition α μ)
    (S : Set α) (hS : S ∈ P.parts) (S₁ : Set α) (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ S) (hS₁_pos : μ S₁ ≠ 0) (hS₂_pos : μ (S \ S₁) ≠ 0) :
    Refines (MeasurablePartition.splitPart P S hS S₁ hS₁_meas hS₁_sub hS₁_pos hS₂_pos) P := by
  classical
  intro T hT
  simp only [splitPart, Finset.mem_union, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton] at hT
  rcases hT with ⟨_, hT_in⟩ | (rfl | rfl)
  · exact ⟨T, hT_in, Subset.refl T⟩
  · exact ⟨S, hS, hS₁_sub⟩
  · exact ⟨S, hS, sdiff_subset⟩
theorem MeasurablePartition.splitPart_card (P : MeasurablePartition α μ)
    (S : Set α) (hS : S ∈ P.parts) (S₁ : Set α) (hS₁_meas : MeasurableSet S₁)
    (hS₁_sub : S₁ ⊆ S) (hS₁_pos : μ S₁ ≠ 0) (hS₂_pos : μ (S \ S₁) ≠ 0) :
    (MeasurablePartition.splitPart P S hS S₁ hS₁_meas hS₁_sub hS₁_pos hS₂_pos).parts.card
      ≤ P.parts.card + 1 := by
  classical
  simp only [splitPart]
  calc ((P.parts.erase S) ∪ {S₁, S \ S₁}).card
      ≤ (P.parts.erase S).card + ({S₁, S \ S₁} : Finset (Set α)).card := Finset.card_union_le _ _
    _ ≤ (P.parts.card - 1) + 2 := by
        apply add_le_add
        · rw [Finset.card_erase_of_mem hS]
        · exact Finset.card_insert_le S₁ {S \ S₁}
    _ ≤ P.parts.card + 1 := by
        have h_pos : 1 ≤ P.parts.card := Finset.one_le_card.mpr ⟨S, hS⟩
        omega
noncomputable def MeasurablePartition.splitAllParts (P : MeasurablePartition α μ)
    (A : Set α) (hA : MeasurableSet A) : MeasurablePartition α μ := by
  classical
  let pieces (S : Set α) : Finset (Set α) := {S ∩ A, S \ A}
  exact {
    parts := P.parts.biUnion pieces
    measurable_parts := fun T hT => by
      simp only [pieces, Finset.mem_biUnion, Finset.mem_insert,
          Finset.mem_singleton] at hT
      obtain ⟨S, hS_mem, rfl | rfl⟩ := hT
      · exact (P.measurableSet_part hS_mem).inter hA
      · exact (P.measurableSet_part hS_mem).diff hA
    pairwiseDisjoint := fun T₁ hT₁ T₂ hT₂ hne => by
      simp only [pieces, Finset.coe_biUnion, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff,
          Finset.mem_coe] at hT₁ hT₂
      obtain ⟨S₁, hS₁_mem, rfl | rfl⟩ := hT₁
        <;> obtain ⟨S₂, hS₂_mem, rfl | rfl⟩ := hT₂
      · by_cases h : S₁ = S₂
        · subst h; exact absurd rfl hne
        · exact (P.pairwiseDisjoint hS₁_mem hS₂_mem h).mono
            Set.inter_subset_left Set.inter_subset_left
      · by_cases h : S₁ = S₂
        · subst h; exact disjoint_inf_sdiff
        · exact (P.pairwiseDisjoint hS₁_mem hS₂_mem h).mono
            Set.inter_subset_left Set.sdiff_subset
      · by_cases h : S₁ = S₂
        · subst h; exact disjoint_inf_sdiff.symm
        · exact (P.pairwiseDisjoint hS₁_mem hS₂_mem h).mono
            Set.sdiff_subset Set.inter_subset_left
      · by_cases h : S₁ = S₂
        · subst h; exact absurd rfl hne
        · exact (P.pairwiseDisjoint hS₁_mem hS₂_mem h).mono
            Set.sdiff_subset Set.sdiff_subset
    ae_covers := by
      filter_upwards [P.ae_covers] with x ⟨S, hS_mem, hx⟩
      by_cases hxA : x ∈ A
      · exact ⟨S ∩ A, Finset.mem_biUnion.mpr ⟨S, hS_mem,
          Finset.mem_insert_self _ _⟩, hx, hxA⟩
      · exact ⟨S \ A, Finset.mem_biUnion.mpr ⟨S, hS_mem,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, hx, hxA⟩
  }
omit [IsProbabilityMeasure μ] in
theorem MeasurablePartition.splitAllParts_refines (P : MeasurablePartition α μ)
    (A : Set α) (hA : MeasurableSet A) :
    Refines (MeasurablePartition.splitAllParts P A hA) P := by
  classical
  intro T hT
  simp only [splitAllParts, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton] at hT
  obtain ⟨S, hS_mem, rfl | rfl⟩ := hT
  · exact ⟨S, hS_mem, Set.inter_subset_left⟩
  · exact ⟨S, hS_mem, Set.sdiff_subset⟩
omit [IsProbabilityMeasure μ] in
theorem MeasurablePartition.splitAllParts_card (P : MeasurablePartition α μ)
    (A : Set α) (hA : MeasurableSet A) :
    (MeasurablePartition.splitAllParts P A hA).parts.card ≤ 2 * P.parts.card := by
  classical
  simp only [splitAllParts]
  calc (P.parts.biUnion fun S => ({S ∩ A, S \ A} : Finset (Set α))).card
      ≤ P.parts.sum (fun S => ({S ∩ A, S \ A} : Finset (Set α)).card) :=
        Finset.card_biUnion_le
    _ ≤ P.parts.sum (fun _ => 2) := by
        apply Finset.sum_le_sum
        intro S _
        exact Finset.card_insert_le _ _
    _ = 2 * P.parts.card := by simp [Finset.sum_const, mul_comm]
end Split
section Stepify
variable [IsProbabilityMeasure μ]
noncomputable def stepifyFun (P : MeasurablePartition α μ) (W : Graphon α μ) :
    α × α → ℝ :=
  fun p => ∑ S ∈ P.parts, ∑ T ∈ P.parts,
    (S ×ˢ T).indicator (fun _ => rectAverage W S T) p
omit [IsProbabilityMeasure μ] in
theorem stepifyFun_measurable (P : MeasurablePartition α μ) (W : Graphon α μ) :
    Measurable (stepifyFun P W) := by
  unfold stepifyFun
  apply Finset.measurable_sum
  intro S hS
  apply Finset.measurable_sum
  intro T hT
  exact measurable_const.indicator
    ((P.measurableSet_part hS).prod (P.measurableSet_part hT))
theorem stepifyFun_symm (P : MeasurablePartition α μ) (W : Graphon α μ)
    (p : α × α) :
    stepifyFun P W p.swap = stepifyFun P W p := by
  simp only [stepifyFun]
  have h_swap : ∀ (S T : Set α) (c : ℝ),
      (S ×ˢ T).indicator (fun _ => c) p.swap = (T ×ˢ S).indicator (fun _ => c) p := by
    intro S T c
    by_cases hp : p.swap ∈ S ×ˢ T
    · obtain ⟨h1, h2⟩ := Set.mem_prod.mp hp
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem (Set.mem_prod.mpr ⟨h2, h1⟩)]
    · rw [Set.indicator_of_notMem hp]
      symm
      apply Set.indicator_of_notMem
      intro h; apply hp
      obtain ⟨h1, h2⟩ := Set.mem_prod.mp h
      exact Set.mem_prod.mpr ⟨h2, h1⟩
  simp_rw [h_swap]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A hA
  apply Finset.sum_congr rfl
  intro B hB
  congr 1; ext _
  exact rectAverage_symm W B A (P.measurableSet_part hB) (P.measurableSet_part hA)
theorem stepifyFun_eq_rectAverage (P : MeasurablePartition α μ) (W : Graphon α μ)
    {p : α × α} {S : Set α} (hS : S ∈ P.parts) {T : Set α} (hT : T ∈ P.parts)
    (hp : p ∈ S ×ˢ T) : stepifyFun P W p = rectAverage W S T := by
  unfold stepifyFun
  rw [Finset.sum_eq_single_of_mem S hS, Finset.sum_eq_single_of_mem T hT]
  · exact Set.indicator_of_mem hp _
  · intro T' hT'_mem hT'_ne
    apply Set.indicator_of_notMem
    intro hp'
    obtain ⟨_, hp2⟩ := Set.mem_prod.mp hp
    obtain ⟨_, hp2'⟩ := Set.mem_prod.mp hp'
    have h_disj := P.pairwiseDisjoint (Finset.mem_coe.mpr hT) (Finset.mem_coe.mpr hT'_mem) hT'_ne.symm
    exact Set.disjoint_left.mp h_disj hp2 hp2'
  · intro S' hS'_mem hS'_ne
    apply Finset.sum_eq_zero
    intro T' _
    apply Set.indicator_of_notMem
    intro hp'
    obtain ⟨hp1, _⟩ := Set.mem_prod.mp hp
    obtain ⟨hp1', _⟩ := Set.mem_prod.mp hp'
    have h_disj := P.pairwiseDisjoint (Finset.mem_coe.mpr hS) (Finset.mem_coe.mpr hS'_mem) hS'_ne.symm
    exact Set.disjoint_left.mp h_disj hp1 hp1'
theorem stepifyFun_mem_Icc_ae (P : MeasurablePartition α μ) (W : Graphon α μ) :
    ∀ᵐ p ∂(μ.prod μ), stepifyFun P W p ∈ Set.Icc 0 1 := by
  have h_covers := P.ae_covers
  have h_fst : ∀ᵐ p ∂(μ.prod μ), ∃ S ∈ P.parts, p.1 ∈ S :=
    QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst) h_covers
  have h_snd : ∀ᵐ p ∂(μ.prod μ), ∃ T ∈ P.parts, p.2 ∈ T :=
    QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd) h_covers
  filter_upwards [h_fst, h_snd] with p ⟨S, hS, hpS⟩ ⟨T, hT, hpT⟩
  rw [stepifyFun_eq_rectAverage P W hS hT (Set.mem_prod.mpr ⟨hpS, hpT⟩)]
  exact rectAverage_mem_Icc W S T (P.measurableSet_part hS) (P.measurableSet_part hT)
noncomputable def stepify (P : MeasurablePartition α μ) (W : Graphon α μ) :
    Graphon α μ where
  toSymmKernel := {
    toAEEqFun := AEEqFun.mk (stepifyFun P W)
        (stepifyFun_measurable P W).aestronglyMeasurable
    symm' := by
      have h_coeFn : ∀ᵐ p ∂(μ.prod μ),
          (AEEqFun.mk (stepifyFun P W)
            (stepifyFun_measurable P W).aestronglyMeasurable : (α × α) →ₘ[μ.prod μ] ℝ) p =
          stepifyFun P W p :=
        AEEqFun.coeFn_mk _ _
      have h_coeFn_swap := ae_prod_swap h_coeFn
      filter_upwards [h_coeFn, h_coeFn_swap] with p hp hp_swap
      rw [hp_swap, hp]
      exact stepifyFun_symm P W p
  }
  ae_mem_Icc := by
    have h_coeFn : ∀ᵐ p ∂(μ.prod μ),
        (AEEqFun.mk (stepifyFun P W)
          (stepifyFun_measurable P W).aestronglyMeasurable : (α × α) →ₘ[μ.prod μ] ℝ) p =
        stepifyFun P W p :=
      AEEqFun.coeFn_mk _ _
    filter_upwards [h_coeFn, stepifyFun_mem_Icc_ae P W] with p hp h_Icc
    rw [hp]; exact h_Icc
theorem stepify_ae (P : MeasurablePartition α μ) (W : Graphon α μ) :
    ∀ᵐ p ∂(μ.prod μ), (stepify P W).toAEEqFun p = stepifyFun P W p :=
  AEEqFun.coeFn_mk _ _
end Stepify
end Graphon
end
-- Regularity
section
open MeasureTheory Set Filter Finset
open scoped ENNReal
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
namespace Graphon
section Energy
variable [IsProbabilityMeasure μ]
noncomputable def energy (W : Graphon α μ) (P : MeasurablePartition α μ) : ℝ :=
  P.parts.sum fun S =>
    P.parts.sum fun T =>
      (μ S).toReal * (μ T).toReal * (rectAverage W S T) ^ 2
theorem energy_nonneg (W : Graphon α μ) (P : MeasurablePartition α μ) :
    0 ≤ energy W P := by
  unfold energy
  apply Finset.sum_nonneg
  intro S _
  apply Finset.sum_nonneg
  intro T _
  apply mul_nonneg
  apply mul_nonneg
  · exact ENNReal.toReal_nonneg
  · exact ENNReal.toReal_nonneg
  · exact sq_nonneg _
theorem energy_le_one (W : Graphon α μ) (P : MeasurablePartition α μ) :
    energy W P ≤ 1 := by
  unfold energy
  calc P.parts.sum (fun S => P.parts.sum fun T =>
        (μ S).toReal * (μ T).toReal * (rectAverage W S T) ^ 2)
      ≤ P.parts.sum (fun S => P.parts.sum fun T =>
        (μ S).toReal * (μ T).toReal * 1) := by
          apply Finset.sum_le_sum
          intro S hS
          apply Finset.sum_le_sum
          intro T hT
          apply mul_le_mul_of_nonneg_left
          ·
            have h := rectAverage_mem_Icc W S T (P.measurable_parts S hS) (P.measurable_parts T hT)
            calc (rectAverage W S T) ^ 2
                ≤ 1 ^ 2 := by
                    apply sq_le_sq'
                    · linarith [h.1]
                    · exact h.2
              _ = 1 := one_pow 2
          · apply mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    _ = P.parts.sum (fun S => P.parts.sum fun T =>
        (μ S).toReal * (μ T).toReal) := by simp only [mul_one]
    _ = (P.parts.sum fun S => (μ S).toReal) * (P.parts.sum fun T => (μ T).toReal) := by
          rw [Finset.sum_mul_sum]
    _ ≤ 1 * 1 := by
          apply mul_le_mul
          · exact MeasurablePartition.sum_measure_parts_le_one P
          · exact MeasurablePartition.sum_measure_parts_le_one P
          · apply Finset.sum_nonneg; intro _ _; exact ENNReal.toReal_nonneg
          · norm_num
    _ = 1 := one_mul 1
section TAverage
variable [IsProbabilityMeasure μ]
noncomputable def tAverage (W : Graphon α μ) (T : Set α) (x : α) : ℝ :=
  if hT : μ T = 0 then 0
  else (μ T).toReal⁻¹ * ∫ y in T, W.toAEEqFun (x, y) ∂μ
theorem tAverage_measurable (W : Graphon α μ) (T : Set α) (hT : MeasurableSet T) :
    Measurable (tAverage W T) := by
  unfold tAverage
  by_cases h : μ T = 0
  · simp only [h, dif_pos, measurable_const]
  · simp only [h, dif_neg, not_false_eq_true]
    apply Measurable.const_mul
    have h_int : StronglyMeasurable fun x => ∫ y in T, W.toAEEqFun (x, y) ∂μ := by
      have h1 : StronglyMeasurable fun x => ∫ y, W.toAEEqFun (x, y) ∂(μ.restrict T) :=
        StronglyMeasurable.integral_prod_right W.toAEEqFun.stronglyMeasurable
      exact h1
    exact h_int.measurable
theorem tAverage_ae_mem_Icc (W : Graphon α μ) (T : Set α) (hT : MeasurableSet T) :
    ∀ᵐ x ∂μ, tAverage W T x ∈ Set.Icc 0 1 := by
  have h_ae_ae := Measure.ae_ae_of_ae_prod W.ae_mem_Icc
  have h_meas_ae := AEStronglyMeasurable.prodMk_left W.toAEEqFun.aestronglyMeasurable
  filter_upwards [h_ae_ae, h_meas_ae] with x hx hx_meas
  unfold tAverage
  by_cases h : μ T = 0
  · simp only [h, dif_pos, Set.mem_Icc, le_refl, zero_le_one, and_self]
  · simp only [h, dif_neg, not_false_eq_true, Set.mem_Icc]
    have hT_pos : 0 < (μ T).toReal := ENNReal.toReal_pos h (measure_lt_top μ T).ne
    have hx_lower : ∀ᵐ y ∂μ, 0 ≤ W.toAEEqFun (x, y) := by
      filter_upwards [hx] with y hy; exact hy.1
    have hx_upper : ∀ᵐ y ∂μ, W.toAEEqFun (x, y) ≤ 1 := by
      filter_upwards [hx] with y hy; exact hy.2
    constructor
    ·
      apply mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      exact setIntegral_nonneg_of_ae hx_lower
    ·
      rw [inv_mul_le_iff₀ hT_pos, mul_one]
      have h_int_W : IntegrableOn (fun y => W.toAEEqFun (x, y)) T μ := by
        apply Measure.integrableOn_of_bounded (M := 1) (measure_lt_top μ T).ne
        · exact hx_meas
        · filter_upwards [ae_restrict_of_ae hx] with y hy
          simp only [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      calc ∫ y in T, W.toAEEqFun (x, y) ∂μ
          ≤ ∫ y in T, (1 : ℝ) ∂μ := by
            apply setIntegral_mono_ae_restrict h_int_W integrableOn_const
            filter_upwards [ae_restrict_of_ae hx_upper] with y hy; exact hy
        _ = (μ T).toReal := by rw [setIntegral_const]; simp [Measure.real]
theorem tAverage_integral_eq_rectAverage (W : Graphon α μ) (S T : Set α)
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hμS : μ S ≠ 0) (hμT : μ T ≠ 0) :
    (μ S).toReal⁻¹ * ∫ x in S, tAverage W T x ∂μ = rectAverage W S T := by
  unfold tAverage
  simp only [hμT, dif_neg, not_false_eq_true]
  unfold rectAverage
  simp only [hμS, hμT, dif_neg, not_false_eq_true]
  have h_int : IntegrableOn (fun p => W.toAEEqFun p) (S ×ˢ T) (μ.prod μ) := by
    apply Measure.integrableOn_of_bounded (M := 1)
    · rw [Measure.prod_prod S T]
      exact (ENNReal.mul_lt_top (measure_lt_top μ S) (measure_lt_top μ T)).ne
    · exact W.toAEEqFun.aestronglyMeasurable
    · filter_upwards [ae_restrict_of_ae W.ae_mem_Icc] with p hp
      simp only [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have h_fubini := setIntegral_prod (f := fun p => W.toAEEqFun p) h_int
  rw [h_fubini]
  have h_pull : ∫ x in S, (μ T).toReal⁻¹ * ∫ y in T, W.toAEEqFun (x, y) ∂μ ∂μ =
      (μ T).toReal⁻¹ * ∫ x in S, ∫ y in T, W.toAEEqFun (x, y) ∂μ ∂μ := by
    rw [← integral_const_mul]
  rw [h_pull]
  ring
lemma weighted_sq_diff (a b c1 c2 : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let c := (a * c1 + b * c2) / (a + b)
    a * c1 ^ 2 + b * c2 ^ 2 - (a + b) * c ^ 2 = (a * b / (a + b)) * (c1 - c2) ^ 2 := by
  intro c
  have hab : a + b ≠ 0 := by linarith
  have hab_pos : 0 < a + b := by linarith
  have hc : c = (a * c1 + b * c2) / (a + b) := rfl
  have h_lhs : a * c1 ^ 2 + b * c2 ^ 2 - (a + b) * c ^ 2 =
      (a * c1 ^ 2 + b * c2 ^ 2) * (a + b) / (a + b) - (a * c1 + b * c2) ^ 2 / (a + b) := by
    rw [hc]; field_simp [hab]
  have h_rhs : (a * b / (a + b)) * (c1 - c2) ^ 2 = a * b * (c1 - c2) ^ 2 / (a + b) := by
    field_simp [hab]
  rw [h_lhs, h_rhs]
  ring
lemma sq_setIntegral_le_measure_mul_setIntegral_sq [IsProbabilityMeasure μ]
    (f : α → ℝ) (T : Set α) (hf_int : IntegrableOn f T μ)
    (hf_sq_int : IntegrableOn (fun x => (f x) ^ 2) T μ) :
    (∫ x in T, f x ∂μ) ^ 2 ≤ (μ T).toReal * ∫ x in T, (f x) ^ 2 ∂μ := by
  by_cases hμT : μ T = 0
  · rw [Measure.restrict_eq_zero.mpr hμT]
    simp [hμT, ENNReal.toReal_zero]
  have hμT_top : μ T ≠ ⊤ := (measure_lt_top μ T).ne
  have hμT_pos : (0 : ℝ) < (μ T).toReal := ENNReal.toReal_pos hμT hμT_top
  have hconv : ConvexOn ℝ univ (fun x : ℝ => x ^ 2) :=
    (Even.strictConvexOn_pow (by norm_num : Even 2) (by norm_num : (2 : ℕ) ≠ 0)).convexOn
  have hcont : ContinuousOn (fun x : ℝ => x ^ 2) univ := continuous_pow 2 |>.continuousOn
  have h_mem : ∀ᵐ x ∂μ.restrict T, f x ∈ (univ : Set ℝ) := by
    filter_upwards with x; exact mem_univ _
  have h_jensen := ConvexOn.map_set_average_le hconv hcont isClosed_univ hμT hμT_top
    h_mem hf_int hf_sq_int
  rw [setAverage_eq, setAverage_eq] at h_jensen
  simp only [smul_eq_mul, Measure.real] at h_jensen
  have h_key : (μ T).toReal⁻¹ ^ 2 * (∫ x in T, f x ∂μ) ^ 2 ≤
               (μ T).toReal⁻¹ * ∫ x in T, f x ^ 2 ∂μ := by
    have h1 : ((μ T).toReal⁻¹ * ∫ x in T, f x ∂μ) ^ 2 =
              (μ T).toReal⁻¹ ^ 2 * (∫ x in T, f x ∂μ) ^ 2 := by ring
    rw [← h1]
    exact h_jensen
  have hμT_inv_sq : (μ T).toReal⁻¹ ^ 2 = ((μ T).toReal ^ 2)⁻¹ := by rw [inv_pow]
  calc (∫ x in T, f x ∂μ) ^ 2
      = (μ T).toReal ^ 2 * ((μ T).toReal⁻¹ ^ 2 * (∫ x in T, f x ∂μ) ^ 2) := by
        rw [hμT_inv_sq]; field_simp
    _ ≤ (μ T).toReal ^ 2 * ((μ T).toReal⁻¹ * ∫ x in T, f x ^ 2 ∂μ) := by
        apply mul_le_mul_of_nonneg_left h_key (sq_nonneg _)
    _ = (μ T).toReal * ∫ x in T, f x ^ 2 ∂μ := by field_simp
lemma tAverage_sub_sq_le_avg_sq [IsProbabilityMeasure μ]
    (W : Graphon α μ) (T : Set α) (c : ℝ) (hμT : μ T ≠ 0) (x : α)
    (hW_int : IntegrableOn (fun y => W.toAEEqFun (x, y)) T μ)
    (hx_int : IntegrableOn (fun y => W.toAEEqFun (x, y) - c) T μ)
    (hx_sq_int : IntegrableOn (fun y => (W.toAEEqFun (x, y) - c) ^ 2) T μ) :
    (tAverage W T x - c) ^ 2 ≤
      (μ T).toReal⁻¹ * ∫ y in T, (W.toAEEqFun (x, y) - c) ^ 2 ∂μ := by
  unfold tAverage
  simp only [hμT, dif_neg, not_false_eq_true]
  have hμT_top : μ T ≠ ⊤ := (measure_lt_top μ T).ne
  have hμT_pos : (0 : ℝ) < (μ T).toReal := ENNReal.toReal_pos hμT hμT_top
  set f := fun y => W.toAEEqFun (x, y) - c with hf_def
  have hc_int : IntegrableOn (fun _ : α => c) T μ := integrableOn_const (hs := hμT_top)
  have h_lin : (μ T).toReal⁻¹ * ∫ y in T, W.toAEEqFun (x, y) ∂μ - c =
               (μ T).toReal⁻¹ * ∫ y in T, f y ∂μ := by
    rw [integral_sub hW_int hc_int]
    rw [setIntegral_const]
    simp only [Measure.real, smul_eq_mul]
    field_simp
  rw [h_lin]
  have h_cs : (∫ y in T, f y ∂μ) ^ 2 ≤ (μ T).toReal * ∫ y in T, (f y) ^ 2 ∂μ :=
    sq_setIntegral_le_measure_mul_setIntegral_sq f T hx_int hx_sq_int
  calc ((μ T).toReal⁻¹ * ∫ y in T, f y ∂μ) ^ 2
      = (μ T).toReal⁻¹ ^ 2 * (∫ y in T, f y ∂μ) ^ 2 := by ring
    _ ≤ (μ T).toReal⁻¹ ^ 2 * ((μ T).toReal * ∫ y in T, (f y) ^ 2 ∂μ) := by
        apply mul_le_mul_of_nonneg_left h_cs (sq_nonneg _)
    _ = (μ T).toReal⁻¹ * ∫ y in T, (f y) ^ 2 ∂μ := by rw [inv_pow]; field_simp
theorem tAverage_sq_le_defect_div (W : Graphon α μ) (S T : Set α)
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hμS : μ S ≠ 0) (hμT : μ T ≠ 0) :
    ∫ x in S, (tAverage W T x - rectAverage W S T) ^ 2 ∂μ ≤
      (μ T).toReal⁻¹ * ∫ p in S ×ˢ T, (W.toAEEqFun p - rectAverage W S T) ^ 2 ∂(μ.prod μ) := by
  set c := rectAverage W S T with hc_def
  have hμT_top : μ T ≠ ⊤ := (measure_lt_top μ T).ne
  have hμT_pos : (0 : ℝ) < (μ T).toReal := ENNReal.toReal_pos hμT hμT_top
  set f : α × α → ℝ := fun p => (W.toAEEqFun p - c) ^ 2 with hf_def
  have h_int_prod : IntegrableOn f (S ×ˢ T) (μ.prod μ) := by
    apply Measure.integrableOn_of_bounded (M := 4)
    · rw [Measure.prod_prod S T]
      exact (ENNReal.mul_lt_top (measure_lt_top μ S) (measure_lt_top μ T)).ne
    · exact (continuous_pow 2).comp_aestronglyMeasurable
        (W.toAEEqFun.aestronglyMeasurable.sub aestronglyMeasurable_const)
    · filter_upwards [ae_restrict_of_ae W.ae_mem_Icc] with ⟨x, y⟩ hW
      simp only [hf_def, Real.norm_eq_abs]
      have hc_bnd : c ∈ Icc (0 : ℝ) 1 := rectAverage_mem_Icc W S T hS hT
      have h1 : |W.toAEEqFun (x, y) - c| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [hW.1, hW.2, hc_bnd.1, hc_bnd.2]
      have h2 : (W.toAEEqFun (x, y) - c) ^ 2 ≤ 4 := by
        obtain ⟨h1a, h1b⟩ := abs_le.mp h1
        have := sq_le_sq' h1a h1b
        linarith [sq_nonneg (W.toAEEqFun (x, y) - c)]
      rw [abs_of_nonneg (sq_nonneg _)]
      exact h2
  have h_fubini := setIntegral_prod f h_int_prod
  rw [h_fubini, ← integral_const_mul]
  apply setIntegral_mono_ae_restrict
  · apply Measure.integrableOn_of_bounded (M := 4)
    · exact (measure_lt_top μ S).ne
    · exact (continuous_pow 2).comp_aestronglyMeasurable
        ((tAverage_measurable W T hT).aestronglyMeasurable.sub aestronglyMeasurable_const)
    · filter_upwards [ae_restrict_of_ae (tAverage_ae_mem_Icc W T hT)] with x hx
      simp only [Real.norm_eq_abs]
      have hc_bnd : c ∈ Icc (0 : ℝ) 1 := rectAverage_mem_Icc W S T hS hT
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 : |tAverage W T x - c| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hc_bnd.1, hc_bnd.2]
      calc (tAverage W T x - c) ^ 2 ≤ |tAverage W T x - c| ^ 2 := sq_le_sq' (neg_abs_le _) (le_abs_self _)
        _ ≤ 2 ^ 2 := sq_le_sq' (by linarith [abs_nonneg (tAverage W T x - c)]) h1
        _ = 4 := by norm_num
  ·
    have h_prod_eq : (μ.prod μ).restrict (S ×ˢ T) = (μ.restrict S).prod (μ.restrict T) :=
      (Measure.prod_restrict S T).symm
    have h_int_full : Integrable f ((μ.restrict S).prod (μ.restrict T)) := by
      rw [← h_prod_eq]; exact h_int_prod
    have h_inner_int : Integrable (fun x => ∫ y, f (x, y) ∂μ.restrict T) (μ.restrict S) :=
      h_int_full.integral_prod_left
    exact h_inner_int.const_mul _
  ·
    have h_prod_eq : (μ.prod μ).restrict (S ×ˢ T) = (μ.restrict S).prod (μ.restrict T) :=
      (Measure.prod_restrict S T).symm
    have h_int_full : Integrable f ((μ.restrict S).prod (μ.restrict T)) := by
      rw [← h_prod_eq]; exact h_int_prod
    have h_slice_ae : ∀ᵐ x ∂(μ.restrict S), Integrable (fun y => f (x, y)) (μ.restrict T) :=
      h_int_full.prod_right_ae
    have h_W_int_prod : IntegrableOn (fun p => W.toAEEqFun p) (S ×ˢ T) (μ.prod μ) :=
      (SymmKernel.graphon_integrable W).integrableOn
    have h_W_full : Integrable (fun p => W.toAEEqFun p) ((μ.restrict S).prod (μ.restrict T)) := by
      rw [← h_prod_eq]; exact h_W_int_prod
    have h_W_slice_ae : ∀ᵐ x ∂(μ.restrict S), Integrable (fun y => W.toAEEqFun (x, y)) (μ.restrict T) :=
      h_W_full.prod_right_ae
    filter_upwards [h_slice_ae, h_W_slice_ae] with x h_f_int h_W_int
    have h_W_intOn : IntegrableOn (fun y => W.toAEEqFun (x, y)) T μ := h_W_int
    have h_f_intOn : IntegrableOn (fun y => f (x, y)) T μ := h_f_int
    have h_diff_intOn : IntegrableOn (fun y => W.toAEEqFun (x, y) - c) T μ :=
      h_W_intOn.sub (integrableOn_const (measure_lt_top μ T).ne)
    exact tAverage_sub_sq_le_avg_sq W T c hμT x h_W_intOn h_diff_intOn h_f_intOn
theorem ae_setIntegral_sub_tAverage_eq_zero (W : Graphon α μ) (T : Set α)
    (_hT : MeasurableSet T) (hμT : μ T ≠ 0) :
    ∀ᵐ x ∂μ, ∫ y in T, (W.toAEEqFun (x, y) - tAverage W T x) ∂μ = 0 := by
  have h_W_int_prod : Integrable (fun p => W.toAEEqFun p) (μ.prod μ) :=
    SymmKernel.graphon_integrable W
  have h_W_slice_ae : ∀ᵐ x ∂μ, Integrable (fun y => W.toAEEqFun (x, y)) μ :=
    h_W_int_prod.prod_right_ae
  filter_upwards [h_W_slice_ae] with x hW_int
  have hμT_top : μ T ≠ ⊤ := (measure_lt_top μ T).ne
  have hμT_pos : (0 : ℝ) < (μ T).toReal := ENNReal.toReal_pos hμT hμT_top
  have hW_intOn : IntegrableOn (fun y => W.toAEEqFun (x, y)) T μ := hW_int.integrableOn
  have hc_int : IntegrableOn (fun _ : α => tAverage W T x) T μ := integrableOn_const hμT_top
  rw [integral_sub hW_intOn hc_int, setIntegral_const]
  simp only [Measure.real, smul_eq_mul]
  unfold tAverage
  simp only [hμT, dif_neg, not_false_eq_true]
  have hne : (μ T).toReal ≠ 0 := ne_of_gt hμT_pos
  rw [mul_inv_cancel_left₀ hne, sub_self]
lemma setIntegral_sq_eq_variance_plus_mean_sq {f : α → ℝ} {m c : ℝ} (T : Set α)
    (hT : MeasurableSet T) (hμT_top : μ T ≠ ⊤)
    (hf_int : IntegrableOn f T μ)
    (hfsq_int : IntegrableOn (fun y => (f y - m) ^ 2) T μ)
    (hfsq_c_int : IntegrableOn (fun y => (f y - c) ^ 2) T μ)
    (h_cross : ∫ y in T, (f y - m) ∂μ = 0) :
    ∫ y in T, (f y - c) ^ 2 ∂μ =
      ∫ y in T, (f y - m) ^ 2 ∂μ + (μ T).toReal * (m - c) ^ 2 := by
  have hm_int : IntegrableOn (fun _ => m) T μ := integrableOn_const hμT_top
  have hdiff_m_int : IntegrableOn (fun y => f y - m) T μ := hf_int.sub hm_int
  have hcross_int : IntegrableOn (fun y => 2 * (f y - m) * (m - c)) T μ := by
    have h1 : IntegrableOn (fun y => 2 * (f y - m)) T μ := hdiff_m_int.const_mul 2
    exact h1.mul_const (m - c)
  have hconst_int : IntegrableOn (fun _ => (m - c) ^ 2) T μ := integrableOn_const hμT_top
  have h_expand : ∀ y, (f y - c) ^ 2 = (f y - m) ^ 2 + 2 * (f y - m) * (m - c) + (m - c) ^ 2 :=
    fun y => by ring
  have h1 : ∫ y in T, (f y - c) ^ 2 ∂μ =
      ∫ y in T, ((f y - m) ^ 2 + 2 * (f y - m) * (m - c) + (m - c) ^ 2) ∂μ :=
    setIntegral_congr_ae hT (ae_of_all μ (fun y _ => h_expand y))
  have h2 : ∫ y in T, ((f y - m) ^ 2 + 2 * (f y - m) * (m - c) + (m - c) ^ 2) ∂μ =
      ∫ y in T, (f y - m) ^ 2 ∂μ + ∫ y in T, 2 * (f y - m) * (m - c) ∂μ +
      ∫ y in T, (m - c) ^ 2 ∂μ := by
    have eq1 : ∫ y in T, ((f y - m) ^ 2 + 2 * (f y - m) * (m - c) + (m - c) ^ 2) ∂μ =
        ∫ y in T, ((f y - m) ^ 2 + 2 * (f y - m) * (m - c)) + (m - c) ^ 2 ∂μ :=
      setIntegral_congr_ae hT (ae_of_all μ (fun y _ => by ring))
    have eq2 : ∫ y in T, ((f y - m) ^ 2 + 2 * (f y - m) * (m - c)) + (m - c) ^ 2 ∂μ =
        ∫ y in T, ((f y - m) ^ 2 + 2 * (f y - m) * (m - c)) ∂μ + ∫ y in T, (m - c) ^ 2 ∂μ :=
      integral_add (hfsq_int.add hcross_int) hconst_int
    have eq3 : ∫ y in T, ((f y - m) ^ 2 + 2 * (f y - m) * (m - c)) ∂μ =
        ∫ y in T, (f y - m) ^ 2 ∂μ + ∫ y in T, 2 * (f y - m) * (m - c) ∂μ :=
      integral_add hfsq_int hcross_int
    linarith [eq1, eq2, eq3]
  have h3 : ∫ y in T, 2 * (f y - m) * (m - c) ∂μ = 2 * (m - c) * ∫ y in T, (f y - m) ∂μ := by
    calc ∫ y in T, 2 * (f y - m) * (m - c) ∂μ
        = ∫ y in T, (2 * (m - c)) * (f y - m) ∂μ :=
          setIntegral_congr_ae hT (ae_of_all μ (fun y _ => by ring))
      _ = (2 * (m - c)) * ∫ y in T, (f y - m) ∂μ := integral_const_mul _ _
      _ = 2 * (m - c) * ∫ y in T, (f y - m) ∂μ := by ring
  have h4 : 2 * (m - c) * ∫ y in T, (f y - m) ∂μ = 0 := by rw [h_cross]; ring
  have h5 : ∫ y in T, (m - c) ^ 2 ∂μ = (μ T).toReal * (m - c) ^ 2 := by
    rw [setIntegral_const]
    simp only [smul_eq_mul, Measure.real]
  calc ∫ y in T, (f y - c) ^ 2 ∂μ
      = ∫ y in T, ((f y - m) ^ 2 + 2 * (f y - m) * (m - c) + (m - c) ^ 2) ∂μ := h1
    _ = ∫ y in T, (f y - m) ^ 2 ∂μ + ∫ y in T, 2 * (f y - m) * (m - c) ∂μ +
        ∫ y in T, (m - c) ^ 2 ∂μ := h2
    _ = ∫ y in T, (f y - m) ^ 2 ∂μ + 2 * (m - c) * ∫ y in T, (f y - m) ∂μ +
        ∫ y in T, (m - c) ^ 2 ∂μ := by rw [h3]
    _ = ∫ y in T, (f y - m) ^ 2 ∂μ + 0 + ∫ y in T, (m - c) ^ 2 ∂μ := by rw [h4]
    _ = ∫ y in T, (f y - m) ^ 2 ∂μ + (μ T).toReal * (m - c) ^ 2 := by rw [h5]; ring
theorem defect_eq_within_plus_between (W : Graphon α μ) (S T : Set α)
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hμS : μ S ≠ 0) (hμT : μ T ≠ 0) :
    ∫ p in S ×ˢ T, (W.toAEEqFun p - rectAverage W S T) ^ 2 ∂(μ.prod μ) =
      ∫ x in S, (∫ y in T, (W.toAEEqFun (x, y) - tAverage W T x) ^ 2 ∂μ) ∂μ +
      (μ T).toReal * ∫ x in S, (tAverage W T x - rectAverage W S T) ^ 2 ∂μ := by
  set c := rectAverage W S T with hc_def
  set W_T := tAverage W T with hW_T_def
  have hμT_top : μ T ≠ ⊤ := (measure_lt_top μ T).ne
  have hμS_top : μ S ≠ ⊤ := (measure_lt_top μ S).ne
  have hμT_pos : (0 : ℝ) < (μ T).toReal := ENNReal.toReal_pos hμT hμT_top
  have h_int_prod : IntegrableOn (fun p => (W.toAEEqFun p - c) ^ 2) (S ×ˢ T) (μ.prod μ) := by
    apply Measure.integrableOn_of_bounded (M := 4)
    · rw [Measure.prod_prod S T]
      exact (ENNReal.mul_lt_top (measure_lt_top μ S) (measure_lt_top μ T)).ne
    · exact (continuous_pow 2).comp_aestronglyMeasurable
        (W.toAEEqFun.aestronglyMeasurable.sub aestronglyMeasurable_const)
    · filter_upwards [ae_restrict_of_ae W.ae_mem_Icc] with ⟨x, y⟩ hW
      simp only [Real.norm_eq_abs]
      have hc_bnd : c ∈ Icc (0 : ℝ) 1 := rectAverage_mem_Icc W S T hS hT
      have h1 : |W.toAEEqFun (x, y) - c| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [hW.1, hW.2, hc_bnd.1, hc_bnd.2]
      have h2 : (W.toAEEqFun (x, y) - c) ^ 2 ≤ 4 := by
        obtain ⟨h1a, h1b⟩ := abs_le.mp h1
        have := sq_le_sq' h1a h1b
        linarith [sq_nonneg (W.toAEEqFun (x, y) - c)]
      rw [abs_of_nonneg (sq_nonneg _)]
      exact h2
  have h_fubini := setIntegral_prod (f := fun p => (W.toAEEqFun p - c) ^ 2) h_int_prod
  rw [h_fubini]
  have h_prod_eq : (μ.prod μ).restrict (S ×ˢ T) = (μ.restrict S).prod (μ.restrict T) :=
    (Measure.prod_restrict S T).symm
  have h_int_full : Integrable (fun p => (W.toAEEqFun p - c) ^ 2) ((μ.restrict S).prod (μ.restrict T)) := by
    rw [← h_prod_eq]; exact h_int_prod
  have h_slice_ae : ∀ᵐ x ∂(μ.restrict S),
      Integrable (fun y => (W.toAEEqFun (x, y) - c) ^ 2) (μ.restrict T) :=
    h_int_full.prod_right_ae
  have h_W_int_prod : Integrable (fun p => W.toAEEqFun p) (μ.prod μ) :=
    SymmKernel.graphon_integrable W
  have h_W_full : Integrable (fun p => W.toAEEqFun p) ((μ.restrict S).prod (μ.restrict T)) := by
    rw [← h_prod_eq]; exact h_W_int_prod.integrableOn
  have h_W_slice_ae : ∀ᵐ x ∂(μ.restrict S),
      Integrable (fun y => W.toAEEqFun (x, y)) (μ.restrict T) :=
    h_W_full.prod_right_ae
  have h_cross_zero := ae_setIntegral_sub_tAverage_eq_zero W T hT hμT
  have sq_bound : ∀ a b : ℝ, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → (a - b) ^ 2 ≤ 4 :=
    fun a b ha hb => by
      have h1 : |a - b| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
      obtain ⟨h1a, h1b⟩ := abs_le.mp h1
      have := sq_le_sq' h1a h1b
      linarith [sq_nonneg (a - b)]
  have h_W_ae_ae := Measure.ae_ae_of_ae_prod W.ae_mem_Icc
  have h_within_int_ae : ∀ᵐ x ∂μ, IntegrableOn (fun y => (W.toAEEqFun (x, y) - W_T x) ^ 2) T μ := by
    filter_upwards [tAverage_ae_mem_Icc W T hT, h_W_ae_ae] with x hWT hW_ae
    apply Measure.integrableOn_of_bounded (M := 4) hμT_top
    · exact (continuous_pow 2).comp_aestronglyMeasurable
        ((W.toAEEqFun.measurable.comp measurable_prodMk_left).aestronglyMeasurable.sub
          aestronglyMeasurable_const)
    · filter_upwards [ae_restrict_of_ae hW_ae] with y hW_y
      simp only [Real.norm_eq_abs]
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_bound _ _ hW_y hWT
  have h_W_int_T_ae : ∀ᵐ x ∂μ, IntegrableOn (fun y => W.toAEEqFun (x, y)) T μ := by
    filter_upwards [h_W_ae_ae] with x hW_ae
    apply Measure.integrableOn_of_bounded (M := 1) hμT_top
    · exact (W.toAEEqFun.measurable.comp measurable_prodMk_left).aestronglyMeasurable
    · filter_upwards [ae_restrict_of_ae hW_ae] with y hW_y
      simp only [Real.norm_eq_abs]
      rw [abs_le]; constructor <;> linarith [hW_y.1, hW_y.2]
  have h_c_int_T_ae : ∀ᵐ x ∂μ, IntegrableOn (fun y => (W.toAEEqFun (x, y) - c) ^ 2) T μ := by
    filter_upwards [h_W_ae_ae] with x hW_ae
    apply Measure.integrableOn_of_bounded (M := 4) hμT_top
    · exact (continuous_pow 2).comp_aestronglyMeasurable
        ((W.toAEEqFun.measurable.comp measurable_prodMk_left).aestronglyMeasurable.sub
          aestronglyMeasurable_const)
    · filter_upwards [ae_restrict_of_ae hW_ae] with y hW_y
      simp only [Real.norm_eq_abs]
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_bound _ _ hW_y (rectAverage_mem_Icc W S T hS hT)
  have h_cross_ae : ∀ᵐ x ∂μ, ∫ y in T, (W.toAEEqFun (x, y) - W_T x) ∂μ = 0 := h_cross_zero
  have h_decomp_ae : ∀ᵐ x ∂μ, x ∈ S →
      ∫ y in T, (W.toAEEqFun (x, y) - c) ^ 2 ∂μ =
        ∫ y in T, (W.toAEEqFun (x, y) - W_T x) ^ 2 ∂μ + (μ T).toReal * (W_T x - c) ^ 2 := by
    filter_upwards [h_within_int_ae, h_W_int_T_ae, h_c_int_T_ae, h_cross_ae]
      with x hW_sq_int hW_int hc_int h_cross _
    exact setIntegral_sq_eq_variance_plus_mean_sq T hT hμT_top hW_int hW_sq_int hc_int h_cross
  rw [setIntegral_congr_ae hS h_decomp_ae]
  have h_within_outer_int : IntegrableOn
      (fun x => ∫ y in T, (W.toAEEqFun (x, y) - W_T x) ^ 2 ∂μ) S μ := by
    apply Measure.integrableOn_of_bounded (M := 4 * (μ T).toReal) hμS_top
    ·
      apply StronglyMeasurable.aestronglyMeasurable
      apply StronglyMeasurable.integral_prod_right
      apply (continuous_pow 2).stronglyMeasurable.comp_measurable
      exact W.toAEEqFun.measurable.sub ((tAverage_measurable W T hT).comp measurable_fst)
    ·
      filter_upwards [ae_restrict_of_ae (tAverage_ae_mem_Icc W T hT),
                      ae_restrict_of_ae (Measure.ae_ae_of_ae_prod W.ae_mem_Icc)]
        with x hWT hW_ae
      simp only [Real.norm_eq_abs]
      rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      calc ∫ y in T, (W.toAEEqFun (x, y) - W_T x) ^ 2 ∂μ
          ≤ ∫ _ in T, (4 : ℝ) ∂μ := by
            apply setIntegral_mono_ae_restrict
            ·
              apply Measure.integrableOn_of_bounded (M := 4) hμT_top
              ·
                exact (continuous_pow 2).comp_aestronglyMeasurable
                  ((W.toAEEqFun.measurable.comp measurable_prodMk_left).aestronglyMeasurable.sub
                    aestronglyMeasurable_const)
              · filter_upwards [ae_restrict_of_ae hW_ae] with y hW_y
                simp only [Real.norm_eq_abs]
                rw [abs_of_nonneg (sq_nonneg _)]
                exact sq_bound _ _ hW_y hWT
            · exact integrableOn_const hμT_top
            ·
              filter_upwards [ae_restrict_of_ae hW_ae] with y hW_y
              exact sq_bound _ _ hW_y hWT
        _ = 4 * (μ T).toReal := by simp [smul_eq_mul, Measure.real, mul_comm]
  have h_between_outer_int : IntegrableOn (fun x => (μ T).toReal * (W_T x - c) ^ 2) S μ := by
    have h_sq_int : IntegrableOn (fun x => (W_T x - c) ^ 2) S μ :=
      Measure.integrableOn_of_bounded (M := 4) hμS_top
        ((continuous_pow 2).comp_aestronglyMeasurable
          ((tAverage_measurable W T hT).aestronglyMeasurable.sub aestronglyMeasurable_const))
        (by filter_upwards [ae_restrict_of_ae (tAverage_ae_mem_Icc W T hT)] with x hWT
            simp only [Real.norm_eq_abs]
            rw [abs_of_nonneg (sq_nonneg _)]
            exact sq_bound _ _ hWT (rectAverage_mem_Icc W S T hS hT))
    exact h_sq_int.const_mul (μ T).toReal
  rw [integral_add h_within_outer_int h_between_outer_int]
  congr 1
  rw [integral_const_mul]
theorem exists_variance_cut (f : α → ℝ) (S : Set α) (hS : MeasurableSet S)
    (hf_meas : Measurable f) (hf_int : IntegrableOn f S μ) (hμS : μ S ≠ 0)
    (m : ℝ) (hm : m = (μ S).toReal⁻¹ * ∫ x in S, f x ∂μ)
    (ε : ℝ) (hε : ε > 0)
    (h_var : ∫ x in S, (f x - m) ^ 2 ∂μ ≥ ε ^ 2 * (μ S).toReal) :
    ∃ S₁ : Set α, MeasurableSet S₁ ∧ S₁ ⊆ S ∧
      μ S₁ ≠ 0 ∧ μ (S \ S₁) ≠ 0 ∧
      (|((μ S₁).toReal⁻¹ * ∫ x in S₁, f x ∂μ) - m| ≥ ε / 2 ∨
       |((μ (S \ S₁)).toReal⁻¹ * ∫ x in S \ S₁, f x ∂μ) - m| ≥ ε / 2) := by
  set η := ε / 2 with hη_def
  have hη_pos : η > 0 := by linarith
  let A_high := S ∩ {x | f x ≥ m + η}
  let A_low := S ∩ {x | f x ≤ m - η}
  have hA_high_meas : MeasurableSet A_high := hS.inter (hf_meas measurableSet_Ici)
  have hA_low_meas : MeasurableSet A_low := hS.inter (hf_meas measurableSet_Iic)
  have hA_high_sub : A_high ⊆ S := Set.inter_subset_left
  have hA_low_sub : A_low ⊆ S := Set.inter_subset_left
  have h_exists : μ A_high ≠ 0 ∨ μ A_low ≠ 0 := by
    by_contra h_both_zero
    push Not at h_both_zero
    obtain ⟨h_high_zero, h_low_zero⟩ := h_both_zero
    have hμS_top : μ S ≠ ⊤ := (measure_lt_top μ S).ne
    have hμS_pos : (0 : ℝ) < (μ S).toReal := ENNReal.toReal_pos hμS hμS_top
    have h_union_zero : μ (A_high ∪ A_low) = 0 := by
      rw [measure_union_null h_high_zero h_low_zero]
    have h_ae_bound : ∀ᵐ x ∂μ.restrict S, (f x - m) ^ 2 < η ^ 2 := by
      rw [ae_restrict_iff' hS]
      have h_null_in_S : μ ((A_high ∪ A_low) ∩ S) = 0 := by
        apply le_antisymm _ (zero_le)
        calc μ ((A_high ∪ A_low) ∩ S) ≤ μ (A_high ∪ A_low) := measure_mono Set.inter_subset_left
          _ = 0 := h_union_zero
      have h_compl_eq : (A_high ∪ A_low)ᶜ ∈ ae μ := by
        rw [compl_mem_ae_iff]
        exact h_union_zero
      filter_upwards [h_compl_eq] with x hx hxS
      simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hx
      have hx_not_high : x ∉ A_high := hx.1
      have hx_not_low : x ∉ A_low := hx.2
      have h1 : f x < m + η := by
        by_contra h
        push Not at h
        exact hx_not_high ⟨hxS, h⟩
      have h2 : f x > m - η := by
        by_contra h
        push Not at h
        exact hx_not_low ⟨hxS, h⟩
      have h_abs : |f x - m| < η := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      calc (f x - m) ^ 2 = |f x - m| ^ 2 := (sq_abs _).symm
        _ < η ^ 2 := sq_lt_sq' (by linarith [abs_nonneg (f x - m)]) h_abs
    have h_sq_int : IntegrableOn (fun x => (f x - m) ^ 2) S μ := by
      apply Measure.integrableOn_of_bounded hμS_top
      · exact ((hf_meas.sub measurable_const).pow_const 2).aestronglyMeasurable
      ·
        filter_upwards [h_ae_bound] with x hx
        simp only [Real.norm_eq_abs]
        rw [abs_of_nonneg (sq_nonneg _)]
        exact le_of_lt hx
    have h_int_bound : ∫ x in S, (f x - m) ^ 2 ∂μ ≤ η ^ 2 * (μ S).toReal := by
      calc ∫ x in S, (f x - m) ^ 2 ∂μ ≤ ∫ _ in S, η ^ 2 ∂μ := by
            apply setIntegral_mono_ae_restrict h_sq_int (integrableOn_const hμS_top)
            filter_upwards [h_ae_bound] with x hx
            exact le_of_lt hx
        _ = η ^ 2 * (μ S).toReal := by rw [setIntegral_const]; simp [Measure.real]; ring
    have h_contra : ε ^ 2 * (μ S).toReal ≤ η ^ 2 * (μ S).toReal := le_trans h_var h_int_bound
    have h_sq : η ^ 2 = (ε / 2) ^ 2 := by rw [hη_def]
    rw [h_sq, div_pow] at h_contra
    have h_ε_sq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
    nlinarith [sq_nonneg ε, hμS_pos]
  rcases h_exists with h_high | h_low
  ·
    use A_high
    refine ⟨hA_high_meas, hA_high_sub, h_high, ?_, ?_⟩
    · by_contra h_compl_zero
      have hμS_top : μ S ≠ ⊤ := (measure_lt_top μ S).ne
      have hμS_pos : (0 : ℝ) < (μ S).toReal := ENNReal.toReal_pos hμS hμS_top
      have h_lb_on_high : ∀ x ∈ A_high, f x ≥ m + η := fun x ⟨_, hx⟩ => hx
      have h_ae_lb : ∀ᵐ x ∂μ.restrict S, f x ≥ m + η := by
        rw [ae_restrict_iff' hS]
        have h_compl_ae : (S \ A_high)ᶜ ∈ ae μ := by
          rw [compl_mem_ae_iff]
          exact h_compl_zero
        filter_upwards [h_compl_ae] with x hx hxS
        rw [Set.compl_sdiff] at hx
        cases hx with
        | inl hx_in_high => exact h_lb_on_high x hx_in_high
        | inr hx_not_S => exact absurd hxS hx_not_S
      have h_int_lb : ∫ x in S, f x ∂μ ≥ (m + η) * (μ S).toReal := by
        calc ∫ x in S, f x ∂μ ≥ ∫ _ in S, (m + η) ∂μ := by
              apply setIntegral_mono_ae_restrict (integrableOn_const hμS_top) hf_int
              exact h_ae_lb
          _ = (m + η) * (μ S).toReal := by
              rw [setIntegral_const, smul_eq_mul]
              simp only [Measure.real]
              ring
      have h_int_eq : ∫ x in S, f x ∂μ = m * (μ S).toReal := by
        rw [hm]; field_simp
      nlinarith
    · left
      have hμA_top : μ A_high ≠ ⊤ := (measure_lt_top μ A_high).ne
      have hμA_pos' : (0 : ℝ) < (μ A_high).toReal := ENNReal.toReal_pos h_high hμA_top
      have h_lb_on_high : ∀ x ∈ A_high, f x ≥ m + η := fun x ⟨_, hx⟩ => hx
      have h_int_lb : ∫ x in A_high, f x ∂μ ≥ (m + η) * (μ A_high).toReal := by
        calc ∫ x in A_high, f x ∂μ ≥ ∫ _ in A_high, (m + η) ∂μ := by
              apply setIntegral_mono_ae_restrict (integrableOn_const hμA_top) (hf_int.mono hA_high_sub le_rfl)
              simp only [Filter.EventuallyLE, Pi.le_def]
              rw [ae_restrict_iff' hA_high_meas]
              filter_upwards with x hx
              exact h_lb_on_high x hx
          _ = (m + η) * (μ A_high).toReal := by rw [setIntegral_const, smul_eq_mul]; simp [Measure.real]; ring
      have h_avg_ge : (μ A_high).toReal⁻¹ * ∫ x in A_high, f x ∂μ ≥ m + η := by
        have h1 : (m + η) * (μ A_high).toReal ≤ ∫ x in A_high, f x ∂μ := h_int_lb
        have h2 : (μ A_high).toReal⁻¹ * ((m + η) * (μ A_high).toReal) = m + η := by field_simp
        calc (μ A_high).toReal⁻¹ * ∫ x in A_high, f x ∂μ
            ≥ (μ A_high).toReal⁻¹ * ((m + η) * (μ A_high).toReal) := by
              apply mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hμA_pos'))
          _ = m + η := h2
      rw [ge_iff_le, le_abs]
      left
      linarith
  ·
    use A_low
    refine ⟨hA_low_meas, hA_low_sub, h_low, ?_, ?_⟩
    · by_contra h_compl_zero
      have hμS_top : μ S ≠ ⊤ := (measure_lt_top μ S).ne
      have hμS_pos : (0 : ℝ) < (μ S).toReal := ENNReal.toReal_pos hμS hμS_top
      have h_ub_on_low : ∀ x ∈ A_low, f x ≤ m - η := fun x ⟨_, hx⟩ => hx
      have h_ae_ub : ∀ᵐ x ∂μ.restrict S, f x ≤ m - η := by
        rw [ae_restrict_iff' hS]
        have h_compl_ae : (S \ A_low)ᶜ ∈ ae μ := by
          rw [compl_mem_ae_iff]
          exact h_compl_zero
        filter_upwards [h_compl_ae] with x hx hxS
        rw [Set.compl_sdiff] at hx
        cases hx with
        | inl hx_in_low => exact h_ub_on_low x hx_in_low
        | inr hx_not_S => exact absurd hxS hx_not_S
      have h_int_ub : ∫ x in S, f x ∂μ ≤ (m - η) * (μ S).toReal := by
        calc ∫ x in S, f x ∂μ ≤ ∫ _ in S, (m - η) ∂μ := by
              apply setIntegral_mono_ae_restrict hf_int (integrableOn_const hμS_top)
              exact h_ae_ub
          _ = (m - η) * (μ S).toReal := by rw [setIntegral_const, smul_eq_mul]; simp [Measure.real]; ring
      have h_int_eq : ∫ x in S, f x ∂μ = m * (μ S).toReal := by
        rw [hm]; field_simp
      nlinarith
    · left
      have hμA_top : μ A_low ≠ ⊤ := (measure_lt_top μ A_low).ne
      have hμA_pos' : (0 : ℝ) < (μ A_low).toReal := ENNReal.toReal_pos h_low hμA_top
      have h_ub_on_low : ∀ x ∈ A_low, f x ≤ m - η := fun x ⟨_, hx⟩ => hx
      have h_int_ub : ∫ x in A_low, f x ∂μ ≤ (m - η) * (μ A_low).toReal := by
        calc ∫ x in A_low, f x ∂μ ≤ ∫ _ in A_low, (m - η) ∂μ := by
              apply setIntegral_mono_ae_restrict (hf_int.mono hA_low_sub le_rfl) (integrableOn_const hμA_top)
              simp only [Filter.EventuallyLE]
              rw [ae_restrict_iff' hA_low_meas]
              filter_upwards with x hx
              exact h_ub_on_low x hx
          _ = (m - η) * (μ A_low).toReal := by rw [setIntegral_const, smul_eq_mul]; simp [Measure.real]; ring
      have h_avg_le : (μ A_low).toReal⁻¹ * ∫ x in A_low, f x ∂μ ≤ m - η := by
        have h1 : ∫ x in A_low, f x ∂μ ≤ (m - η) * (μ A_low).toReal := h_int_ub
        have h2 : (μ A_low).toReal⁻¹ * ((m - η) * (μ A_low).toReal) = m - η := by field_simp
        calc (μ A_low).toReal⁻¹ * ∫ x in A_low, f x ∂μ
            ≤ (μ A_low).toReal⁻¹ * ((m - η) * (μ A_low).toReal) := by
              apply mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hμA_pos'))
          _ = m - η := h2
      rw [ge_iff_le, le_abs]
      right
      linarith
end TAverage
end Energy
end Graphon
end
