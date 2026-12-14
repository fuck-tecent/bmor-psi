import Conjectures.Erdos.EpsMrtL2ShortVariance.MellinKernel

namespace MrtShortVariance

open Complex Filter Finset MeasureTheory
open scoped Classical

noncomputable section

def exponentialSum {ι : Type*} (S : Finset ι) (a : ι → ℂ) (r : ι → ℝ)
    (δ x : ℝ) : ℂ :=
  ∑ i ∈ S, a i * (exponentialTail δ (r i) x : ℂ)

theorem measurable_exponentialSum {ι : Type*} (S : Finset ι) (a : ι → ℂ)
    (r : ι → ℝ) (δ : ℝ) :
    Measurable (exponentialSum S a r δ) := by
  unfold exponentialSum
  apply Finset.measurable_sum
  intro i _
  have h : Measurable (exponentialTail δ (r i)) :=
    (show Measurable (fun y => Real.exp (-(y - r i) / δ)) by fun_prop).indicator
      measurableSet_Ici
  exact (Complex.continuous_ofReal.measurable.comp h).const_mul _

theorem exponentialTail_integrable {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    Integrable (exponentialTail δ r) := by
  unfold exponentialTail
  apply (integrable_indicator_iff measurableSet_Ici).mpr
  have h : -(1 / δ) < 0 := neg_lt_zero.mpr (one_div_pos.mpr hδ)
  refine ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    (integrableOn_exp_mul_Ioi h r)).const_mul (Real.exp (r / δ)) |>.congr ?_
  exact Filter.Eventually.of_forall fun x => by
    change Real.exp (r / δ) * Real.exp (-(1 / δ) * x) = Real.exp (-(x - r) / δ)
    rw [← Real.exp_add]
    congr 1
    ring

private theorem integral_exponential_difference {δ : ℝ} (hδ : 0 < δ) (r a b : ℝ) :
    (∫ x in a..b, Real.exp (-(x - r) / δ)) =
      δ * (Real.exp (-(a - r) / δ) - Real.exp (-(b - r) / δ)) := by
  let F := fun x => -δ * Real.exp (-(x - r) / δ)
  have hd (x : ℝ) : HasDerivAt F (Real.exp (-(x - r) / δ)) x := by
    have he := (((hasDerivAt_id x).sub_const r).neg.div_const δ).exp.const_mul (-δ)
    convert he using 1
    · rfl
    · change Real.exp (-(x - r) / δ) =
        -δ * (Real.exp (-(x - r) / δ) * (-1 / δ))
      field_simp
  calc
    _ = F b - F a := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((show Continuous (fun x => Real.exp (-(x - r) / δ)) by fun_prop).intervalIntegrable _ _)
    _ = _ := by unfold F; ring

theorem exponentialTail_window {δ : ℝ} (hδ : 0 < δ) (r : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (if r ∈ Set.Ioc a b then (1 : ℝ) else 0) =
      exponentialTail δ r b - exponentialTail δ r a +
        (1 / δ) * (∫ x in a..b, exponentialTail δ r x) := by
  by_cases hra : r ≤ a
  · have hrb : r ≤ b := hra.trans hab
    have ha' : a ∈ Set.Ici r := hra
    have hb' : b ∈ Set.Ici r := hrb
    have he : (∫ x in a..b, exponentialTail δ r x) = ∫ x in a..b, Real.exp (-(x - r) / δ) := by
      apply intervalIntegral.integral_congr_uIoo
      rw [Set.uIoo_of_le hab]
      intro x hx
      exact Set.indicator_of_mem (hra.trans hx.1.le) _
    rw [he, integral_exponential_difference hδ]
    simp only [Set.mem_Ioc, not_lt.mpr hra, false_and, ite_false, exponentialTail,
      Set.indicator_of_mem ha', Set.indicator_of_mem hb']
    field_simp
    ring
  · have har : a < r := lt_of_not_ge hra
    have ha' : a ∉ Set.Ici r := hra
    by_cases hrb : r ≤ b
    · have hb' : b ∈ Set.Ici r := hrb
      have hzero : (∫ x in a..r, exponentialTail δ r x) = 0 := by
        rw [← intervalIntegral.integral_zero]
        apply intervalIntegral.integral_congr_uIoo
        rw [Set.uIoo_of_le har.le]
        intro x hx
        exact Set.indicator_of_notMem (not_le.mpr hx.2) _
      have hright : (∫ x in r..b, exponentialTail δ r x) =
          δ * (1 - Real.exp (-(b - r) / δ)) := by
        calc
          _ = ∫ x in r..b, Real.exp (-(x - r) / δ) := by
            apply intervalIntegral.integral_congr_uIoo
            rw [Set.uIoo_of_le hrb]
            intro x hx
            exact Set.indicator_of_mem hx.1.le _
          _ = _ := by rw [integral_exponential_difference hδ]; simp
      have he := intervalIntegral.integral_add_adjacent_intervals
        (exponentialTail_integrable hδ r).intervalIntegrable
        (exponentialTail_integrable hδ r).intervalIntegrable (a := a) (b := r) (c := b)
      rw [hzero, hright, zero_add] at he
      rw [← he]
      simp only [Set.mem_Ioc, har, hrb, and_self, ite_true, exponentialTail,
        Set.indicator_of_mem hb', Set.indicator_of_notMem ha', sub_zero]
      field_simp
      ring
    · have hb' : b ∉ Set.Ici r := hrb
      have hzero : (∫ x in a..b, exponentialTail δ r x) = 0 := by
        rw [← intervalIntegral.integral_zero]
        apply intervalIntegral.integral_congr_uIoo
        rw [Set.uIoo_of_le hab]
        intro x hx
        exact Set.indicator_of_notMem (not_le.mpr (hx.2.trans (lt_of_not_ge hrb))) _
      rw [hzero]
      simp only [Set.mem_Ioc, hrb, and_false, ite_false, exponentialTail,
        Set.indicator_of_notMem ha', Set.indicator_of_notMem hb', sub_zero, mul_zero, add_zero]

theorem exponentialSum_window {ι : Type*} (S : Finset ι) (a : ι → ℂ) (r : ι → ℝ)
    {δ x y : ℝ} (hδ : 0 < δ) (hxy : x ≤ y) :
    (∑ i ∈ S.filter (fun i => r i ∈ Set.Ioc x y), a i) =
      exponentialSum S a r δ y - exponentialSum S a r δ x +
        ((1 / δ : ℝ) : ℂ) * (∫ v in x..y, exponentialSum S a r δ v) := by
  unfold exponentialSum
  have hInt (i : ι) : IntervalIntegrable
      (fun v => a i * (exponentialTail δ (r i) v : ℂ)) volume x y :=
    ((exponentialTail_integrable hδ (r i)).ofReal.const_mul (a i)).intervalIntegrable
  rw [intervalIntegral.integral_finsetSum (s := S) (fun i _ => hInt i),
    ← sum_sub_distrib, mul_sum, ← sum_add_distrib, sum_filter]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  have hi := congrArg Complex.ofReal (exponentialTail_window hδ (r i) hxy)
  simp only [ofReal_add, ofReal_sub, ofReal_mul] at hi
  by_cases hr : r i ∈ Set.Ioc x y
  · simp only [hr, ite_true, ofReal_one] at hi ⊢
    linear_combination a i * hi
  · simp only [hr, ite_false, ofReal_zero] at hi ⊢
    linear_combination a i * hi

end

end MrtShortVariance
