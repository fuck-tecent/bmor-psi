import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ProfileGram

noncomputable section

open Set MeasureTheory
open AquilaSpline.SourceSpline

namespace AquilaSpline
namespace Fit

theorem place_range (i : JumpIndex) : -16 ≤ place i ∧ place i ≤ 16 := by
  rcases i with ⟨j,b⟩
  fin_cases j <;> cases b <;> norm_num [place,placeNum,node]

theorem B_support : Function.support B ⊆ Icc (-16) 16 := by
  intro x hx
  change B x ≠ 0 at hx
  exact ⟨by by_contra! h; exact hx (B_left h.le),
    by by_contra! h; exact hx (B_right h.le)⟩

theorem B1_support : Function.support B1 ⊆ Icc (-16) 16 := by
  intro x hx
  change B1 x ≠ 0 at hx
  constructor
  · by_contra! h
    apply hx
    unfold B1
    apply Finset.sum_eq_zero
    intro i _
    rw [max_eq_right (sub_nonpos.mpr (h.le.trans (place_range i).1)),mul_zero]
  · by_contra! h
    apply hx
    rw [B1_rev]
    apply Finset.sum_eq_zero
    intro i _
    rw [max_eq_right (sub_nonpos.mpr ((place_range i).2.trans h.le)),mul_zero]

theorem B2_support : Function.support B2 ⊆ Icc (-16) 16 := by
  intro x hx
  change B2 x ≠ 0 at hx
  constructor
  · by_contra! h
    apply hx
    unfold B2
    apply Finset.sum_eq_zero
    intro i _
    simp [not_lt.mpr (h.le.trans (place_range i).1)]
  · by_contra! h
    apply hx
    rw [B2_rev]
    apply Finset.sum_eq_zero
    intro i _
    simp [not_le.mpr ((place_range i).2.trans_lt h)]

theorem B_continuous : Continuous B := by
  rw [show B = _ from funext B_hinges]
  fun_prop

theorem B1_continuous : Continuous B1 := by unfold B1; fun_prop

theorem B_bounded : boundedField B :=
  ⟨B_continuous.measurable,by
    simpa only [Real.norm_eq_abs] using
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc B_support).exists_bound_of_continuous B_continuous⟩

theorem B1_bounded : boundedField B1 :=
  ⟨B1_continuous.measurable,by
    simpa only [Real.norm_eq_abs] using
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc B1_support).exists_bound_of_continuous B1_continuous⟩

def variationNumber : ℝ := ∑ i : JumpIndex, |change i|

theorem variationNumber_value : variationNumber = 64430/16384 := by
  norm_num [variationNumber,Fintype.sum_prod_type,Fintype.sum_bool,change,changeNum,Fin.sum_univ_succ]

theorem B2_bounded : boundedField B2 := by
  refine ⟨?_,variationNumber,fun x ↦ ?_⟩
  · unfold B2
    exact Finset.measurable_sum _ (fun i _ ↦ measurable_const.mul
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const))
  · unfold B2 variationNumber
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ ↦ ?_))
    by_cases h : place i < x <;> simp [h]

theorem B_memLp : MemLp B 2 :=
  B_continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc B_support)

theorem B1_memLp : MemLp B1 2 :=
  B1_continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc B1_support)

theorem B2_memLp : MemLp B2 2 := by
  obtain ⟨hm,C,hC⟩ := B2_bounded
  exact (HasCompactSupport.of_support_subset_isCompact isCompact_Icc B2_support).memLp_of_bound
    hm.aestronglyMeasurable C (ae_of_all _ (fun x ↦ by simpa only [Real.norm_eq_abs] using hC x))

theorem B_deriv (x : ℝ) : HasDerivAt B (B1 x) x := by
  rw [show B = _ from funext B_hinges]
  unfold B1
  apply HasDerivAt.fun_sum
  intro i _
  have h := ((squareHinge_pair (place i)).slope x).const_mul (change i/2)
  convert h using 1
  · rfl
  change change i * max (x-place i) 0 = change i / 2 * (2*max (x-place i) 0)
  ring

theorem B_integral (x y : ℝ) : B y-B x = ∫ t in x..y, B1 t := by
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ B_deriv z)
    (B1_continuous.intervalIntegrable _ _)).symm

theorem B1_integral (x y : ℝ) : B1 y-B1 x = ∫ t in x..y, B2 t := by
  have hterm (i : JumpIndex) :
      IntervalIntegrable (fun t ↦ change i*(if place i < t then 1 else 0 : ℝ)) volume x y := by
    have hb : boundedField (fun t ↦ if place i < t then 1 else 0) := by
      refine ⟨Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const,1,fun t ↦ ?_⟩
      by_cases h : place i < t <;> simp [h]
    exact (hb.interval _ _).const_mul _
  unfold B1 B2
  rw [← Finset.sum_sub_distrib, intervalIntegral.integral_finsetSum (fun i _ ↦ hterm i)]
  apply Finset.sum_congr rfl
  intro i _
  have hh := (squareHinge_pair (place i)).slope_sub x y
  have he : hingeField (place i) = fun t ↦ 2*(if place i < t then 1 else 0 : ℝ) := by
    funext t
    by_cases h : place i < t <;> simp [hingeField,h]
  rw [he,intervalIntegral.integral_const_mul] at hh
  rw [intervalIntegral.integral_const_mul]
  simp only [hingeSlope] at hh
  nlinarith [congrArg (fun c : ℝ ↦ (change i/2)*c) hh]

end Fit
end AquilaSpline
