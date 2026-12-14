import Mathlib

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi.Primes

open MeasureTheory Filter

noncomputable section

def rate (radius : ℝ) : ℝ := 1 / Real.log radius

theorem log_lower {radius : ℝ} (hl : 3 ≤ radius) : 1 ≤ Real.log radius := by
  rw [Real.le_log_iff_exp_le (by linarith : 0 < radius)]
  exact Real.exp_one_lt_three.le.trans hl

theorem rate_bounds {radius : ℝ} (hl : 3 ≤ radius) : 0 ≤ rate radius ∧ rate radius ≤ 1 := by
  have hlog := log_lower hl
  unfold rate
  exact ⟨div_nonneg zero_le_one (by linarith), (div_le_one (by linarith)).mpr hlog⟩

theorem rate_anti {lower upper : ℝ} (hl : 3 ≤ lower) (hu : lower ≤ upper) : rate upper ≤ rate lower :=
  one_div_le_one_div_of_le (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hu)

def Sandwich (lower upper mass count : ℝ) : Prop :=
  0 ≤ mass ∧ rate upper * mass ≤ count ∧ count ≤ rate lower * mass

theorem slice_sandwich {lower upper cost radius : ℝ} (bound : ℝ)
    (hl : 3 ≤ lower) (hu : lower ≤ upper) (hc : 0 ≤ cost) :
    Sandwich lower upper
      ((if radius ≤ min bound upper then cost else 0) -
        (if radius ≤ min bound lower then cost else 0))
      ((if radius ≤ min bound upper then cost / Real.log radius else 0) -
        (if radius ≤ min bound lower then cost / Real.log radius else 0)) := by
  by_cases hlow : radius ≤ min bound lower
  · have hhigh := hlow.trans (min_le_min_left bound hu)
    simp [hlow, hhigh, Sandwich]
  by_cases hhigh : radius ≤ min bound upper
  · have hmid : lower ≤ radius := le_of_not_ge fun hle => hlow (le_min
      (hhigh.trans (min_le_left _ _)) hle)
    have hr := hhigh.trans (min_le_right _ _)
    simp only [hlow, hhigh, ite_true, ite_false, sub_zero, Sandwich]
    rw [show cost / Real.log radius = rate radius * cost by unfold rate; ring]
    exact ⟨hc, mul_le_mul_of_nonneg_right (rate_anti (hl.trans hmid) hr) hc,
      mul_le_mul_of_nonneg_right (rate_anti hl hmid) hc⟩
  simp [hlow, hhigh, Sandwich]

theorem sandwich_integral {lower upper : ℝ} {measure : Measure ℝ}
    {start finish startInv finishInv : ℝ → ℝ}
    (ha : Integrable start measure) (hb : Integrable finish measure)
    (hai : Integrable startInv measure) (hbi : Integrable finishInv measure)
    (hs : ∀ᵐ arg ∂measure, Sandwich lower upper (finish arg - start arg)
      (finishInv arg - startInv arg)) :
    Sandwich lower upper ((∫ arg, finish arg ∂measure) - ∫ arg, start arg ∂measure)
      ((∫ arg, finishInv arg ∂measure) - ∫ arg, startInv arg ∂measure) := by
  rw [← integral_sub hb ha, ← integral_sub hbi hai]
  refine ⟨integral_nonneg_of_ae (hs.mono fun _ harg => harg.1), ?_, ?_⟩
  · rw [← integral_const_mul]
    exact integral_mono_ae ((hb.sub ha).const_mul _) (hbi.sub hai) (hs.mono fun _ harg => harg.2.1)
  · rw [← integral_const_mul]
    exact integral_mono_ae (hbi.sub hai) ((hb.sub ha).const_mul _) (hs.mono fun _ harg => harg.2.2)

def radial (first second : ℝ) := ((1 : ℕ) : ℝ) * first ^ 2 + ((1 : ℕ) : ℝ) * second ^ 2

def kernel (divide : Bool) (bound first second : ℝ) : ℝ :=
  let radius := radial first second
  if 3 ≤ radius ∧ radius ≤ bound then
    if divide then 1 / (Real.log first * Real.log radius) else 1 / Real.log first
  else 0

def disk (divide : Bool) (bound : ℝ) : ℝ :=
  ∫ first in Set.Ici (2 : ℝ), ∫ second : ℝ, kernel divide bound first second

theorem radial_eq (first second : ℝ) : radial first second = first ^ 2 + second ^ 2 := by
  simp [radial]

theorem measurable_kernel (divide : Bool) (bound : ℝ) :
    Measurable (Function.uncurry (kernel divide bound)) := by
  have hr : Measurable (fun point : ℝ × ℝ => radial point.1 point.2) := by
    simp only [radial_eq]
    fun_prop
  have hs : MeasurableSet {point : ℝ × ℝ | 3 ≤ radial point.1 point.2 ∧
      radial point.1 point.2 ≤ bound} :=
    (measurableSet_le measurable_const hr).inter (measurableSet_le hr measurable_const)
  change Measurable (fun point : ℝ × ℝ => kernel divide bound point.1 point.2)
  simp only [kernel]
  refine Measurable.ite hs ?_ measurable_const
  cases divide
  · exact measurable_const.div measurable_fst.log
  · exact measurable_const.div (measurable_fst.log.mul hr.log)

def boxMajorant (bound cost arg : ℝ) : ℝ :=
  (Set.Icc (-Real.sqrt bound) (Real.sqrt bound)).indicator (fun _ => cost) arg

theorem integrable_box (bound cost : ℝ) : Integrable (boxMajorant bound cost) := by
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (isCompact_Icc.measure_lt_top.ne))

theorem box_mem {arg bound : ℝ} (hs : arg ^ 2 ≤ bound) :
    arg ∈ Set.Icc (-Real.sqrt bound) (Real.sqrt bound) :=
  ⟨neg_le.mp (Real.le_sqrt_of_sq_le (by rwa [neg_sq])), Real.le_sqrt_of_sq_le hs⟩

theorem kernel_majorant (divide : Bool) (bound : ℝ) {first : ℝ} (hf : 2 ≤ first) (second : ℝ) :
    ‖kernel divide bound first second‖ ≤ boxMajorant bound (1 / Real.log 2) second := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log first := Real.log_le_log (by norm_num) hf
  unfold kernel
  dsimp only
  split
  · rename_i hregion
    have hsub := hregion.2
    rw [radial_eq] at hsub
    rw [boxMajorant, Set.indicator_of_mem (box_mem (by nlinarith : second ^ 2 ≤ bound)),
      Real.norm_eq_abs]
    have hden := log_lower hregion.1
    have hfpos := htwo.trans_le hlog
    split
    · rw [abs_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le htwo (hlog.trans (le_mul_of_one_le_right hfpos.le hden))
    · rw [abs_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le htwo hlog
  · rw [norm_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) _

theorem kernel_inner (divide : Bool) (bound : ℝ) {first : ℝ} (hf : 2 ≤ first) :
    Integrable (kernel divide bound first) := by
  refine (integrable_box bound (1 / Real.log 2)).mono' ?_
    (Eventually.of_forall (kernel_majorant divide bound hf))
  exact ((measurable_kernel divide bound).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable

theorem kernel_outer (divide : Bool) (bound : ℝ) :
    Integrable (fun first => ∫ second : ℝ, kernel divide bound first second)
      (volume.restrict (Set.Ici 2)) := by
  let cost := ∫ second, boxMajorant bound (1 / Real.log 2) second
  refine (integrable_box bound cost).restrict.mono'
    (measurable_kernel divide bound).stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with first hf
  by_cases hs : first ∈ Set.Icc (-Real.sqrt bound) (Real.sqrt bound)
  · rw [boxMajorant, Set.indicator_of_mem hs]
    exact norm_integral_le_of_norm_le (integrable_box bound (1 / Real.log 2))
      (Eventually.of_forall (kernel_majorant divide bound hf))
  · have hout : ∀ second, kernel divide bound first second = 0 := by
      intro second
      have hnot : ¬radial first second ≤ bound := by
        rw [radial_eq]
        exact fun hle => hs (box_mem (by nlinarith))
      simp [kernel, hnot]
    simp [hout, boxMajorant, hs]

theorem disk_zero (divide : Bool) {bound : ℝ} (hb : bound ≤ 3) : disk divide bound = 0 := by
  unfold disk
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with first hf
  change (2 : ℝ) ≤ first at hf
  have hout : ∀ second, kernel divide bound first second = 0 := by
    intro second
    have hnot : ¬radial first second ≤ bound := by rw [radial_eq]; nlinarith
    simp [kernel, hnot]
  simp [hout]

theorem disk_sandwich (bound : ℝ) {lower upper : ℝ} (hl : 3 ≤ lower) (hu : lower ≤ upper) :
    Sandwich lower upper (disk false (min bound upper) - disk false (min bound lower))
      (disk true (min bound upper) - disk true (min bound lower)) := by
  refine sandwich_integral (kernel_outer false _) (kernel_outer false _) (kernel_outer true _)
    (kernel_outer true _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with first hf
  change (2 : ℝ) ≤ first at hf
  refine sandwich_integral (kernel_inner false _ hf) (kernel_inner false _ hf)
    (kernel_inner true _ hf) (kernel_inner true _ hf) (Eventually.of_forall fun second => ?_)
  have hr : 3 ≤ radial first second := by rw [radial_eq]; nlinarith
  have hc : 0 ≤ 1 / Real.log first := div_nonneg zero_le_one (Real.log_nonneg (by linarith))
  simpa only [kernel, hr, true_and, Bool.false_eq_true, ite_false, ite_true, div_mul_eq_div_div]
    using slice_sandwich (radius := radial first second) bound hl hu hc

end

end Conjectures.Goldbach.Ogp12ErdosDistinct_fi.Primes
