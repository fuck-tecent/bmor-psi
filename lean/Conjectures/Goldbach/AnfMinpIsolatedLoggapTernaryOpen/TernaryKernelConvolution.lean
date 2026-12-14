import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace Goldbach.IsolatedLoggap

open MeasureTheory Set Filter
open scoped Convolution FourierTransform Topology

noncomputable def sqrtPulse : ℝ → ℝ := (Iic 2).indicator Real.sqrt

private theorem sqrtPulse_on {s : ℝ} (hs : s ≤ 2) : sqrtPulse s = Real.sqrt s :=
  indicator_of_mem hs Real.sqrt

private theorem sqrtPulse_nonneg (s : ℝ) : 0 ≤ sqrtPulse s := by
  by_cases h : s ≤ 2
  · rw [sqrtPulse_on h]; positivity
  · rw [sqrtPulse, indicator_of_notMem h]

private theorem sqrtPulse_le (s : ℝ) : sqrtPulse s ≤ 2 := by
  by_cases h : s ≤ 2
  · rw [sqrtPulse_on h]
    exact (Real.sqrt_le_sqrt h).trans (by rw [Real.sqrt_le_iff]; norm_num)
  · rw [sqrtPulse, indicator_of_notMem h]; norm_num

private theorem sqrtPulse_measurable : Measurable sqrtPulse :=
  Real.continuous_sqrt.measurable.indicator measurableSet_Iic

theorem sqrtPulse_eq_indicator : sqrtPulse = (Icc 0 2).indicator Real.sqrt := by
  funext s
  by_cases h₀ : 0 ≤ s
  · by_cases h₂ : s ≤ 2
    · rw [sqrtPulse_on h₂, indicator_of_mem (mem_Icc.mpr ⟨h₀,h₂⟩)]
    · rw [sqrtPulse, indicator_of_notMem h₂,
        indicator_of_notMem (show s ∉ Icc 0 2 from fun h => h₂ h.2)]
  · rw [sqrtPulse_on (by linarith), Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h₀),
      indicator_of_notMem (show s ∉ Icc 0 2 from fun h => h₀ h.1)]

theorem sqrtPulse_integrable : Integrable sqrtPulse := by
  rw [sqrtPulse_eq_indicator]
  exact (Real.continuous_sqrt.continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc

private theorem sqrtPulse_continuousAt {s : ℝ} (hs : s ≠ 2) : ContinuousAt sqrtPulse s := by
  rcases lt_or_gt_of_ne hs with hh | hh
  · apply Real.continuous_sqrt.continuousAt.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hh] with u hu
    exact sqrtPulse_on hu.le
  · apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hh] with u hu
    exact indicator_of_notMem hu.not_ge Real.sqrt

noncomputable def sqrtPulsePair := sqrtPulse ⋆[ContinuousLinearMap.mul ℝ ℝ] sqrtPulse

private theorem sqrtPulsePair_eq (s : ℝ) :
    sqrtPulsePair s = ∫ t : ℝ, sqrtPulse t * sqrtPulse (s-t) := convolution_mul

private theorem sqrtPulsePair_integrand (s : ℝ) : Integrable (fun t => sqrtPulse t * sqrtPulse (s-t)) := by
  apply (sqrtPulse_integrable.mul_const 2).mono'
  · exact (sqrtPulse_measurable.mul (sqrtPulse_measurable.comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sqrtPulse_nonneg t) (sqrtPulse_nonneg _))]
    exact mul_le_mul_of_nonneg_left (sqrtPulse_le _) (sqrtPulse_nonneg _)

private theorem sqrtPulsePair_continuous : Continuous sqrtPulsePair := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  change ContinuousAt (fun u => sqrtPulsePair u) s
  simp only [sqrtPulsePair_eq]
  refine continuousAt_of_dominated (bound := fun t => sqrtPulse t * 2) ?_ ?_
    (sqrtPulse_integrable.mul_const 2) ?_
  · exact Eventually.of_forall fun u => (sqrtPulsePair_integrand u).aestronglyMeasurable
  · filter_upwards with u
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sqrtPulse_nonneg t) (sqrtPulse_nonneg _))]
    exact mul_le_mul_of_nonneg_left (sqrtPulse_le _) (sqrtPulse_nonneg _)
  · filter_upwards [volume.ae_ne (s-2)] with t ht
    have h₂ : s-t ≠ 2 := by intro he; exact ht (by linarith)
    have hsub : ContinuousAt (fun u : ℝ => u-t) s := continuousAt_id.sub continuousAt_const
    have hup : ContinuousAt (fun u => sqrtPulse (u-t)) s :=
      ContinuousAt.comp' (f := fun u : ℝ => u-t) (x := s) (sqrtPulse_continuousAt h₂) hsub
    exact continuousAt_const.mul hup

private theorem sqrtPulsePair_nonneg (s : ℝ) : 0 ≤ sqrtPulsePair s := by
  rw [sqrtPulsePair_eq]
  exact integral_nonneg fun t => mul_nonneg (sqrtPulse_nonneg t) (sqrtPulse_nonneg _)

private theorem sqrtPulsePair_bound (s : ℝ) : sqrtPulsePair s ≤ ∫ t : ℝ, sqrtPulse t*2 := by
  rw [sqrtPulsePair_eq]
  exact integral_mono (sqrtPulsePair_integrand s) (sqrtPulse_integrable.mul_const 2)
    (fun t => mul_le_mul_of_nonneg_left (sqrtPulse_le _) (sqrtPulse_nonneg _))

private theorem sqrtPulsePair_bdd : BddAbove (range fun s => ‖sqrtPulsePair s‖) := by
  refine ⟨∫ t : ℝ, sqrtPulse t*2, ?_⟩
  rintro _ ⟨s,rfl⟩
  change ‖sqrtPulsePair s‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (sqrtPulsePair_nonneg s)]
  exact sqrtPulsePair_bound s

noncomputable def sqrtPulseTriple := sqrtPulse ⋆[ContinuousLinearMap.mul ℝ ℝ] sqrtPulsePair

theorem sqrtPulseTriple_continuous : Continuous sqrtPulseTriple :=
  sqrtPulsePair_bdd.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
    sqrtPulse_integrable sqrtPulsePair_continuous

private theorem sqrtPulsePair_integrable : Integrable sqrtPulsePair :=
  sqrtPulse_integrable.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) sqrtPulse_integrable

theorem sqrtPulseTriple_integrable : Integrable sqrtPulseTriple :=
  sqrtPulse_integrable.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) sqrtPulsePair_integrable

private theorem integral_lower_rectangle {f : ℝ → ℝ} (hf : Integrable f)
    (hn : ∀ t, 0 ≤ f t) {c : ℝ} (hc : ∀ t ∈ Icc (1/4 : ℝ) (1/3), c ≤ f t) :
    c/12 ≤ ∫ t, f t := by
  have hi : Integrable ((Icc (1/4 : ℝ) (1/3)).indicator (fun _ => c)) :=
    (integrableOn_const (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hh := integral_mono hi hf (fun t => by
    by_cases ht : t ∈ Icc (1/4 : ℝ) (1/3)
    · rw [indicator_of_mem ht]; exact hc t ht
    · rw [indicator_of_notMem ht]; exact hn t)
  rw [integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul] at hh
  linarith only [hh]

private theorem half_le_sqrtPulse {t : ℝ} (h₁ : 1/4 ≤ t) (h₂ : t ≤ 2) :
    1/2 ≤ sqrtPulse t := by
  rw [sqrtPulse_on h₂]
  have h := Real.sqrt_le_sqrt h₁
  rwa [show Real.sqrt (1/4) = 1/2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num] at h

private theorem sqrtPulsePair_lower {s : ℝ} (h₁ : 2/3 ≤ s) (h₂ : s ≤ 3/4) :
    1/48 ≤ sqrtPulsePair s := by
  rw [sqrtPulsePair_eq]
  convert integral_lower_rectangle (sqrtPulsePair_integrand s)
    (fun t => mul_nonneg (sqrtPulse_nonneg t) (sqrtPulse_nonneg _)) (c := 1/4) ?_ using 1
  · norm_num
  · intro t ht
    obtain ⟨ht₁,ht₂⟩ := ht
    have h₃ := half_le_sqrtPulse ht₁ (by linarith)
    have h₄ := half_le_sqrtPulse (t := s-t) (by linarith) (by linarith)
    exact (by norm_num : (1/4 : ℝ) ≤ (1/2)*(1/2)).trans
      (mul_le_mul h₃ h₄ (by norm_num) (sqrtPulse_nonneg _))



theorem sqrtPulseTriple_lower : 1/1152 ≤ sqrtPulseTriple 1 := by
  unfold sqrtPulseTriple
  rw [convolution_mul]
  have hi := (sqrtPulse_integrable.mul_const (∫ t : ℝ, sqrtPulse t*2)).mono'
    (f := fun t => sqrtPulse t * sqrtPulsePair (1-t))
    ((sqrtPulse_measurable.mul (sqrtPulsePair_continuous.measurable.comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable) (by
        filter_upwards with t
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sqrtPulse_nonneg _) (sqrtPulsePair_nonneg _))]
        exact mul_le_mul_of_nonneg_left (sqrtPulsePair_bound _) (sqrtPulse_nonneg _))
  convert integral_lower_rectangle hi
    (fun t => mul_nonneg (sqrtPulse_nonneg t) (sqrtPulsePair_nonneg _)) (c := 1/96) ?_ using 1
  · norm_num
  · intro t ht
    obtain ⟨ht₁,ht₂⟩ := ht
    have h₃ := half_le_sqrtPulse ht₁ (by linarith)
    have h₄ := sqrtPulsePair_lower (s := 1-t) (by linarith) (by linarith)
    exact (by norm_num : (1/96 : ℝ) ≤ (1/2)*(1/48)).trans
      (mul_le_mul h₃ h₄ (by norm_num) (sqrtPulse_nonneg _))

end Goldbach.IsolatedLoggap
