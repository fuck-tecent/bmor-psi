import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.OrbitSmooth
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SpectralTarget
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SpectralGauge

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace Fit

theorem spectralSize_measurable {α : Type*} [MeasurableSpace α] {s : α → ℝ} (hs : Measurable s)
    {f : α → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun a ↦ spectralSize (s a) (f a)) := by
  have hm : Measurable (fun p : (α × ℝ) × ℝ ↦ unitQ p.2 * f p.1.1 (p.1.2+s p.1.1*p.2)) :=
    (unitQ_measurable.comp measurable_snd).mul (hf.comp
      ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).add
        ((hs.comp (measurable_fst.comp measurable_fst)).mul measurable_snd))))
  have hI : Measurable (fun p : α × ℝ ↦ ∫ z : ℝ, unitQ z*f p.1 (p.2+s p.1*z)) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  have hV : Measurable (fun p : α × ℝ ↦ spectralValue (s p.1) (f p.1) p.2) := hf.sub hI
  have hvSq := (hV.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ)) |>.measurable
  have hfSq := (hf.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ)) |>.measurable
  have hd : Measurable (fun a ↦ localError (eps*s a)) :=
    measurable_const.add (measurable_const.mul ((measurable_const.mul hs).pow_const (3/4:ℝ)))
  exact Real.continuous_sqrt.measurable.comp (hvSq.add (hd.mul hfSq))

theorem sqLine_norm {f : ℝ → ℝ} (hf : MemLp f 2) : sqLine f = ‖hf.toLp f‖^2 := by
  rw [norm_sq_toLp_corr]
  simp [sqLine,corrReal,sq]

theorem spectralSize_gauge (s : ℝ) {f : ℝ → ℝ} (hb : boundedField f) (hf : MemLp f 2) :
    spectralSize s f = energyGauge (spectralMap s) (localError (eps*s)) (hf.toLp f) := by
  rw [spectralSize,energyGauge,spectralMap_corr hb hf,sqLine_norm hf]
  rfl

theorem spectralSize_easy {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 5) {f : ℝ → ℝ}
    (hb : boundedField f) (hf : MemLp f 2) : spectralSize s f ≤ 5*‖hf.toLp f‖ := by
  have hc : 0 ≤ eps*s := by unfold eps; positivity
  have hl : eps*s ≤ 1 := by unfold eps; linarith
  have hd : 0 ≤ localError (eps*s) := by unfold localError; positivity
  have hu : (eps*s)^(3/4:ℝ) ≤ 1 := Real.rpow_le_one hc hl (by norm_num)
  rw [spectralSize_gauge _ hb hf]
  apply (energyGauge_le _ hd (spectralMap_norm s) _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (Real.sqrt_le_iff).mpr
  constructor
  · norm_num
  · unfold localError
    linarith

theorem one_value_meas (s : ℝ) : Measurable (fun x ↦ spectralSize s (stepDiff x B)/x) := by
  apply Measurable.div _ measurable_id
  apply spectralSize_measurable measurable_const
  exact (B_continuous.measurable.comp measurable_snd).sub
    (B_continuous.measurable.comp (measurable_snd.add measurable_fst))

theorem double_value_meas {f : ℝ → ℝ} (hf0 : Measurable f) : Measurable (fun p : ℝ × ℝ ↦ spectralSize p.1 (stepDiff p.2 (stepDiff p.1 f))/p.2) := by
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ stepDiff p.1.1 f p.2) :=
    (hf0.comp measurable_snd).sub
      (hf0.comp (measurable_snd.add (measurable_fst.comp measurable_fst)))
  have hn : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ (p.1,p.2+p.1.2)) :=
    measurable_fst.prodMk (measurable_snd.add (measurable_snd.comp measurable_fst))
  have hf : Measurable (Function.uncurry (fun p : ℝ × ℝ ↦ stepDiff p.2 (stepDiff p.1 f))) :=
    hm.sub (hm.comp hn)
  exact (spectralSize_measurable (s := Prod.fst) (f := fun p : ℝ × ℝ ↦ stepDiff p.2 (stepDiff p.1 f)) measurable_fst hf).div measurable_snd

theorem two_value_meas : Measurable (fun p : ℝ × ℝ ↦ spectralSize p.1 (stepDiff p.2 (stepDiff p.1 B))/p.2) :=
  double_value_meas B_continuous.measurable

theorem one_mark_integrable : IntegrableOn (fun x ↦ spectralSize 5 (stepDiff x B)/x) (Ioo 0 5) := by
  apply (integrable_const (5*‖B1vec‖)).mono' (one_value_meas 5).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
  have hs := spectralSize_easy (by norm_num : (0:ℝ) ≤ 5) le_rfl (B_bounded.step x) (memLp_step B_memLp x)
  rw [← diffL_eq_step B_memLp] at hs
  change spectralSize 5 (stepDiff x B) ≤ 5*‖diffL x Bvec‖ at hs
  have h := orbitSlope_difference_bound Bvec_slope x
  rw [abs_of_nonneg hx.1.le] at h
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (show 0 ≤ spectralSize _ _ from Real.sqrt_nonneg _) hx.1.le)]
  apply (div_le_iff₀ hx.1).mpr
  linarith only [hs,h]

theorem two_mark_estimate {s x : ℝ} (hs : 0 < s) (hs' : s ≤ 5) (hx : 0 < x) :
    spectralSize s (stepDiff x (stepDiff s B))/x ≤ 5*s*‖B2vec‖ := by
  have hh := spectralSize_easy hs.le hs' ((B_bounded.step s).step x) (memLp_step (memLp_step B_memLp s) x)
  rw [← diffL_eq_step (memLp_step B_memLp s),← diffL_eq_step B_memLp] at hh
  change spectralSize s (stepDiff x (stepDiff s B)) ≤ 5*‖diffL x (diffL s Bvec)‖ at hh
  have h := orbit_double_difference Bvec_slope B1vec_slope x s
  rw [abs_of_nonneg hs.le,abs_of_nonneg hx.le] at h
  apply (div_le_iff₀ hx).mpr
  nlinarith only [hh,h]

theorem two_mark_inner_integrable {s : ℝ} (hs : 0 < s) (hs' : s ≤ 5) :
    IntegrableOn (fun x ↦ spectralSize s (stepDiff x (stepDiff s B))/x) (Ioo 0 s) := by
  apply (integrable_const (5*s*‖B2vec‖)).mono'
    (two_value_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
  change ‖spectralSize s (stepDiff x (stepDiff s B))/x‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (show 0 ≤ spectralSize _ _ from Real.sqrt_nonneg _) hx.1.le)]
  exact two_mark_estimate hs hs' hx.1

theorem integrated_two_measurable : Measurable (fun s ↦
    ∫ x in Ioo (0:ℝ) s, spectralSize s (stepDiff x (stepDiff s B))/x) := by
  let U : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1}
  have hm : MeasurableSet U := (measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst)
  have h := (two_value_meas.indicator hm).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ)) |>.measurable
  convert h using 1
  funext s
  rw [← integral_indicator measurableSet_Ioo]
  congr 1

theorem two_mark_outer_integrable :
    IntegrableOn (fun s ↦ s^(-(17/12):ℝ)/s *
      ∫ x in Ioo 0 s, spectralSize s (stepDiff x (stepDiff s B))/x) (Ioo 0 5) := by
  have hi : IntegrableOn (fun s : ℝ ↦ s^(-(5/12):ℝ)) (Ioo 0 5) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ) < 5)).mpr (by norm_num)
  apply (hi.const_mul (5*‖B2vec‖)).mono'
    (((measurable_id.pow_const (-(17/12):ℝ)).div measurable_id).mul integrated_two_measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
  let g := fun x ↦ spectralSize s (stepDiff x (stepDiff s B))/x
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 s)] g :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun x hx ↦ div_nonneg (Real.sqrt_nonneg _) hx.1.le)
  have hG : (∫ x in Ioo 0 s, g x) ≤ (5*s*‖B2vec‖)*s := by
    calc
      _ ≤ ∫ _ : ℝ in Ioo 0 s, 5*s*‖B2vec‖ := integral_mono_of_nonneg hn (integrable_const _)
        ((ae_restrict_mem measurableSet_Ioo).mono (fun x hx ↦ two_mark_estimate hs.1 hs.2.le hx.1))
      _ = _ := by simp [Measure.real,Real.volume_Ioo,hs.1.le,smul_eq_mul,mul_comm]
  have hp := Real.rpow_pos_of_pos hs.1 (-(17/12):ℝ)
  have hd := (div_pos hp hs.1).le
  change ‖s^(-(17/12):ℝ)/s*(∫ x in Ioo 0 s, g x)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hd (integral_nonneg_of_ae hn))]
  calc
    _ ≤ (s^(-(17/12):ℝ)/s)*((5*s*‖B2vec‖)*s) := mul_le_mul_of_nonneg_left hG hd
    _ = 5*‖B2vec‖*(s^(-(17/12):ℝ)*s) := by field_simp [hs.1.ne']
    _ = _ := by rw [← Real.rpow_add_one hs.1.ne']; norm_num

end Fit
end AquilaSpline
