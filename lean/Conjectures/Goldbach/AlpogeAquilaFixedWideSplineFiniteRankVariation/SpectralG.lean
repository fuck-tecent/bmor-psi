import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.ProfileG
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.OrderedIntegrals
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SplineOuter

section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline
namespace FiniteWideG

theorem tightLocalError_mono {s h : ℝ} (hs : 0 ≤ s) (hsh : s ≤ h) :
    tightLocalError (Fit.eps * s) ≤ tightLocalError (Fit.eps * h) := by
  have he : 0 ≤ Fit.eps := Fit.eps_pos.le
  have h1 : Fit.eps * s ≤ Fit.eps * h := mul_le_mul_of_nonneg_left hsh he
  have h0 : 0 ≤ Fit.eps * s := mul_nonneg he hs
  have hr : (Fit.eps * s) ^ (3 / 4 : ℝ) ≤ (Fit.eps * h) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow h0 h1 (by norm_num)
  have hr0 : 0 ≤ (Fit.eps * s) ^ (3 / 4 : ℝ) := Real.rpow_nonneg h0 _
  have hr2 : ((Fit.eps * s) ^ (3 / 4 : ℝ)) ^ 2 ≤ ((Fit.eps * h) ^ (3 / 4 : ℝ)) ^ 2 :=
    (sq_le_sq₀ hr0 (Real.rpow_nonneg (h0.trans h1) _)).mpr hr
  unfold tightLocalError
  linarith only [h1, hr, hr2]

theorem test_step_G {m : ℕ} {R : ℝ} {f : ℝ → ℝ}
    (hf : intervalTest f (R / 2 - widthG R) (R / 2 + widthG R))
    (hr : reflects m R f) {v : ℝ} (hv : 0 ≤ v) :
    intervalTest (stepDiff v f) ((R - v) / 2 - widthG (R - v)) ((R - v) / 2 + widthG (R - v)) ∧
      reflects (m + 1) (R - v) (stepDiff v f) := by
  refine ⟨⟨hf.field.step _, ?_⟩, reflects_step hr _⟩
  rw [show (R - v) / 2 - widthG (R - v) = R / 2 - widthG R - v by unfold widthG; ring,
    show (R - v) / 2 + widthG (R - v) = R / 2 + widthG R by unfold widthG; ring]
  exact step_support hv hf.support

theorem tightSpectralSize_measurable {α : Type*} [MeasurableSpace α] {s : α → ℝ} (hs : Measurable s)
    {f : α → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun a ↦ tightSpectralSize (s a) (f a)) := by
  have hm : Measurable (fun p : (α × ℝ) × ℝ ↦ unitQ p.2 * f p.1.1 (p.1.2 + s p.1.1 * p.2)) :=
    (unitQ_measurable.comp measurable_snd).mul (hf.comp
      ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).add
        ((hs.comp (measurable_fst.comp measurable_fst)).mul measurable_snd))))
  have hI : Measurable (fun p : α × ℝ ↦ ∫ z : ℝ, unitQ z * f p.1 (p.2 + s p.1 * z)) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  have hV : Measurable (fun p : α × ℝ ↦ spectralValue (s p.1) (f p.1) p.2) := hf.sub hI
  have hvSq := (hV.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ)) |>.measurable
  have hfSq := (hf.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ)) |>.measurable
  have hcs : Measurable (fun a ↦ Fit.eps * s a) := measurable_const.mul hs
  have hrp : Measurable (fun a ↦ (Fit.eps * s a) ^ (3 / 4 : ℝ)) := hcs.pow_const (3 / 4 : ℝ)
  have hd : Measurable (fun a ↦ tightLocalError (Fit.eps * s a)) :=
    ((measurable_const.add (measurable_const.mul hcs)).add (measurable_const.mul hrp)).add
      (measurable_const.mul (hrp.pow_const 2))
  exact Real.continuous_sqrt.measurable.comp (hvSq.add (hd.mul hfSq))

theorem tightSpectralSize_gauge (s : ℝ) {f : ℝ → ℝ} (hb : boundedField f) (hf : MemLp f 2) :
    tightSpectralSize s f = energyGauge (spectralMap s) (tightLocalError (Fit.eps * s)) (hf.toLp f) := by
  rw [tightSpectralSize, energyGauge, spectralMap_corr hb hf, ← Fit.sqLine_norm hf]
  rfl

theorem tightSpectralSize_easy {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 5) {f : ℝ → ℝ}
    (hb : boundedField f) (hf : MemLp f 2) : tightSpectralSize s f ≤ 5 * ‖hf.toLp f‖ := by
  have hc : 0 ≤ Fit.eps * s := mul_nonneg Fit.eps_pos.le hs
  have hl : Fit.eps * s ≤ 1 := by unfold Fit.eps; linarith
  have hd : 0 ≤ tightLocalError (Fit.eps * s) := tightLocalError_nonneg hc
  have hu : (Fit.eps * s) ^ (3 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hc hl (by norm_num)
  have hu0 : 0 ≤ (Fit.eps * s) ^ (3 / 4 : ℝ) := Real.rpow_nonneg hc _
  have hu2 : ((Fit.eps * s) ^ (3 / 4 : ℝ)) ^ 2 ≤ 1 := by nlinarith only [hu, hu0]
  have hc1 : Fit.eps * s ≤ 1 / 1000 := by unfold Fit.eps; linarith
  have hle : tightLocalError (Fit.eps * s) ≤ 21 := by
    have hq : (Fit.eps * s) ^ (3 / 4 : ℝ) ≤ 1 / 10 := by
      have h3 := Real.rpow_le_rpow hc hc1 (by norm_num : (0 : ℝ) ≤ 3 / 4)
      have h4 : (1 / 1000 : ℝ) ^ (3 / 4 : ℝ) ≤ 1 / 10 :=
        three_quarters_le (by norm_num) (by norm_num) (by norm_num)
      exact h3.trans h4
    have hq2 : ((Fit.eps * s) ^ (3 / 4 : ℝ)) ^ 2 ≤ 1 / 100 := by nlinarith only [hq, hu0]
    unfold tightLocalError
    nlinarith only [hc1, hq, hq2]
  rw [tightSpectralSize_gauge _ hb hf]
  apply (energyGauge_le _ hd (spectralMap_norm s) _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (Real.sqrt_le_iff).mpr
  constructor
  · norm_num
  · linarith only [hle]

def tightOneField (x : ℝ) : ℝ := tightSpectralSize 5 (stepDiff x G) / x

def tightTwoField (s x : ℝ) : ℝ := tightSpectralSize s (stepDiff x (stepDiff s G)) / x

def tightLastField (s : ℝ) : ℝ := s ^ (-(17 / 12) : ℝ) / s * ∫ x in Ioo 0 s, tightTwoField s x

def spectralNoneG : ℝ := tightWeightBound 5 G

def spectralOneG : ℝ :=
  Fit.spectrumConstant * (5 : ℝ) ^ (-(17 / 12) : ℝ) * ∫ x in Ioo 0 5, tightOneField x

def spectralTwoG : ℝ :=
  Fit.spectrumConstant * ∫ s in Ioo 0 5, tightLastField s

theorem tightOneField_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tightOneField x :=
  div_nonneg (tightSpectralSize_nonneg _ _) hx

theorem tightTwoField_nonneg (s : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tightTwoField s x :=
  div_nonneg (tightSpectralSize_nonneg _ _) hx

theorem tightLastField_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ tightLastField s :=
  mul_nonneg (div_nonneg (Real.rpow_nonneg hs _) hs) (integral_nonneg_of_ae
    ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono (fun x hx ↦ tightTwoField_nonneg s hx.1.le)))

theorem tight_one_value_meas (s : ℝ) : Measurable (fun x ↦ tightSpectralSize s (stepDiff x G) / x) := by
  apply Measurable.div _ measurable_id
  apply tightSpectralSize_measurable measurable_const
  exact (G_continuous.measurable.comp measurable_snd).sub
    (G_continuous.measurable.comp (measurable_snd.add measurable_fst))

theorem tight_double_value_meas {f : ℝ → ℝ} (hfm : Measurable f) :
    Measurable (fun p : ℝ × ℝ ↦ tightSpectralSize p.1 (stepDiff p.2 (stepDiff p.1 f)) / p.2) := by
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ stepDiff p.1.1 f p.2) :=
    (hfm.comp measurable_snd).sub
      (hfm.comp (measurable_snd.add (measurable_fst.comp measurable_fst)))
  have hn : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ (p.1, p.2 + p.1.2)) :=
    measurable_fst.prodMk (measurable_snd.add (measurable_snd.comp measurable_fst))
  have hf : Measurable (Function.uncurry (fun p : ℝ × ℝ ↦ stepDiff p.2 (stepDiff p.1 f))) :=
    hm.sub (hm.comp hn)
  exact (tightSpectralSize_measurable (s := Prod.fst)
    (f := fun p : ℝ × ℝ ↦ stepDiff p.2 (stepDiff p.1 f)) measurable_fst hf).div measurable_snd

theorem tight_two_value_meas :
    Measurable (fun p : ℝ × ℝ ↦ tightSpectralSize p.1 (stepDiff p.2 (stepDiff p.1 G)) / p.2) :=
  tight_double_value_meas G_continuous.measurable

theorem tight_one_mark_integrable : IntegrableOn tightOneField (Ioo 0 5) := by
  apply (integrable_const (5 * ‖G1vec‖)).mono' (tight_one_value_meas 5).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
  have hs := tightSpectralSize_easy (by norm_num : (0 : ℝ) ≤ 5) le_rfl (G_bounded.step x) (memLp_step G_memLp x)
  rw [← diffL_eq_step G_memLp] at hs
  change tightSpectralSize 5 (stepDiff x G) ≤ 5 * ‖diffL x Gvec‖ at hs
  have h := orbitSlope_difference_bound Gvec_slope x
  rw [abs_of_nonneg hx.1.le] at h
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (tightSpectralSize_nonneg _ _) hx.1.le)]
  apply (div_le_iff₀ hx.1).mpr
  linarith only [hs, h]

theorem tight_two_mark_estimate {s x : ℝ} (hs : 0 < s) (hs' : s ≤ 5) (hx : 0 < x) :
    tightTwoField s x ≤ 5 * s * ‖G2vec‖ := by
  have hh := tightSpectralSize_easy hs.le hs' ((G_bounded.step s).step x) (memLp_step (memLp_step G_memLp s) x)
  rw [← diffL_eq_step (memLp_step G_memLp s), ← diffL_eq_step G_memLp] at hh
  change tightSpectralSize s (stepDiff x (stepDiff s G)) ≤ 5 * ‖diffL x (diffL s Gvec)‖ at hh
  have h := orbit_double_difference Gvec_slope G1vec_slope x s
  rw [abs_of_nonneg hs.le, abs_of_nonneg hx.le] at h
  apply (div_le_iff₀ hx).mpr
  nlinarith only [hh, h]

theorem tight_two_mark_inner_integrable {s : ℝ} (hs : 0 < s) (hs' : s ≤ 5) :
    IntegrableOn (tightTwoField s) (Ioo 0 s) := by
  apply (integrable_const (5 * s * ‖G2vec‖)).mono'
    (tight_two_value_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
  change ‖tightTwoField s x‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (tightTwoField_nonneg s hx.1.le)]
  exact tight_two_mark_estimate hs hs' hx.1

theorem tight_integrated_two_measurable : Measurable (fun s ↦ ∫ x in Ioo (0 : ℝ) s, tightTwoField s x) := by
  let U : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1}
  have hm : MeasurableSet U := (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst)
  have h := (tight_two_value_meas.indicator hm).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ)) |>.measurable
  convert h using 1
  funext s
  rw [← integral_indicator measurableSet_Ioo]
  congr 1

theorem tight_two_mark_outer_integrable : IntegrableOn tightLastField (Ioo 0 5) := by
  have hi : IntegrableOn (fun s : ℝ ↦ s ^ (-(5 / 12) : ℝ)) (Ioo 0 5) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 5)).mpr (by norm_num)
  apply (hi.const_mul (5 * ‖G2vec‖)).mono'
    (((measurable_id.pow_const (-(17 / 12) : ℝ)).div measurable_id).mul tight_integrated_two_measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
  let g := tightTwoField s
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 s)] g :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun x hx ↦ tightTwoField_nonneg s hx.1.le)
  have hG : (∫ x in Ioo 0 s, g x) ≤ (5 * s * ‖G2vec‖) * s := by
    calc
      _ ≤ ∫ _ : ℝ in Ioo 0 s, 5 * s * ‖G2vec‖ := integral_mono_of_nonneg hn (integrable_const _)
        ((ae_restrict_mem measurableSet_Ioo).mono (fun x hx ↦ tight_two_mark_estimate hs.1 hs.2.le hx.1))
      _ = _ := by simp [Measure.real, Real.volume_Ioo, hs.1.le, smul_eq_mul, mul_comm]
  have hp := Real.rpow_pos_of_pos hs.1 (-(17 / 12) : ℝ)
  have hd := (div_pos hp hs.1).le
  change ‖s ^ (-(17 / 12) : ℝ) / s * (∫ x in Ioo 0 s, g x)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hd (integral_nonneg_of_ae hn))]
  calc
    _ ≤ (s ^ (-(17 / 12) : ℝ) / s) * ((5 * s * ‖G2vec‖) * s) := mul_le_mul_of_nonneg_left hG hd
    _ = 5 * ‖G2vec‖ * (s ^ (-(17 / 12) : ℝ) * s) := by field_simp [hs.1.ne']
    _ = _ := by rw [← Real.rpow_add_one hs.1.ne']; norm_num

theorem tight_ordered_floor (h : tightFloorEstimate) :
    floorTotal 0 1 profileG ≤ ENNReal.ofReal (tightWeightBound 5 G) +
      markIntegral 5 (fun x ↦ ENNReal.ofReal (tightWeightBound 5 (stepDiff x G))) +
      markIntegral 5 (fun s ↦ markIntegral s (fun x ↦ ENNReal.ofReal (tightWeightBound s (stepDiff x (stepDiff s G))))) := by
  let W := Fit.eps * 5
  have hW : W = 1 / 1000 := by norm_num [W, Fit.eps]
  have h0 := floorTotal_two_small (W := W) (by rw [hW]; norm_num) (by rw [hW]; norm_num)
    profileG_contDiff.continuous.measurable
  have htest : intervalTest (Fit.physical G) ((1 : ℝ) / 2 - widthG 1) ((1 : ℝ) / 2 + widthG 1) := profileG_test
  have hprof : reflects 0 1 (Fit.physical G) := profileG_reflects
  have none := h 0 1 5 G (by norm_num) le_rfl (by norm_num) le_rfl htest hprof
  let L := fun v ↦ floorTotal W (1 - v) (stepDiff v profileG)
  let M := fun w v ↦ floorTotal w (1 - v - w) (stepDiff w (stepDiff v profileG))
  have he : (∫⁻ w in Ioo 0 W, ∫⁻ v in Ioo 0 w, ENNReal.ofReal v⁻¹ * ENNReal.ofReal w⁻¹ * M w v) =
    markIntegral W (fun w ↦ markIntegral w (M w)) := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro w _
    change (∫⁻ v in Ioo 0 w, ENNReal.ofReal v⁻¹ * ENNReal.ofReal w⁻¹ * M w v) =
      ENNReal.ofReal w⁻¹ * ∫⁻ v in Ioo 0 w, ENNReal.ofReal v⁻¹ * M w v
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro v
    ring
  apply h0.trans
  change floorTotal W 1 profileG + markIntegral W L + _ ≤ _
  rw [he]
  apply add_le_add (add_le_add none ?_) ?_
  · rw [show W = Fit.eps * 5 from rfl, markIntegral_scale Fit.eps_pos]
    apply markIntegral_mono
    intro x hx
    have hv0 := mul_nonneg Fit.eps_pos.le hx.1.le
    have hv1 := mul_le_mul_of_nonneg_left hx.2.le Fit.eps_pos.le
    have hs := test_step_G htest hprof hv0
    rw [Fit.physical_step] at hs
    change floorTotal (Fit.eps * 5) (1 - Fit.eps * x) (stepDiff (Fit.eps * x) (Fit.physical G)) ≤ _
    rw [Fit.physical_step]
    exact h 1 _ 5 _ (by norm_num [Fit.eps] at hv1 ⊢; linarith) (by linarith) (by norm_num) le_rfl hs.1 hs.2
  · rw [show W = Fit.eps * 5 from rfl, markIntegral_scale Fit.eps_pos]
    apply markIntegral_mono
    intro s hs
    rw [markIntegral_scale Fit.eps_pos]
    apply markIntegral_mono
    intro x hx
    have hxp := mul_nonneg Fit.eps_pos.le hx.1.le
    have hsp := mul_nonneg Fit.eps_pos.le hs.1.le
    have hvx := mul_le_mul_of_nonneg_left (hx.2.le.trans hs.2.le) Fit.eps_pos.le
    have hvs := mul_le_mul_of_nonneg_left hs.2.le Fit.eps_pos.le
    have h1 := test_step_G htest hprof hxp
    have h2 := test_step_G h1.1 h1.2 hsp
    rw [Fit.physical_step, Fit.physical_step, Fit.step_comm G s x] at h2
    change floorTotal (Fit.eps * s) (1 - Fit.eps * x - Fit.eps * s)
      (stepDiff (Fit.eps * s) (stepDiff (Fit.eps * x) (Fit.physical G))) ≤ _
    rw [Fit.physical_step, Fit.physical_step, Fit.step_comm G s x]
    exact h 2 _ s _ (by norm_num [Fit.eps] at hvx hvs ⊢; linarith) (by linarith)
      hs.1 hs.2.le h2.1 h2.2

theorem tight_marks_size_real {t s : ℝ} (hs : 0 < s) (F : ℝ → ℝ → ℝ)
    (hi : IntegrableOn (fun x ↦ tightSpectralSize s (F x) / x) (Ioo 0 t)) :
    markIntegral t (fun x ↦ ENNReal.ofReal (tightWeightBound s (F x))) =
      ENNReal.ofReal (Fit.spectrumConstant * s ^ (-(17 / 12) : ℝ) * (∫ x in Ioo 0 t, tightSpectralSize s (F x) / x)) := by
  let C := Fit.spectrumConstant * s ^ (-(17 / 12) : ℝ)
  have he (x : ℝ) : tightWeightBound s (F x) / x = C * (tightSpectralSize s (F x) / x) := by
    unfold tightWeightBound C; ring
  have hI : IntegrableOn (fun x ↦ tightWeightBound s (F x) / x) (Ioo 0 t) := by
    simp_rw [he]
    exact hi.const_mul C
  rw [markIntegral_real _ (fun x _ ↦ tightWeightBound_nonneg hs _) hI]
  simp_rw [he]
  rw [integral_const_mul]

theorem tight_marks_two_real :
    markIntegral 5 (fun s ↦ markIntegral s (fun x ↦ ENNReal.ofReal (tightWeightBound s (stepDiff x (stepDiff s G))))) =
      ENNReal.ofReal spectralTwoG := by
  let L := fun s ↦ Fit.spectrumConstant * s ^ (-(17 / 12) : ℝ) * (∫ x in Ioo 0 s, tightTwoField s x)
  have he (s : ℝ) : L s / s = Fit.spectrumConstant * tightLastField s := by
    unfold L tightLastField; ring
  have hL (s : ℝ) (hs : s ∈ Ioo 0 5) : 0 ≤ L s := by
    apply mul_nonneg (mul_nonneg Fit.spectrumConstant_pos.le (Real.rpow_nonneg hs.1.le _))
    exact integral_nonneg_of_ae ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono
      (fun x hx ↦ tightTwoField_nonneg s hx.1.le))
  have hI : IntegrableOn (fun s ↦ L s / s) (Ioo 0 5) := by
    simp_rw [he]
    exact tight_two_mark_outer_integrable.const_mul _
  calc
    _ = markIntegral 5 (fun s ↦ ENNReal.ofReal (L s)) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro s hs
      exact congrArg (ENNReal.ofReal s⁻¹ * ·)
        (tight_marks_size_real hs.1 (fun x ↦ stepDiff x (stepDiff s G)) (tight_two_mark_inner_integrable hs.1 hs.2.le))
    _ = _ := by
      rw [markIntegral_real L hL hI]
      simp_rw [he]
      rw [integral_const_mul]
      rfl

theorem tight_variation_le_spectrum_G (hg : Fit.eventEstimate) :
    ∑' k, variation 1 profileG k ≤ spectralNoneG + spectralOneG + spectralTwoG := by
  have h1 : markIntegral 5 (fun x ↦ ENNReal.ofReal (tightWeightBound 5 (stepDiff x G))) =
      ENNReal.ofReal spectralOneG :=
    tight_marks_size_real (by norm_num) (fun x ↦ stepDiff x G) tight_one_mark_integrable
  have h0 : 0 ≤ spectralNoneG := tightWeightBound_nonneg (by norm_num) G
  have ho1 : 0 ≤ spectralOneG :=
    mul_nonneg (mul_nonneg Fit.spectrumConstant_pos.le (Real.rpow_nonneg (by norm_num) _))
      (integral_nonneg_of_ae ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono
        (fun x hx ↦ tightOneField_nonneg hx.1.le)))
  have ho2 : 0 ≤ spectralTwoG :=
    mul_nonneg Fit.spectrumConstant_pos.le
      (integral_nonneg_of_ae ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono
        (fun s hs ↦ tightLastField_nonneg hs.1.le)))
  have hm := tight_ordered_floor (tight_floor_from_event hg)
  rw [h1, tight_marks_two_real] at hm
  change floorTotal 0 1 profileG ≤ ENNReal.ofReal spectralNoneG + ENNReal.ofReal spectralOneG +
    ENNReal.ofReal spectralTwoG at hm
  rw [← ENNReal.ofReal_add h0 ho1, ← ENNReal.ofReal_add (add_nonneg h0 ho1) ho2] at hm
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rwa [floorTotal_original zero_lt_one profileG_contDiff,
    ENNReal.toReal_ofReal (add_nonneg (add_nonneg h0 ho1) ho2)] at hh

def tightNodeSize (l h : ℝ) (f : RealL2) : ℝ :=
  energyGauge (spectralMap l) (tightLocalError (Fit.eps * h)) f

def tightInnerNodes (n : ℕ) (l h s : ℝ) : ℝ :=
  Mesh.hatSum n (fun j ↦ tightNodeSize l h (diffL (s * (j : ℝ) / ((n : ℝ) + 1)) (diffL s Gvec)))

def tightOneNodes (n : ℕ) (s : ℝ) : ℝ :=
  Mesh.hatSum n (fun j ↦ tightNodeSize s s (diffL (s * (j : ℝ) / ((n : ℝ) + 1)) Gvec))

def tightInnerLoss (n : ℕ) (h : ℝ) : ℝ :=
  tightNodeOp h * h ^ 2 * min (2 * ‖G2vec‖) (variationNumberG * Real.sqrt h) * Mesh.hatLoss n

def tightOuterLoss (n : ℕ) (l h : ℝ) : ℝ :=
  tightNodeOp h * ‖G2vec‖ * (h - l) ^ 2 / 8 *
    Mesh.hatSum n (fun j ↦ 1 + (Fit.nodeFrac n j) ^ 2 + (1 + Fit.nodeFrac n j) ^ 2)

def tightTwoInner (s : ℝ) : ℝ := ∫ x in Ioo (0 : ℝ) s, tightTwoField s x

theorem tightNodeSize_nonneg (l h : ℝ) (f : RealL2) : 0 ≤ tightNodeSize l h f := Real.sqrt_nonneg _

theorem tightNodeSize_zero (l h : ℝ) : tightNodeSize l h 0 = 0 := by simp [tightNodeSize, energyGauge]

theorem tightNodeSize_le {h : ℝ} (hh : 0 ≤ h) (l : ℝ) (f : RealL2) :
    tightNodeSize l h f ≤ tightNodeOp h * ‖f‖ := by
  simpa only [tightNodeSize, tightNodeOp, show (2 : ℝ) ^ 2 = 4 by norm_num] using
    energyGauge_le _ (tightLocalError_nonneg (mul_nonneg Fit.eps_pos.le hh)) (spectralMap_norm l) f

theorem tightInnerNodes_nonneg (n : ℕ) (l h s : ℝ) : 0 ≤ tightInnerNodes n l h s :=
  Mesh.hatSum_nonneg _ (fun _ ↦ tightNodeSize_nonneg _ _ _)

theorem tightOuterLoss_nonneg (n : ℕ) (l h : ℝ) : 0 ≤ tightOuterLoss n l h := by
  have hw := Mesh.hatSum_nonneg n (V := fun j ↦ 1 + (Fit.nodeFrac n j) ^ 2 + (1 + Fit.nodeFrac n j) ^ 2)
    (fun _ ↦ by positivity)
  unfold tightOuterLoss tightNodeOp
  positivity

theorem tightInnerLoss_nonneg (n : ℕ) (h : ℝ) : 0 ≤ tightInnerLoss n h := by
  have hv : 0 ≤ variationNumberG := Finset.sum_nonneg (fun i _ ↦ abs_nonneg _)
  have ht := Mesh.hatLoss_nonneg n
  unfold tightInnerLoss tightNodeOp
  positivity

theorem tightTwoInner_nonneg {s : ℝ} : 0 ≤ tightTwoInner s :=
  integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioo).mono (fun _ hx ↦ tightTwoField_nonneg s hx.1.le))

theorem tightNodeSize_chord {l h a b v K : ℝ} (hh : 0 ≤ h) {F P : ℝ → RealL2}
    (hq : quadError F P K) (hab : a < b) (hv : v ∈ Icc (0 : ℝ) 1) :
    tightNodeSize l h (F (a + v * (b - a))) ≤
      (1 - v) * tightNodeSize l h (F a) + v * tightNodeSize l h (F b) +
        tightNodeOp h * K * (b - a) ^ 2 * v * (1 - v) / 2 := by
  have hd := sub_pos.mpr hab
  have hx : a + v * (b - a) ∈ Icc a b := ⟨by nlinarith only [mul_nonneg hv.1 hd.le],
    by nlinarith only [mul_nonneg (sub_nonneg.mpr hv.2) hd.le]⟩
  have H := energyGauge_chord _ (tightLocalError_nonneg (mul_nonneg Fit.eps_pos.le hh))
    (spectralMap_norm l) hq hab hx
  have he1 : (b - (a + v * (b - a))) / (b - a) = 1 - v := by field_simp; ring
  have he2 : ((a + v * (b - a)) - a) / (b - a) = v := by field_simp; ring
  simp only [he1, he2, show (2 : ℝ) ^ 2 = 4 by norm_num] at H
  exact H.trans_eq (by dsimp only [tightNodeSize, tightNodeOp]; ring)

theorem tightNodeSize_scale {l s h : ℝ} (hl : 0 < l) (hls : l ≤ s) (hsh : s ≤ h) {f : ℝ → ℝ}
    (hb : boundedField f) (hf : MemLp f 2) (hcap : ∃ R : ℝ, ∀ x, R ≤ x → f x = 0) :
    tightSpectralSize s f ≤ (s / l) ^ (3 / 4 : ℝ) * tightNodeSize l h (hf.toLp f) := by
  let r := (s / l) ^ (3 / 4 : ℝ)
  have hr : 1 ≤ r := Real.one_le_rpow ((one_le_div hl).mpr hls) (by norm_num)
  have hs : 0 ≤ s := hl.le.trans hls
  have hnorm := spectralMap_window_le hl hls hb hf hcap
  have he := tightLocalError_mono hs hsh
  have he1 : 0 ≤ tightLocalError (Fit.eps * s) := tightLocalError_nonneg (mul_nonneg Fit.eps_pos.le hs)
  have he2 : 0 ≤ tightLocalError (Fit.eps * h) := tightLocalError_nonneg (mul_nonneg Fit.eps_pos.le (hs.trans hsh))
  rw [tightSpectralSize_gauge _ hb hf]
  change _ ≤ r * tightNodeSize l h _
  apply (sq_le_sq₀ (energyGauge_nonneg _ _ _) (mul_nonneg (zero_le_one.trans hr) (tightNodeSize_nonneg _ _ _))).mp
  rw [energyGauge_sq _ he1, mul_pow, tightNodeSize, energyGauge_sq _ he2, mul_add, ← mul_pow]
  apply add_le_add ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (zero_le_one.trans hr) (norm_nonneg _))).2 hnorm)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply he.trans
  exact le_mul_of_one_le_left he2 (by nlinarith only [hr, sq_nonneg (r - 1)])

theorem G_upperCap : ∃ R : ℝ, ∀ x, R ≤ x → G x = 0 := ⟨15, fun _ h ↦ G_right h⟩

theorem tight_nodeTwo_scale {l s h : ℝ} (hl : 0 < l) (hls : l ≤ s) (hsh : s ≤ h) (x : ℝ) :
    tightSpectralSize s (stepDiff x (stepDiff s G)) ≤
      (s / l) ^ (3 / 4 : ℝ) * tightNodeSize l h (diffL x (diffL s Gvec)) := by
  have H := tightNodeSize_scale hl hls hsh ((G_bounded.step s).step x) (memLp_step (memLp_step G_memLp s) x)
    (Fit.upperCap_step (Fit.upperCap_step G_upperCap s) x)
  simpa only [Gvec, diffL_eq_step] using H

theorem tight_nodeOne_exact (s x : ℝ) :
    tightSpectralSize s (stepDiff x G) = tightNodeSize s s (diffL x Gvec) := by
  rw [tightSpectralSize_gauge _ (G_bounded.step _) (memLp_step G_memLp x), Gvec, diffL_eq_step]
  rfl

theorem differenceCurvature_le_G {s h : ℝ} (hs : 0 ≤ s) (hsh : s ≤ h) :
    ‖diffL s G2vec‖ ≤ min (2 * ‖G2vec‖) (variationNumberG * Real.sqrt h) := by
  apply le_min
  · simpa [diffL, translateL_norm, two_mul] using norm_sub_le G2vec (translateL s G2vec)
  · have h := curvature_diff_nonneg_G s hs
    exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsh) (Finset.sum_nonneg (fun i _ ↦ abs_nonneg _)))

theorem tight_nodeDouble_derivative {l h v s : ℝ} (hh : 0 ≤ h) (hv : 0 ≤ v) (hs : 0 ≤ s) :
    tightNodeSize l h (diffL v (diffL s Gvec)) ≤ v * s * tightNodeSize l h G2vec := by
  have h0 := orbit_double_difference Gvec_slope G1vec_slope v s
  have h1 := orbit_double_difference (orbitSlope_spectral Gvec_slope l) (orbitSlope_spectral G1vec_slope l) v s
  simp only [abs_of_nonneg hv, abs_of_nonneg hs] at h0 h1
  have hd := tightLocalError_nonneg (mul_nonneg Fit.eps_pos.le hh)
  apply (sq_le_sq₀ (tightNodeSize_nonneg _ _ _) (mul_nonneg (mul_nonneg hv hs) (tightNodeSize_nonneg _ _ _))).mp
  simp only [tightNodeSize, energyGauge_sq _ hd, spectral_diff, mul_pow, mul_add]
  have he1 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hv hs) (norm_nonneg _))).2 h1
  have he0 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hv hs) (norm_nonneg _))).2 h0
  simp only [mul_pow] at he0 he1
  nlinarith only [he1, mul_le_mul_of_nonneg_left he0 hd]

theorem tight_oneDimHat (n : ℕ) {s l h r : ℝ} (hs : 0 < s) (hh : 0 ≤ h) (hr : 0 ≤ r)
    {u v w : RealL2} (h1 : orbitSlope u v) (h2 : orbitSlope v w) {F : ℝ → ℝ}
    (hF : ∀ x, 0 ≤ F x) (hb : ∀ x, F x ≤ r * tightNodeSize l h (diffL x u)) :
    (∫ x in Ioo 0 s, F x / x) ≤ r * (Mesh.hatSum n (fun j ↦ tightNodeSize l h (diffL (s * (j : ℝ) / ((n : ℝ) + 1)) u)) +
      tightNodeOp h * s ^ 2 * ‖w‖ * Mesh.hatLoss n) := by
  let N := (n : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  let V := fun j : ℕ ↦ tightNodeSize l h (diffL (s * (j : ℝ) / N) u)
  have hz : r * V 0 = 0 := by simp [V, diffL, translateL_zero, tightNodeSize_zero]
  have hOp : 0 ≤ tightNodeOp h := Real.sqrt_nonneg _
  have hK : 0 ≤ r * (tightNodeOp h * s ^ 2 * ‖w‖) := by positivity
  rw [Mesh.unitScale hs]
  apply (Mesh.hat_rule n (F := fun t ↦ F (s * t)) (V := fun j ↦ r * V j)
    (fun _ ↦ hF _) (fun _ ↦ mul_nonneg hr (tightNodeSize_nonneg _ _ _)) hz hK ?_).trans_eq
  · rw [Mesh.hatSum_mul]
    dsimp only [V, N]
    ring
  · intro i _ t ht
    let a := (i : ℝ) / N
    let b := ((i : ℝ) + 1) / N
    have hab : a < b := (div_lt_div_iff_of_pos_right hN).2 (by linarith)
    have he : (i + t) / N = a + t * (b - a) := by dsimp only [a, b]; ring
    have he2 : b - a = 1 / N := by dsimp only [a, b]; ring
    have hc := tightNodeSize_chord (l := l) hh (orbit_diff_quad h1 h2 s) hab ht
    rw [← he, he2] at hc
    change F (s * ((i + t) / N)) ≤ _
    apply (hb _).trans ((mul_le_mul_of_nonneg_left hc hr).trans_eq ?_)
    simp only [V, a, b, Nat.cast_add, Nat.cast_one, ← mul_div_assoc]
    rw [show (n : ℝ) + 1 = N from rfl, div_pow]
    simp only [one_pow]
    ring

theorem tight_oneInner_mesh (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ x in Ioo 0 s, tightSpectralSize s (stepDiff x G) / x) ≤
      tightOneNodes n s + tightNodeOp s * s ^ 2 * ‖G2vec‖ * Mesh.hatLoss n := by
  have H := tight_oneDimHat (l := s) (h := s) (r := 1) n hs hs.le zero_le_one Gvec_slope G1vec_slope
    (F := fun x ↦ tightSpectralSize s (stepDiff x G)) (fun _ ↦ Real.sqrt_nonneg _)
    (fun x ↦ by rw [one_mul, tight_nodeOne_exact])
  simpa only [one_mul, tightOneNodes] using H

theorem tight_twoInner_mesh (n : ℕ) {l s h : ℝ} (hl : 0 < l) (hls : l ≤ s) (hsh : s ≤ h) :
    tightTwoInner s ≤ (s / l) ^ (3 / 4 : ℝ) * (tightInnerNodes n l h s + tightInnerLoss n h) := by
  have hs := hl.trans_le hls
  have hh := hs.le.trans hsh
  have hr := Real.rpow_nonneg (div_nonneg hs.le hl.le) (3 / 4 : ℝ)
  have H := tight_oneDimHat n hs hh hr (orbitSlope_diff Gvec_slope s) (orbitSlope_diff G1vec_slope s)
    (F := fun x ↦ tightSpectralSize s (stepDiff x (stepDiff s G))) (fun _ ↦ Real.sqrt_nonneg _)
    (tight_nodeTwo_scale hl hls hsh)
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ hr
  apply add_le_add le_rfl
  unfold tightInnerLoss
  apply mul_le_mul_of_nonneg_right _ (Mesh.hatLoss_nonneg n)
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hs.le hh).2 hsh) (Real.sqrt_nonneg _))
    (differenceCurvature_le_G hs.le hsh) (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))

theorem tight_innerNodes_chord (n : ℕ) {l h v : ℝ} (hh : 0 ≤ h) (hlh : l < h) (hv : v ∈ Icc (0 : ℝ) 1) :
    tightInnerNodes n l h (l + v * (h - l)) ≤
      (1 - v) * tightInnerNodes n l h l + v * tightInnerNodes n l h h + tightOuterLoss n l h := by
  let V := fun (s : ℝ) (j : ℕ) ↦ tightNodeSize l h (diffL (s * (j : ℝ) / ((n : ℝ) + 1)) (diffL s Gvec))
  let M := fun j ↦ 1 + (Fit.nodeFrac n j) ^ 2 + (1 + Fit.nodeFrac n j) ^ 2
  let C := tightNodeOp h * ‖G2vec‖ * (h - l) ^ 2 / 8
  have hvv : v * (1 - v) ≤ 1 / 4 := by nlinarith only [sq_nonneg (v - 1 / 2)]
  have hval (j : ℕ) : V (l + v * (h - l)) j ≤ (1 - v) * V l j + v * V h j + C * M j := by
    let b := Fit.nodeFrac n j
    obtain ⟨p, hp⟩ := orbit_double_quad Gvec_slope G1vec_slope b
    have hstep := tightNodeSize_chord (l := l) hh hp hlh hv
    have hP : 0 ≤ tightNodeOp h * ((1 + b ^ 2 + (1 + b) ^ 2) * ‖G2vec‖) * (h - l) ^ 2 / 2 := by
      unfold tightNodeOp; positivity
    have he (s : ℝ) : s * b = s * (j : ℝ) / ((n : ℝ) + 1) := by dsimp only [b, Fit.nodeFrac]; ring
    simp only [he] at hstep
    apply hstep.trans
    change _ ≤ (1 - v) * _ + v * _ + C * M j
    apply add_le_add le_rfl
    have H := mul_le_mul_of_nonneg_left hvv hP
    dsimp only [M, C]
    change _ ≤ tightNodeOp h * ‖G2vec‖ * (h - l) ^ 2 / 8 * (1 + b ^ 2 + (1 + b) ^ 2)
    linarith only [H]
  change Mesh.hatSum n (V _) ≤ _
  apply (Mesh.hatSum_mono n (fun j _ ↦ hval j)).trans_eq
  rw [Mesh.hatSum_add, Mesh.hatSum_add, Mesh.hatSum_mul, Mesh.hatSum_mul, Mesh.hatSum_mul]
  rfl

theorem tight_twoOuter_cell (n : ℕ) {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    let h := l * (1 + r)
    let e := tightInnerLoss n h + tightOuterLoss n l h
    (∫ s in Ioo l h, Mesh.outerField tightTwoInner s) ≤
      l ^ (-(17 / 12) : ℝ) * r * (Mesh.outerLeft (5 / 3) r * (tightInnerNodes n l h l + e) +
        Mesh.outerRight (5 / 3) r * (tightInnerNodes n l h h + e)) := by
  let h := l * (1 + r)
  have hlh : l < h := by dsimp [h]; nlinarith only [mul_pos hl hr]
  have he := add_nonneg (tightInnerLoss_nonneg n h) (tightOuterLoss_nonneg n l h)
  apply Mesh.outer_cell hl hr.le (add_nonneg (tightInnerNodes_nonneg _ _ _ _) he)
    (add_nonneg (tightInnerNodes_nonneg _ _ _ _) he) (fun _ _ ↦ tightTwoInner_nonneg)
  intro v hv
  let s := l * (1 + r * v)
  have hls : l ≤ s := by dsimp [s]; nlinarith only [mul_nonneg hl.le (mul_nonneg hr.le hv.1)]
  have hsh : s ≤ h := by dsimp [s, h]; nlinarith only [mul_nonneg hl.le (mul_nonneg hr.le (sub_nonneg.mpr hv.2))]
  have hsp : s / l = 1 + r * v := by dsimp [s]; field_simp
  have hss : s = l + v * (h - l) := by dsimp [s, h]; ring
  have hn := tight_innerNodes_chord n (hl.le.trans hlh.le) hlh hv
  rw [← hss] at hn
  have H := tight_twoInner_mesh n hl hls hsh
  rw [hsp] at H
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by nlinarith only [mul_nonneg hr.le hv.1]) _)
  change tightInnerNodes n l h s + tightInnerLoss n h ≤
    (1 - v) * (tightInnerNodes n l h l + (tightInnerLoss n h + tightOuterLoss n l h)) +
      v * (tightInnerNodes n l h h + (tightInnerLoss n h + tightOuterLoss n l h))
  calc
    tightInnerNodes n l h s + tightInnerLoss n h ≤
        ((1 - v) * tightInnerNodes n l h l + v * tightInnerNodes n l h h + tightOuterLoss n l h) + tightInnerLoss n h := by
      exact add_le_add hn le_rfl
    _ = (1 - v) * (tightInnerNodes n l h l + (tightInnerLoss n h + tightOuterLoss n l h)) +
        v * (tightInnerNodes n l h h + (tightInnerLoss n h + tightOuterLoss n l h)) := by ring

theorem tight_twoInner_small {l s h : ℝ} (hl : 0 < l) (hls : l ≤ s) (hsh : s ≤ h) :
    tightTwoInner s ≤ (s / l) ^ (3 / 4 : ℝ) * (s ^ 2 * tightNodeSize l h G2vec) := by
  have hs := hl.trans_le hls
  have hh := hs.le.trans hsh
  let q := (s / l) ^ (3 / 4 : ℝ)
  have hq : 0 ≤ q := Real.rpow_nonneg (div_nonneg hs.le hl.le) _
  calc
    _ ≤ ∫ _ : ℝ in Ioo 0 s, q * (s * tightNodeSize l h G2vec) := by
      refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
      · exact (ae_restrict_mem measurableSet_Ioo).mono (fun _ hx ↦ tightTwoField_nonneg s hx.1.le)
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
        apply (div_le_iff₀ hx.1).mpr
        apply (tight_nodeTwo_scale hl hls hsh x).trans
        apply (mul_le_mul_of_nonneg_left (tight_nodeDouble_derivative (l := l) hh hx.1.le hs.le) hq).trans_eq
        ring
    _ = _ := by simp [Measure.real, Real.volume_Ioo, hs.le, smul_eq_mul, q]; ring

theorem tight_twoOuter_short {l r : ℝ} (hl : 0 < l) (hr : 0 ≤ r) :
    let h := l * (1 + r)
    (∫ s in Ioo l h, Mesh.outerField tightTwoInner s) ≤
      l ^ (7 / 12 : ℝ) * r * (1 + r / 3) * tightNodeSize l h G2vec := by
  apply Mesh.short_cell hl hr (tightNodeSize_nonneg _ _ _) (fun _ _ ↦ tightTwoInner_nonneg)
  intro v hv
  have hls : l ≤ l * (1 + r * v) := by nlinarith only [mul_nonneg hl.le (mul_nonneg hr hv.1)]
  have hsh : l * (1 + r * v) ≤ l * (1 + r) := by nlinarith only [mul_nonneg hl.le (mul_nonneg hr (sub_nonneg.mpr hv.2))]
  have H := tight_twoInner_small hl hls hsh
  simpa only [mul_div_cancel_left₀ _ hl.ne'] using H

theorem tight_twoOuter_dyadic {l : ℝ} (hl : 0 < l) :
    (∫ s in Ioo l (2 * l), Mesh.outerField tightTwoInner s) ≤
      (4 / 3 : ℝ) * l ^ (7 / 12 : ℝ) * tightNodeSize l (2 * l) G2vec := by
  have H := tight_twoOuter_short hl (r := 1) zero_le_one
  rw [show l * (1 + (1 : ℝ)) = 2 * l by ring] at H
  exact H.trans_eq (by ring)

theorem tight_twoOuter_tail {z : ℝ} (hz : 0 < z) :
    (∫ s in Ioo 0 z, Mesh.outerField tightTwoInner s) ≤
      tightNodeOp z * ‖G2vec‖ * z ^ (7 / 12 : ℝ) / (7 / 12) := by
  apply Mesh.outer_tail hz (fun _ _ ↦ tightTwoInner_nonneg)
  intro x hx
  have H := tight_twoInner_small hx.1 le_rfl hx.2.le
  simp only [div_self hx.1.ne', Real.one_rpow, one_mul] at H
  exact H.trans (mul_le_mul_of_nonneg_left (tightNodeSize_le hz.le x G2vec) (sq_nonneg _))

theorem tight_spectralOne_mesh (n : ℕ) :
    spectralOneG ≤ Fit.spectrumConstant * (5 : ℝ) ^ (-(17 / 12) : ℝ) *
      (tightOneNodes n 5 + tightNodeOp 5 * 5 ^ 2 * ‖G2vec‖ * Mesh.hatLoss n) :=
  mul_le_mul_of_nonneg_left (tight_oneInner_mesh n (by norm_num : (0 : ℝ) < 5))
    (mul_nonneg Fit.spectrumConstant_pos.le (Real.rpow_nonneg (by norm_num) _))

theorem tight_spectralNone_node :
    spectralNoneG = Fit.spectrumConstant * (5 : ℝ) ^ (-(17 / 12) : ℝ) * tightNodeSize 5 5 Gvec := by
  rw [spectralNoneG, tightWeightBound, tightSpectralSize_gauge _ G_bounded G_memLp]
  rfl

end FiniteWideG
end AquilaSpline

end
end
