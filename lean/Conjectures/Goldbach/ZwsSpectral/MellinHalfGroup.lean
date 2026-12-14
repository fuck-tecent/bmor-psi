import Conjectures.Goldbach.ZwsSpectral.MellinPoleGroup
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- MellinHalf.lean
section
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Set Real
open scoped FourierTransform Convolution

def half (z : ℂ) : ℝ → ℂ := (Ioi (0:ℝ)).indicator
  (fun x => Complex.exp ((-(1+z))*x))

def conv (z : ℂ) := half z ⋆[ContinuousLinearMap.mul ℂ ℂ] half 0

def response (z : ℂ) (x : ℝ) :=
  ∫ t in (0:ℝ)..max x 0, Complex.exp (-z*t)

lemma response_zero (x : ℝ) : response 0 x = (max x 0 : ℝ) := by
  simp [response]

lemma response_ne {z : ℂ} (hz : z ≠ 0) (x : ℝ) :
    response z x = (1-Complex.exp (-z*(max x 0 : ℝ)))/z := by
  rw [response,integral_exp_mul_complex (neg_ne_zero.mpr hz)]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  ring

lemma continuous_response (z : ℂ) : Continuous (response z) := by
  by_cases hz : z = 0
  · subst z
    simp_rw [show response 0 = fun x => ((max x 0 : ℝ):ℂ) from funext response_zero]
    fun_prop
  · rw [show response z = _ from funext (response_ne hz)]
    fun_prop

lemma conv_value (z : ℂ) (x : ℝ) : conv z x = Complex.exp (-x:ℂ) * response z x := by
  rw [conv,convolution_def,response,intervalIntegral.integral_of_le (le_max_right _ _),
    integral_Ioc_eq_integral_Ioo,← integral_const_mul,← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with t
  simp only [ContinuousLinearMap.mul_apply',half,indicator,Ioi,mem_ofPred_eq,mem_Ioo]
  by_cases ht : 0 < t
  · by_cases hx : t < x
    · simp only [ht,sub_pos.mpr hx,lt_max_of_lt_left hx,and_self,ite_true,
        ← Complex.exp_add]
      congr 1
      push_cast
      ring
    · have hm : ¬ t < max x 0 := not_lt.mpr (max_le (not_lt.mp hx) ht.le)
      simp [ht,hm,sub_pos,hx]
  · simp [ht]

lemma continuous_conv (z : ℂ) : Continuous (conv z) := by
  rw [show conv z = _ from funext (conv_value z)]
  have := continuous_response z
  fun_prop

lemma half_integrable {z : ℂ} (hz : 0 ≤ z.re) : Integrable (half z) := by
  rw [half,integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_exp_mul_complex_Ioi (by simp; linarith) _

lemma conv_integrable {z : ℂ} (hz : 0 ≤ z.re) : Integrable (conv z) :=
  (half_integrable hz).integrable_convolution _ (half_integrable (by simp))

lemma line_re (s : ℝ) : (line s).re = 1 := by simp [line]
lemma line_im (s : ℝ) : (line s).im = s := by simp [line]

lemma half_fourier {z : ℂ} (hz : 0 ≤ z.re) (s : ℝ) :
    𝓕 (half z) s = (line (2*π*s)+z)⁻¹ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hn : (-(line (2*π*s)+z)).re < 0 := by
    rw [Complex.neg_re,Complex.add_re,line_re]; linarith
  calc
    _ = ∫ x : ℝ in Ioi 0, Complex.exp (-(line (2*π*s)+z)*x) := by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : 0 < x
      · simp only [half,indicator_of_mem (show x ∈ Ioi 0 from hx),smul_eq_mul,
          ← Complex.exp_add,line]
        congr 1
        push_cast
        ring
      · simp [half,indicator,hx]
    _ = _ := by
      rw [integral_exp_mul_complex_Ioi hn,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
        neg_div_neg_eq,one_div]

lemma conv_fourier {z : ℂ} (hz : 0 ≤ z.re) (s : ℝ) :
    𝓕 (conv z) s = (line (2*π*s)+z)⁻¹ * (line (2*π*s))⁻¹ := by
  have h₀ : 0 ≤ (0:ℂ).re := by simp
  rw [conv,Real.fourier_mul_convolution_eq (half_integrable hz) (half_integrable h₀),
    half_fourier hz,half_fourier h₀,add_zero]

lemma inv_sq_shift {z : ℂ} (hz : 0 ≤ z.re) (s : ℝ) :
    ‖(line s+z)⁻¹‖^2 ≤ (1+(s+z.im)^2)⁻¹ := by
  rw [norm_inv,inv_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,line_re,line_im]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

lemma line_shift_ne {z : ℂ} (hz : 0 ≤ z.re) (s : ℝ) : line s+z ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  rw [Complex.add_re,line_re,Complex.zero_re] at hr
  linarith

lemma pole_pair_integrable {z : ℂ} (hz : 0 ≤ z.re) :
    Integrable (fun s => (line s+z)⁻¹ * (line s)⁻¹) := by
  have hm : Continuous (fun s => (line s+z)⁻¹ * (line s)⁻¹) := by
    have h : Continuous line := by unfold line; fun_prop
    exact ((h.add continuous_const).inv₀ (line_shift_ne hz)).mul (h.inv₀ line_ne)
  refine ((integrable_inv_one_add_sq.comp_add_right z.im).add integrable_inv_one_add_sq).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with s
  rw [norm_mul]
  have h := inv_sq_shift hz s
  have h' : ‖(line s)⁻¹‖^2 ≤ (1+s^2)⁻¹ := by
    simpa using inv_sq_shift (z := 0) (by simp) s
  change _ ≤ (1+(s+z.im)^2)⁻¹+(1+s^2)⁻¹
  nlinarith [sq_nonneg (‖(line s+z)⁻¹‖-‖(line s)⁻¹‖)]

lemma conv_transform_integrable {z : ℂ} (hz : 0 ≤ z.re) : Integrable (𝓕 (conv z)) := by
  rw [show 𝓕 (conv z) = _ from funext (conv_fourier hz)]
  exact (pole_pair_integrable hz).comp_mul_left' (by positivity : 2*π ≠ 0)

end SpectralChen.Mellin
end
end

-- MellinInverse.lean
section
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Set Real
open scoped FourierTransform

def contour (f : ℝ → ℂ) := (∫ s : ℝ, f s) / (2 * (π:ℂ))

lemma contour_rescale (f : ℝ → ℂ) : contour f = ∫ s : ℝ, f (2*π*s) := by
  rw [contour,Measure.integral_comp_mul_left,abs_of_pos (by positivity),Complex.real_smul,
    Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat,div_eq_mul_inv,mul_comm]

lemma contour_mul (c : ℂ) (f : ℝ → ℂ) : contour (fun s => c*f s) = c*contour f := by
  rw [contour,contour,integral_const_mul,mul_div_assoc]

lemma contour_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    contour (fun s => f s-g s) = contour f-contour g := by
  rw [contour,contour,contour,integral_sub hf hg,sub_div]

def wave (z : ℂ) (x s : ℝ) :=
  Complex.exp (line s*x) * ((line s+z)⁻¹ * (line s)⁻¹)

lemma wave_integrable {z : ℂ} (hz : 0 ≤ z.re) (x : ℝ) : Integrable (wave z x) := by
  have hc : Continuous line := by unfold line; fun_prop
  have hm : Continuous (wave z x) := by
    unfold wave
    exact (hc.mul continuous_const).cexp.mul
      (((hc.add continuous_const).inv₀ (line_shift_ne hz)).mul (hc.inv₀ line_ne))
  apply ((pole_pair_integrable hz).norm.const_mul (Real.exp x)).mono' hm.aestronglyMeasurable
  filter_upwards with s
  rw [wave,norm_mul,Complex.norm_exp,Complex.mul_re,line_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,one_mul]

theorem contour_wave {z : ℂ} (hz : 0 ≤ z.re) (x : ℝ) :
    contour (wave z x) = response z x := by
  have h := (conv_integrable hz).fourierInv_fourier_eq
    (conv_transform_integrable hz) (continuous_conv z).continuousAt (v := x)
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul,conv_value] at h
  apply mul_left_cancel₀ (Complex.exp_ne_zero (-(x:ℂ)))
  rw [← h,contour_rescale,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  rw [wave,conv_fourier hz,smul_eq_mul,← mul_assoc,← Complex.exp_add]
  congr 2
  unfold line
  push_cast
  ring

def ramp (a s : ℝ) := Complex.exp (line s * a) / (line s)^2

theorem wave_zero (a : ℝ) : wave 0 a = ramp a := by
  funext s
  simp [wave,ramp,div_eq_mul_inv,pow_two]

theorem ramp_integrable (a : ℝ) : Integrable (ramp a) := by
  rw [← wave_zero]
  exact wave_integrable (by simp) a

theorem contour_ramp (a : ℝ) : contour (ramp a) = (max a 0 : ℝ) := by
  rw [← wave_zero,contour_wave (by simp),response_zero]

theorem ramp_inverse (a x : ℝ) :
    contour (fun s => ramp a s * Complex.exp (-(line s)*x)) = (max (a-x) 0 : ℝ) := by
  rw [← contour_ramp]
  congr 1
  funext s
  rw [ramp,ramp,div_mul_eq_mul_div,← Complex.exp_add,Complex.ofReal_sub,
    mul_sub,neg_mul,sub_eq_add_neg]

def joint (a b s t : ℝ) := ramp a s * ramp b t * form s t

lemma joint_wave (a b s : ℝ) :
    joint a b s = fun t => Complex.exp (line s*a)/line s * wave (line s) b t := by
  funext t
  rw [joint,ramp,ramp,form,wave,add_comm (line t)]
  field_simp [line_ne,line_add_ne]

lemma joint_integrable (a b s : ℝ) : Integrable (joint a b s) := by
  rw [joint_wave]
  exact (wave_integrable (by rw [line_re]; norm_num) b).const_mul _

theorem contour_joint (a b s : ℝ) (hb : 0 ≤ b) :
    contour (joint a b s) = ramp a s - ramp (a-b) s := by
  rw [joint_wave,contour_mul,contour_wave (by rw [line_re]; norm_num),
    response_ne (line_ne s),max_eq_left hb,ramp,ramp,Complex.ofReal_sub,mul_sub,
    sub_eq_add_neg (line s * a),Complex.exp_add,neg_mul]
  field_simp [line_ne]

theorem ramp_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    contour (fun s => contour (joint a b s)) = (min a b : ℝ) := by
  simp_rw [contour_joint _ _ _ hb]
  rw [contour_sub (ramp_integrable a) (ramp_integrable (a-b)),
    contour_ramp,contour_ramp,max_eq_left ha,← Complex.ofReal_sub]
  congr 1
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_zero]
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),sub_sub_cancel]

end SpectralChen.Mellin
end
end

-- MellinCurve.lean
section
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Set Real Function

def curve (a s : ℝ) := ∫ b in Ioc 0 a, ramp b s

lemma continuous_line : Continuous line := by unfold line; fun_prop

lemma ramp_mul (a s : ℝ) : ramp a s = Complex.exp (line s*a) * ramp 0 s := by
  simp [ramp,div_eq_mul_inv]

set_option maxHeartbeats 700000 in
lemma ramp_fubini_integrable (a : ℝ) {f : ℝ → ℂ}
    (hf : Integrable (fun s => ramp 0 s * f s)) :
    Integrable (uncurry (fun s b => ramp b s * f s))
      (volume.prod (volume.restrict (Ioc 0 a))) := by
  let g (s : ℝ) := ramp 0 s * f s
  have h : Integrable g := hf
  have hb : Integrable (fun b : ℝ => Real.exp b) (volume.restrict (Ioc 0 a)) :=
    continuous_exp.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hm : Continuous (fun p : ℝ × ℝ => Complex.exp (line p.1*p.2)) := by
    have := continuous_line
    fun_prop
  have he : uncurry (fun s b => ramp b s * f s) =
      fun p : ℝ × ℝ => Complex.exp (line p.1*p.2) * g p.1 := by
    ext1 p
    exact (congrArg (· * f p.1) (ramp_mul p.2 p.1)).trans (mul_assoc _ _ _)
  rw [he]
  apply (h.norm.mul_prod hb).mono' (hm.aestronglyMeasurable.mul h.aestronglyMeasurable.comp_fst)
  filter_upwards with p
  change ‖Complex.exp (line p.1*p.2) * g p.1‖ ≤ ‖g p.1‖ * Real.exp p.2
  rw [norm_mul,Complex.norm_exp,Complex.mul_re,line_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,one_mul,mul_comm]

lemma curve_mul_integrable (a : ℝ) {f : ℝ → ℂ}
    (hf : Integrable (fun s => ramp 0 s * f s)) :
    Integrable (fun s => curve a s * f s) := by
  simpa only [uncurry_apply_pair,integral_mul_const,curve] using
    (ramp_fubini_integrable a hf).integral_prod_left

lemma curve_integrable (a : ℝ) : Integrable (curve a) := by
  simpa only [mul_one] using curve_mul_integrable a (f := fun _ => 1)
    (by simpa using ramp_integrable 0)

lemma contour_curve_mul (a : ℝ) {f : ℝ → ℂ}
    (hf : Integrable (fun s => ramp 0 s * f s)) :
    contour (fun s => curve a s * f s) =
      ∫ b in Ioc 0 a, contour (fun s => ramp b s * f s) := by
  have h := integral_integral_swap (ramp_fubini_integrable a hf)
  simp only [integral_mul_const] at h
  unfold contour curve
  rw [h,integral_div]

lemma ramp_inverse_integrable (a x : ℝ) :
    Integrable (fun s => ramp a s * Complex.exp (-(line s)*x)) := by
  have h : (fun s => ramp a s * Complex.exp (-(line s)*x)) = ramp (a-x) := by
    funext s
    rw [ramp,ramp,div_mul_eq_mul_div,← Complex.exp_add,Complex.ofReal_sub,
      mul_sub,neg_mul,sub_eq_add_neg]
  exact h.symm ▸ ramp_integrable (a-x)

lemma ramp_integral {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    (∫ b in Ioc 0 a, max (b-x) 0) = max (a-x) 0 ^ 2 / 2 := by
  rw [← intervalIntegral.integral_of_le ha]
  have hh : Continuous (fun b : ℝ => max (b-x) 0) := by fun_prop
  rcases le_total a x with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    have hz : (∫ b in (0:ℝ)..a, max (b-x) 0) = ∫ _b in (0:ℝ)..a, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro b hb
      rw [uIcc_of_le ha] at hb
      exact max_eq_right (sub_nonpos.mpr (hb.2.trans h))
    rw [hz]; simp
  rw [max_eq_left (sub_nonneg.mpr h),← intervalIntegral.integral_add_adjacent_intervals
    (hh.intervalIntegrable 0 x) (hh.intervalIntegrable x a)]
  have h0 : (∫ b in (0:ℝ)..x, max (b-x) 0) = ∫ _b in (0:ℝ)..x, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro b hb
    rw [uIcc_of_le hx] at hb
    exact max_eq_right (sub_nonpos.mpr hb.2)
  have h1 : (∫ b in x..a, max (b-x) 0) = ∫ b in x..a, b-x := by
    apply intervalIntegral.integral_congr
    intro b hb
    rw [uIcc_of_le h] at hb
    exact max_eq_left (sub_nonneg.mpr hb.1)
  rw [h0,h1,intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),integral_id,intervalIntegral.integral_const,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem curve_inverse {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    contour (fun s => curve a s * Complex.exp (-(line s)*x)) =
      ((max (a-x) 0 ^ 2 / 2 : ℝ):ℂ) := by
  rw [contour_curve_mul a (ramp_inverse_integrable 0 x)]
  simp_rw [ramp_inverse]
  rw [integral_complex_ofReal,ramp_integral ha hx]

end SpectralChen.Mellin
end
end

-- MellinMajorant.lean
section
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Real

def height (s t : ℝ) := ‖line s‖ * ‖line t‖ * ‖line (s+t)‖
def envelope (p : ℝ × ℝ) := (height p.1 p.2)^(-(3/4:ℝ))
def decay (s : ℝ) := ‖line s‖^(-(9/8:ℝ))

lemma line_norm_sq (s : ℝ) : ‖line s‖^2 = 1+s^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,line_re,line_im]; ring

lemma line_norm_pos (s : ℝ) : 0 < ‖line s‖ := norm_pos_iff.mpr (line_ne s)

lemma line_norm_ge (s : ℝ) : 1 ≤ ‖line s‖ := by
  nlinarith [line_norm_sq s,norm_nonneg (line s),sq_nonneg s]

lemma height_ge (s t : ℝ) : 1 ≤ height s t :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (line_norm_ge s) (line_norm_ge t)) (line_norm_ge _)

lemma height_pos (s t : ℝ) : 0 < height s t := zero_lt_one.trans_le (height_ge s t)

lemma decay_integrable : Integrable decay := by
  have h : decay = fun s : ℝ => (1+‖s‖^2)^(-(9/8:ℝ)/2) := by
    funext s
    rw [decay,Real.norm_eq_abs,sq_abs,← line_norm_sq,← Real.rpow_natCast_mul (norm_nonneg _)]
    norm_num
  rw [h]
  exact integrable_rpow_neg_one_add_norm_sq (by norm_num)

set_option maxHeartbeats 600000 in
lemma decay_shear : Integrable (fun p : ℝ × ℝ => decay p.1 * decay (p.1+p.2)) (volume.prod volume) := by
  exact (measurePreserving_prod_add (volume : Measure ℝ) volume).integrable_comp_of_integrable
    (decay_integrable.mul_prod decay_integrable)

lemma two_brackets {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) (hbc : b ≤ c) :
    (a*b*c)^(-(3/4:ℝ)) ≤ a^(-(9/8:ℝ))*b^(-(9/8:ℝ)) := by
  have hc := ha.trans_le hac
  have h : (a*b)^3 ≤ (a*b*c)^2 := by
    rw [pow_succ,mul_pow (a*b) c]
    exact mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_mul hac hbc hb.le hc.le) (sq_nonneg _)
  have hm := Real.rpow_le_rpow_of_nonpos (by positivity) h
    (by norm_num : -(3/8:ℝ) ≤ 0)
  rw [← Real.rpow_natCast_mul (by positivity),← Real.rpow_natCast_mul (by positivity),
    Real.mul_rpow ha.le hb.le] at hm
  norm_num at hm
  exact hm

lemma envelope_le (s t : ℝ) : envelope (s,t) ≤
    decay s * decay t + decay s * decay (s+t) + decay t * decay (s+t) := by
  have hd (u : ℝ) : 0 ≤ decay u := by unfold decay; positivity
  have ha := line_norm_pos s
  have hb := line_norm_pos t
  have hc := line_norm_pos (s+t)
  change (‖line s‖*‖line t‖*‖line (s+t)‖)^(-(3/4:ℝ)) ≤ _
  rcases le_total ‖line s‖ ‖line t‖ with h|h
  · rcases le_total ‖line t‖ ‖line (s+t)‖ with h'|h'
    · exact (two_brackets ha hb (h.trans h') h').trans
        ((le_add_of_nonneg_right (mul_nonneg (hd _) (hd _))).trans
          (le_add_of_nonneg_right (mul_nonneg (hd _) (hd _))))
    · rw [mul_right_comm ‖line s‖]
      exact (two_brackets ha hc h h').trans
        ((le_add_of_nonneg_left (mul_nonneg (hd _) (hd _))).trans
          (le_add_of_nonneg_right (mul_nonneg (hd _) (hd _))))
  · rcases le_total ‖line s‖ ‖line (s+t)‖ with h'|h'
    · exact (two_brackets ha hb h' (h.trans h')).trans
        ((le_add_of_nonneg_right (mul_nonneg (hd _) (hd _))).trans
          (le_add_of_nonneg_right (mul_nonneg (hd _) (hd _))))
    · rw [mul_comm ‖line s‖,mul_right_comm ‖line t‖]
      exact (two_brackets hb hc h h').trans (le_add_of_nonneg_left
        (add_nonneg (mul_nonneg (hd _) (hd _)) (mul_nonneg (hd _) (hd _))))

set_option maxHeartbeats 600000 in
theorem envelope_integrable : Integrable envelope (volume.prod volume) := by
  have hm : Continuous envelope := by
    have h : Continuous (fun p : ℝ × ℝ => height p.1 p.2) := by
      have := continuous_line
      unfold height
      fun_prop
    exact h.rpow_const (fun p => Or.inl (height_pos p.1 p.2).ne')
  have h := ((decay_integrable.mul_prod decay_integrable).add decay_shear).add decay_shear.swap
  apply h.mono' hm.aestronglyMeasurable
  filter_upwards with p
  change ‖envelope p‖ ≤ decay p.1*decay p.2 + decay p.1*decay (p.1+p.2) +
    decay p.2*decay (p.2+p.1)
  rw [Real.norm_of_nonneg (show 0 ≤ envelope p from Real.rpow_nonneg (height_pos _ _).le _), add_comm p.2 p.1]
  exact envelope_le _ _

end SpectralChen.Mellin
end
end

-- MellinTruncate.lean
section
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Filter Set
open scoped Topology

def dirSum (s : ℂ) (m : ℕ) := ∑ n ∈ Finset.range m, (n:ℂ)^(-s)

lemma dir_limit {s : ℂ} (hs : 1 < s.re) : Tendsto (dirSum s) atTop (𝓝 (riemannZeta s)) := by
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  unfold dirSum
  simpa only [Complex.cpow_neg,one_div] using
    (Complex.summable_one_div_nat_cpow.mpr hs).hasSum.tendsto_sum_nat

variable {s : ℂ} {x y : ℝ}

lemma point_variation (hs : 1 < s.re) (hx : 1 ≤ x) (hy : x ≤ y) :
    ‖(y:ℂ)^(-s) - (x:ℂ)^(-s)‖ ≤ ‖s‖ / x^2 * (y-x) := by
  have hd (u : ℝ) (hu : u ∈ Icc x y) :=
    hasDerivAt_ofReal_cpow_const (show u ≠ 0 by linarith [hu.1])
      (neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re hs))
  apply norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u : ℝ => (u:ℂ)^(-s)) (f' := fun u => -s*(u:ℂ)^(-s-1))
    (fun u hu => (hd u hu).hasDerivWithinAt) _ y ⟨hy,le_rfl⟩
  intro u hu
  have hu' := hx.trans hu.1
  have hp : 0 < u := by linarith
  rw [norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos hp,Complex.sub_re,
    Complex.neg_re,Complex.one_re,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ u^(-(2:ℝ)) := Real.rpow_le_rpow_of_exponent_le hu' (by linarith)
    _ = (u^2)⁻¹ := by rw [Real.rpow_neg hp.le,Real.rpow_two]
    _ ≤ _ := by gcongr; exact hu.1

lemma one_step (hs : 1 < s.re) (hx : 1 ≤ x) :
    ‖(x:ℂ)^(-s) - ∫ y in x..x+1, (y:ℂ)^(-s)‖ ≤
      2*‖s‖*(1/x-1/(x+1)) := by
  have hi : IntervalIntegrable (fun y : ℝ => (y:ℂ)^(-s)) volume x (x+1) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith)]
    exact fun y hy => (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (by linarith [hy.1] : y ≠ 0))).continuousWithinAt
  have h : ‖∫ y in x..x+1, ((x:ℂ)^(-s)-(y:ℂ)^(-s))‖ ≤ ‖s‖/x^2*|x+1-x| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [uIoc_of_le (by linarith)] at hy
    rw [norm_sub_rev]
    exact (point_variation hs hx hy.1.le).trans
      (mul_le_of_le_one_right (by positivity) (by linarith [hy.2]))
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const,add_sub_cancel_left,one_smul,abs_one,mul_one] at h
  apply h.trans
  have hp : 0 < x := by linarith
  field_simp
  nlinarith [norm_nonneg s]

set_option maxHeartbeats 600000 in
theorem truncation (hs : 1 < s.re) {m : ℕ} (hm : 1 ≤ m) :
    ‖riemannZeta s - dirSum s m - (∫ x : ℝ in Ioi (m:ℝ), (x:ℂ)^(-s))‖ ≤ 2*‖s‖/m := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hi := integrableOn_Ioi_cpow_of_lt (a := -s) (by simpa using hs) (c := m) (by linarith)
  have ht := intervalIntegral_tendsto_integral_Ioi (m:ℝ) hi
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply le_of_tendsto ((((dir_limit hs).sub_const (dirSum s m)).sub ht).norm)
  filter_upwards [eventually_ge_atTop m] with n hn
  change ‖dirSum s n - dirSum s m - (∫ x in (m:ℝ)..n, (x:ℂ)^(-s))‖ ≤ _
  have haux : ‖dirSum s n - dirSum s m - (∫ x in (m:ℝ)..n, (x:ℂ)^(-s))‖ ≤
      2*‖s‖*(1/m-1/(n:ℝ)) := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hn' : (m:ℝ) ≤ n := by exact_mod_cast hn
      have hn1 := hm'.trans hn'
      have hi' : IntervalIntegrable (fun x : ℝ => (x:ℂ)^(-s)) volume m n :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hn').mpr
          (hi.mono_set Ioc_subset_Ioi_self)
      have hi'' : IntervalIntegrable (fun x : ℝ => (x:ℂ)^(-s)) volume n (n+1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
          (hi.mono_set (fun _ hx => hn'.trans_lt hx.1))
      rw [Nat.cast_succ,← intervalIntegral.integral_add_adjacent_intervals hi' hi'',
        show dirSum s (n+1) = dirSum s n+(n:ℂ)^(-s) from Finset.sum_range_succ _ _,
        show ∀ a b c d e : ℂ, a+b-c-(d+e) = (a-c-d)+(b-e) by intros; ring]
      exact (norm_add_le _ _).trans ((add_le_add ih (one_step hs hn1)).trans
        (by apply le_of_eq; ring))
  exact haux.trans (by rw [div_eq_mul_one_div (2*‖s‖)]; gcongr; exact sub_le_self _ (by positivity))

end SpectralChen.Mellin
end
end

-- MellinShift.lean
section
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Set Real

variable {s : ℂ} {x h : ℝ}

lemma dir_term (hs : 1 < s.re) (n : ℕ) : ‖(n:ℂ)^(-s)‖ ≤ (n:ℝ)⁻¹ := by
  by_cases hn : n = 0
  · simp [hn,Complex.zero_cpow (neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re hs))]
  have hp : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
    Complex.neg_re,← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hp (by linarith)

lemma harmonic_range (m : ℕ) :
    ∑ n ∈ Finset.range m, (n:ℝ)⁻¹ ≤ 1 + Real.log m := by
  apply le_trans _ (harmonic_le_one_add_log m)
  have h : ∑ n ∈ Finset.range (m+1), (n:ℝ)⁻¹ = harmonic m := by
    rw [Finset.sum_range_succ',harmonic]
    simp
  rw [← h,Finset.sum_range_succ]
  exact le_add_of_nonneg_right (by positivity)

lemma dir_bound (hs : 1 < s.re) (m : ℕ) : ‖dirSum s m‖ ≤ 1 + Real.log m :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => dir_term hs n).trans (harmonic_range m))

lemma dir_term_diff (hs : 1 < s.re) (hh : 0 ≤ h) (n : ℕ) :
    ‖(n:ℂ)^(-(s+h)) - (n:ℂ)^(-s)‖ ≤ (n:ℝ)⁻¹ * (Real.log n * h) := by
  by_cases hn : n = 0
  · have ht : 1 < (s+h).re := by rw [Complex.add_re,Complex.ofReal_re]; linarith
    subst n
    rw [Nat.cast_zero,Complex.zero_cpow (neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re ht)),
      Complex.zero_cpow (neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re hs))]
    simp
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have he : (n:ℂ)^(-(h:ℂ)) = (Real.exp (-(Real.log n * h)):ℂ) := by
    rw [Complex.cpow_def_of_ne_zero hn',Complex.ofReal_exp,Complex.ofReal_neg,
      Complex.ofReal_mul,Complex.ofReal_log (by positivity),Complex.ofReal_natCast,mul_neg]
  rw [neg_add,Complex.cpow_add _ _ hn',he,← mul_sub_one,norm_mul,← Complex.ofReal_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (Real.log_natCast_nonneg n) hh))))]
  exact mul_le_mul (dir_term hs n) (by linarith [Real.add_one_le_exp (-(Real.log n*h))])
    (neg_nonneg.mpr (sub_nonpos.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (Real.log_natCast_nonneg n) hh))))) (by positivity)

lemma dir_diff (hs : 1 < s.re) (hh : 0 ≤ h) (m : ℕ) :
    ‖dirSum (s+h) m - dirSum s m‖ ≤ (1+Real.log m)*(Real.log m*h) := by
  rw [dirSum,dirSum,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (harmonic_range m)
    (mul_nonneg (Real.log_natCast_nonneg m) hh))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro n hn
  apply (dir_term_diff hs hh n).trans
  by_cases h0 : n = 0
  · simp [h0]
  gcongr
  exact (Finset.mem_range.mp hn).le

def cutoff (x : ℝ) := ⌈x^2⌉₊

lemma cutoff_pos (hx : 2 ≤ x) : 1 ≤ cutoff x := by
  rw [cutoff,Nat.one_le_iff_ne_zero]
  exact (Nat.ceil_pos.mpr (by nlinarith : 0 < x^2)).ne'

lemma log_cutoff (hx : 2 ≤ x) : Real.log (cutoff x) ≤ 3 * Real.log x := by
  have hp : (1:ℝ) ≤ cutoff x := by exact_mod_cast cutoff_pos hx
  have ht : (cutoff x:ℝ) ≤ x^3 := by
    apply (Nat.ceil_lt_add_one (sq_nonneg x)).le.trans
    nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  simpa using Real.log_le_log (by linarith) ht |>.trans_eq (Real.log_pow x 3)

theorem zeta_dir (hs : 1 < s.re) (hs' : s.re ≤ 3) (hy : 2 ≤ |s.im|) :
    ‖riemannZeta s - dirSum s (cutoff |s.im|)‖ ≤ 9/|s.im| := by
  let m := cutoff |s.im|
  have hm : (1:ℝ) ≤ m := by exact_mod_cast cutoff_pos hy
  have hp : 0 < (m:ℝ) := by linarith
  have hi : ‖∫ x : ℝ in Ioi (m:ℝ), (x:ℂ)^(-s)‖ ≤ 1 / |s.im| := by
    rw [integral_Ioi_cpow_of_lt (by simpa using hs) hp,norm_div,norm_neg,
      Complex.norm_cpow_eq_rpow_re_of_pos hp]
    have hd : |s.im| ≤ ‖-s+1‖ := by simpa using Complex.abs_im_le_norm (-s+1)
    refine div_le_div₀ (by norm_num) ?_ (by linarith) hd
    apply Real.rpow_le_one_of_one_le_of_nonpos hm
    rw [Complex.add_re,Complex.neg_re,Complex.one_re]
    linarith
  have hh := truncation hs (cutoff_pos hy)
  have hz : 2*‖s‖/(m:ℝ) ≤ 8/|s.im| := by
    have hi' := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos (by linarith : 0 < s.re)] at hi'
    rw [div_le_div_iff₀ hp (by linarith)]
    have hm' : |s.im|^2 ≤ (m:ℝ) := Nat.le_ceil _
    nlinarith [mul_le_mul_of_nonneg_right hi' (abs_nonneg s.im)]
  exact by
    have H := norm_sub_norm_le (riemannZeta s - dirSum s m)
      (∫ x : ℝ in Ioi (m:ℝ), (x:ℂ)^(-s))
    calc
      _ ≤ 8/|s.im| + 1/|s.im| := (sub_le_iff_le_add.mp (H.trans (hh.trans hz))).trans
        (add_le_add le_rfl hi)
      _ = _ := by ring

theorem zeta_left (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ 2*‖s‖ + 1/‖-s+1‖ := by
  have ht := truncation hs (m := 1) le_rfl
  rw [dirSum,Finset.sum_range_one,Nat.cast_zero,Complex.zero_cpow
    (neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re hs)),sub_zero,Nat.cast_one,div_one,
    integral_Ioi_cpow_of_lt (by simpa using hs) (by norm_num),Complex.ofReal_one,
    Complex.one_cpow] at ht
  have hh := (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans ht))
  rwa [norm_div,norm_neg,norm_one] at hh

theorem high_upper (hs : 1 < s.re) (hs' : s.re ≤ 3) (hy : 2 ≤ |s.im|)
    (hq : 1 ≤ Real.log |s.im|) : ‖riemannZeta s‖ ≤ 10*Real.log |s.im| := by
  have ht := (norm_sub_norm_le _ _).trans (zeta_dir hs hs' hy)
  have hh : 9/|s.im| ≤ 5 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith [dir_bound hs (cutoff |s.im|),log_cutoff hy]

lemma high_diff (hs : 1 < s.re) (hs' : s.re ≤ 2) (hy : 2 ≤ |s.im|)
    (hq : 1 ≤ Real.log |s.im|) (hh : 0 ≤ h) (hh' : h ≤ 1) :
    ‖riemannZeta (s+h)‖ ≤ ‖riemannZeta s‖ + 18/|s.im| + 12*Real.log |s.im|^2*h := by
  have ht : (s+h).im = s.im := by simp
  have hu : (s+h).re = s.re+h := by simp
  have h₁ := zeta_dir hs (by linarith) hy
  have h₂ := zeta_dir (s := s+h) (by linarith) (by linarith) (by rwa [ht])
  rw [ht] at h₂
  have h₃ := dir_diff hs hh (cutoff |s.im|)
  have hb := log_cutoff hy
  have hc : (1+Real.log (cutoff |s.im|))*(Real.log (cutoff |s.im|)*h) ≤
      12*Real.log |s.im|^2*h := by
    have hy' := Real.log_natCast_nonneg (cutoff |s.im|)
    calc
      _ ≤ 4*Real.log |s.im| *(3*Real.log |s.im| *h) := by gcongr; linarith
      _ = _ := by ring
  rw [norm_sub_rev] at h₁
  rw [show 18/|s.im| = 9/|s.im| + 9/|s.im| by ring]
  linarith [(norm_sub_norm_le _ _).trans h₁,(norm_sub_norm_le _ _).trans h₂,
    (norm_sub_norm_le _ _).trans h₃]

end SpectralChen.Mellin
end
end

-- MellinHigh.lean
section
noncomputable section
namespace SpectralChen.Mellin
open Real Filter

lemma zeta_trig {s : ℂ} (hs : 1 < s.re) :
    1 ≤ ‖riemannZeta s.re‖^3 * ‖riemannZeta s‖^4 *
      ‖riemannZeta (s.re + 2*Complex.I*s.im)‖ := by
  have h := DirichletCharacter.norm_LFunction_product_ge_one
    (1 : DirichletCharacter ℂ 1) (sub_pos.mpr hs) s.im
  simp only [DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq,
    Complex.ofReal_sub,Complex.ofReal_one,add_sub_cancel, norm_mul,norm_pow] at h
  rw [show (s.re:ℂ) + Complex.I*s.im = s by rw [mul_comm,Complex.re_add_im]] at h
  exact h

lemma high_lower_aux {q : ℝ} (hq : 100 ≤ q)
    {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hA : A ≤ 7*q^32) (hC : C ≤ 20*q) (ht : 1 ≤ A^3*B^4*C) : 2/q^26 ≤ B := by
  by_contra! h
  have hq' : 0 < q := by linarith
  have ht' : 1 ≤ 109760/q^7 := by
    calc
      _ ≤ A^3*B^4*C := ht
      _ ≤ (7*q^32)^3*(2/q^26)^4*(20*q) := by gcongr
      _ = _ := by field_simp; ring
  have hm := pow_le_pow_left₀ (by norm_num) hq 7
  linarith [(le_div_iff₀ (by positivity)).mp ht']

lemma high_diff_aux {q y : ℝ} (hq : 100 ≤ q) (hy : q^32 ≤ y) :
    18/y + 12*q^2*(1/q^32) ≤ 1/q^26 := by
  have hq' : 0 < q := by linarith
  calc
    _ ≤ 18/q^32 + 12*q^2*(1/q^32) := by gcongr
    _ ≤ _ := by
      field_simp
      have h₁ := pow_le_pow_left₀ (by norm_num) hq 2
      have h₂ := pow_le_pow_left₀ (by norm_num) hq 4
      nlinarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg q)]

theorem high_lower {s : ℂ} (hs : 1 < s.re) (hs' : s.re ≤ 2)
    (hy : 2 ≤ |s.im|) (hq : 100 ≤ Real.log |s.im|) (hy' : Real.log |s.im|^32 ≤ |s.im|) :
    1/Real.log |s.im|^26 ≤ ‖riemannZeta s‖ := by
  let q := Real.log |s.im|
  change 100 ≤ q at hq
  have hq' : 0 < q := by linarith
  have h₁ : 1 ≤ q^32 := one_le_pow₀ (by linarith)
  let d := 1/q^32
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := (div_le_one (by positivity)).mpr h₁
  let t : ℂ := s+d
  have hr : t.re = s.re+d := by simp [t]
  have hi : t.im = s.im := by simp [t]
  have ht : 1 < t.re := by linarith
  have ht' : t.re ≤ 3 := by linarith
  have ha : ‖riemannZeta t.re‖ ≤ 7*q^32 := by
    apply (zeta_left (s := t.re) ht).trans
    have he : ‖-(t.re:ℂ)+1‖ = t.re-1 := by
      rw [neg_add_eq_sub,← Complex.ofReal_one,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
      ring
    rw [he,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
    have h' : 1/(t.re-1) ≤ q^32 := by
      apply (one_div_le_one_div_of_le hd (by linarith : d ≤ t.re-1)).trans
      simp [d]
    linarith
  have hc : ‖riemannZeta (t.re + 2*Complex.I*t.im)‖ ≤ 20*q := by
    let u := (t.re:ℂ) + 2*Complex.I*t.im
    have hur : u.re = t.re := by simp [u]
    have hui : |u.im| = 2*|s.im| := by simp [u,hi,abs_mul]
    have hh : q ≤ Real.log |u.im| := Real.log_le_log (by linarith : 0 < |s.im|) (by linarith)
    apply (high_upper (s := u) (by linarith) (by linarith) (by linarith) (by linarith)).trans
    rw [hui,Real.log_mul (by norm_num) (by linarith)]
    change 10*(Real.log 2+q) ≤ _
    linarith [Real.log_le_self (by norm_num : (0:ℝ) ≤ 2)]
  have ht₁ := high_lower_aux hq (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ha hc (zeta_trig ht)
  have hu : ‖riemannZeta t‖ ≤ ‖riemannZeta s‖ + 18/|s.im| + 12*q^2*d :=
    high_diff hs hs' hy (show 1 ≤ q by linarith) hd.le hd'
  change 1/q^26 ≤ _
  unfold d at hu
  rw [show 2/q^26 = 1/q^26 + 1/q^26 by ring] at ht₁
  linarith [high_diff_aux hq hy']

end SpectralChen.Mellin
end
end

-- MellinStrip.lean
section
noncomputable section
namespace SpectralChen.Mellin
open Filter Real

lemma eventually_log_power (m : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ m ≤ x ^ d := by
  have h := (isLittleO_log_rpow_rpow_atTop (m:ℝ) hd).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [h,eventually_gt_atTop 1] with x hx hx'
  simpa only [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg (Real.log_pos hx').le m),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) d),one_mul] using hx

lemma pole_eq {u : ℂ} (hu : 0 < u.re) : riemannZeta₁ (1+u) = pole u := by
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  rw [pole,riemannZeta_eq_inv_sub_mul (by simpa using hn : 1+u ≠ 1), add_sub_cancel_left,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

lemma regular_ne {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta₁ s ≠ 0 := by
  by_cases h : s = 1
  · simp [h]
  have hn := riemannZeta_ne_zero_of_one_le_re hs
  rw [riemannZeta_eq_inv_sub_mul h] at hn
  exact right_ne_zero_of_mul hn

theorem compact_strip (T : ℝ) : ∃ C : ℝ, ∀ u : ℂ, 0 < u.re → u.re ≤ 1 → |u.im| ≤ T →
    ‖pole u‖ ≤ C ∧ (1+‖u‖)*‖(pole u)⁻¹‖ ≤ C := by
  let S := {u : ℂ | 0 ≤ u.re} ∩ Metric.closedBall (0:ℂ) (1+T)
  have hs : IsCompact S :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_re)
  have hf : Continuous (fun u : ℂ => riemannZeta₁ (1+u)) :=
    differentiable_riemannZeta₁.continuous.comp (continuous_const.add continuous_id)
  have hg : ContinuousOn (fun u : ℂ => (riemannZeta₁ (1+u))⁻¹) S :=
    hf.continuousOn.inv₀ (fun u hu => regular_ne (by simpa using hu.1))
  obtain ⟨A,hA⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hg
  refine ⟨max A ((1+(1+T))*B),fun u hu hu' ht => ?_⟩
  have hb : ‖u‖ ≤ 1+T := (Complex.norm_le_abs_re_add_abs_im _).trans
    (by rw [abs_of_pos hu]; exact add_le_add hu' ht)
  have hm : u ∈ S := ⟨hu.le,by simpa [Metric.mem_closedBall] using hb⟩
  rw [← pole_eq hu]
  exact ⟨(hA u hm).trans (le_max_left _ _),
    (mul_le_mul (add_le_add le_rfl hb) (hB u hm) (norm_nonneg _) (by linarith [norm_nonneg u])).trans
      (le_max_right _ _)⟩

theorem regular_strip {d : ℝ} (hd : 0 < d) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (u : ℂ) (X : ℝ), 0 < u.re → u.re ≤ 1 → 1 ≤ X → |u.im| ≤ X →
      ‖pole u‖ ≤ C * X^d * (1+‖u‖) ∧ (1+‖u‖) * ‖(pole u)⁻¹‖ ≤ C * X^d := by
  have h₁ : ∀ᶠ x : ℝ in atTop, Real.log x^32 ≤ x := by
    simpa using eventually_log_power 32 (by norm_num : (0:ℝ) < 1)
  have h₂ : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x^d := by
    simpa using eventually_log_power 1 hd
  obtain ⟨T,hT⟩ := eventually_atTop.1 (((eventually_ge_atTop (2:ℝ)).and
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 100))).and
      (h₁.and (h₂.and (eventually_log_power 26 hd))))
  obtain ⟨A,hA⟩ := compact_strip T
  let C := max 10 A
  have hC : 10 ≤ C := le_max_left _ _
  refine ⟨C,by linarith,fun u X hu hu' hX hi => ?_⟩
  have hx := Real.one_le_rpow hX hd.le
  have hc : C ≤ C * X^d := le_mul_of_one_le_right (by linarith) hx
  have hcx : 0 ≤ C * X^d := by linarith
  rcases le_total |u.im| T with ht|ht
  · obtain ⟨h₁',h₂'⟩ := hA u hu hu' ht
    have ha := (show A ≤ C from le_max_right _ _).trans hc
    exact ⟨h₁'.trans (ha.trans (le_mul_of_one_le_right hcx (by simp))),h₂'.trans ha⟩
  obtain ⟨⟨hy,hq⟩,hy',hlog,hl⟩ := hT _ ht
  have hxi := Real.rpow_le_rpow (abs_nonneg _) hi hd.le
  have hs : 1 < (1+u).re := by simpa using hu
  have hr : (1+u).re ≤ 2 := by rw [Complex.add_re,Complex.one_re]; linarith
  have hm : (1+u).im = u.im := by simp
  have hub := high_upper hs (by linarith) (by rwa [hm]) (by rw [hm]; linarith)
  have hlb := high_lower hs hr (by rwa [hm]) (by rwa [hm]) (by rwa [hm])
  rw [hm] at hub hlb
  constructor
  · rw [pole,norm_mul,mul_comm]
    apply mul_le_mul _ (by linarith) (norm_nonneg _) hcx
    exact hub.trans (mul_le_mul hC (hlog.trans hxi) (by linarith) (by linarith))
  · have hz : ‖riemannZeta (1+u)‖⁻¹ ≤ X^d := by
      have hn : 0 < Real.log |u.im| := by linarith
      apply le_trans _ (hl.trans hxi)
      rw [one_div] at hlb
      exact inv_le_of_inv_le₀ (by positivity) hlb
    have hu₁ : 1 ≤ ‖u‖ := by linarith [Complex.abs_im_le_norm u]
    have hu₂ : 0 < ‖u‖ := by linarith
    rw [pole,norm_inv,norm_mul,mul_inv,← mul_assoc]
    apply mul_le_mul _ hz (by positivity) (by linarith)
    rw [← div_eq_mul_inv,div_le_iff₀ hu₂]
    nlinarith

end SpectralChen.Mellin
end
end

-- MellinRatio.lean
section
noncomputable section
namespace SpectralChen.Mellin
open Real Filter

lemma shift_im (N : ℕ) (s : ℝ) : (shift N s).im = s / Real.log N := by
  rw [shift,Complex.div_ofReal_im,line_im]

lemma shift_abs_im {N : ℕ} (hl : 1 ≤ Real.log N) (s : ℝ) :
    |(shift N s).im| ≤ ‖line s‖ := by
  rw [shift_im,abs_div,abs_of_pos (by linarith : 0 < Real.log N)]
  apply (div_le_self (abs_nonneg _) hl).trans
  simpa only [line_im] using Complex.abs_im_le_norm (line s)

lemma shift_sum_abs_im {N : ℕ} (hl : 1 ≤ Real.log N) (s t : ℝ) :
    |(shift N s + shift N t).im| ≤ ‖line (s+t)‖ := by
  rw [Complex.add_im,shift_im,shift_im,← add_div,← shift_im]
  exact shift_abs_im hl _

lemma ratio_eq {N : ℕ} (hl : 0 < Real.log N) (s t : ℝ) :
    (Real.log N : ℂ)*Z (shift N s) (shift N t) = form s t *
      (pole (shift N s+shift N t)*(pole (shift N s))⁻¹*(pole (shift N t))⁻¹) := by
  have h : (Real.log N:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  unfold pole Z
  rw [mul_inv,mul_inv]
  generalize riemannZeta (1+(shift N s+shift N t)) = x
  generalize riemannZeta (1+shift N s) = y
  generalize riemannZeta (1+shift N t) = z
  rw [form,shift,shift,← add_div]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  field_simp [line_ne,line_add_ne]

lemma ratio_norm {a b : ℂ} {A B D : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B) (hD : 0 ≤ D)
    (ha : (1+‖a‖)*‖(pole a)⁻¹‖ ≤ A) (hb : (1+‖b‖)*‖(pole b)⁻¹‖ ≤ B)
    (hs : ‖pole (a+b)‖ ≤ D*(1+‖a+b‖)) :
    ‖pole (a+b)*(pole a)⁻¹*(pole b)⁻¹‖ ≤ A*B*D := by
  have ht : 1+‖a+b‖ ≤ (1+‖a‖)*(1+‖b‖) := by
    nlinarith [norm_add_le a b,norm_nonneg a,norm_nonneg b]
  rw [norm_mul,norm_mul]
  calc
    _ ≤ D*((1+‖a‖)*(1+‖b‖))*‖(pole a)⁻¹‖*‖(pole b)⁻¹‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hs.trans (mul_le_mul_of_nonneg_left ht hD)) (norm_nonneg _)) (norm_nonneg _)
    _ = ((1+‖a‖)*‖(pole a)⁻¹‖)*((1+‖b‖)*‖(pole b)⁻¹‖)*D := by ring
    _ ≤ _ := by gcongr

lemma form_height (s t : ℝ) :
    ‖form s t‖ * height s t ≤ ‖line s‖^2 * ‖line t‖^2 := by
  have h : ‖line (s+t)‖ ≤ ‖line s + line t‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),line_norm_sq,
      ← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      line_re,line_re,line_im,line_im]
    nlinarith
  have hp := norm_pos_iff.mpr (line_add_ne s t)
  rw [form,norm_div,norm_mul,height]
  calc
    _ ≤ ‖line s‖*‖line t‖/‖line s+line t‖*(‖line s‖*‖line t‖*‖line s+line t‖) := by gcongr
    _ = _ := by field_simp

def LZ (N : ℕ) (s t : ℝ) := (Real.log N : ℂ)*Z (shift N s) (shift N t)

theorem ratio_vertical : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ s t : ℝ,
    ‖LZ N s t‖ * height s t ≤
      C * (height s t)^(1/8:ℝ) * (‖line s‖^2 * ‖line t‖^2) := by
  obtain ⟨C,hC,h⟩ := regular_strip (by norm_num : (0:ℝ) < 1/8)
  have hc : 0 < C := by linarith
  refine ⟨C^3,by positivity,?_⟩
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop 2)] with N hN
  change 2 ≤ Real.log N at hN
  have hl : 1 ≤ Real.log N := by linarith
  have hl' : 0 < Real.log N := by linarith
  have ha (s : ℝ) : 0 < (shift N s).re := by rw [shift,Complex.div_ofReal_re,line_re]; positivity
  have hb (s : ℝ) : (shift N s).re ≤ 1/2 := by
    rw [shift,Complex.div_ofReal_re,line_re]
    exact one_div_le_one_div_of_le (by norm_num) hN
  have hi (s : ℝ) := (h _ _ (ha s) (by linarith [hb s]) (line_norm_ge s) (shift_abs_im hl s)).2
  intro s t
  have hj := (h (shift N s+shift N t) _ (by rw [Complex.add_re]; exact add_pos (ha s) (ha t))
    (by rw [Complex.add_re]; linarith [hb s,hb t]) (line_norm_ge _) (shift_sum_abs_im hl s t)).1
  have hh := ratio_norm (by positivity) (by positivity) (by positivity) (hi s) (hi t) hj
  have he : C * ‖line s‖^(1/8:ℝ) * (C * ‖line t‖^(1/8:ℝ)) *
      (C * ‖line (s+t)‖^(1/8:ℝ)) = C^3 * height s t^(1/8:ℝ) := by
    rw [height,Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    ring
  rw [he] at hh
  rw [LZ,ratio_eq hl',norm_mul,mul_comm ‖form s t‖,mul_assoc]
  exact mul_le_mul hh (form_height s t) (mul_nonneg (norm_nonneg _) (height_pos _ _).le)
    (by have := height_pos s t; positivity)

end SpectralChen.Mellin
end
end

-- MellinPair.lean
section
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Set Function

def strip (s b : ℝ) := 1-Complex.exp (-(line s)*b)

theorem inner_ramp_integrable (s b : ℝ) :
    Integrable (fun t => ramp b t * form s t) := by
  have h : (fun t => ramp b t * form s t) =
      fun t => line s * wave (line s) b t := by
    funext t
    rw [ramp,form,wave,add_comm (line t)]
    field_simp [line_ne,line_add_ne]
  rw [h]
  exact (wave_integrable (by rw [line_re]; norm_num) b).const_mul _

theorem inner_ramp (s : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    contour (fun t => ramp b t * form s t) = strip s b := by
  have h : (fun t => ramp b t * form s t) =
      fun t => line s * wave (line s) b t := by
    funext t
    rw [ramp,form,wave,add_comm (line t)]
    field_simp [line_ne,line_add_ne]
  rw [h,contour_mul,contour_wave (by rw [line_re]; norm_num),response_ne (line_ne s),
    max_eq_left hb,mul_div_cancel₀ _ (line_ne s),strip]

theorem inner_curve (s b : ℝ) :
    contour (fun t => curve b t * form s t) = ∫ x in Ioc 0 b, strip s x := by
  rw [contour_curve_mul b (inner_ramp_integrable s 0)]
  exact setIntegral_congr_fun measurableSet_Ioc (fun x hx => inner_ramp s hx.1.le)

def inverse (f : ℝ → ℂ) (x : ℝ) := contour (fun s => f s * Complex.exp (-(line s)*x))

lemma inverse_zero (f : ℝ → ℂ) : inverse f 0 = contour f := by simp [inverse]

lemma inverse_integrable {f : ℝ → ℂ} (hf : Integrable f) (x : ℝ) :
    Integrable (fun s => f s * Complex.exp (-(line s)*x)) := by
  have hm : Continuous (fun s => Complex.exp (-(line s)*x)) := by
    have := continuous_line
    fun_prop
  apply (hf.norm.mul_const (Real.exp (-x))).mono' (hf.1.mul hm.aestronglyMeasurable)
  filter_upwards with s
  change ‖f s * Complex.exp (-(line s)*x)‖ ≤ ‖f s‖ * Real.exp (-x)
  rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,line_re,Complex.ofReal_im,
    Complex.ofReal_re,mul_zero,sub_zero,neg_one_mul]

lemma strip_integrable {f : ℝ → ℂ} (hf : Integrable f) (x : ℝ) :
    Integrable (fun s => f s * strip s x) := by
  simp only [strip,mul_sub,mul_one]
  exact hf.sub (inverse_integrable hf x)

lemma contour_strip {f : ℝ → ℂ} (hf : Integrable f) (x : ℝ) :
    contour (fun s => f s * strip s x) = inverse f 0 - inverse f x := by
  simp only [strip,mul_sub,mul_one]
  rw [contour_sub hf (inverse_integrable hf x),inverse_zero,inverse]

lemma strip_product_integrable {f : ℝ → ℂ} (hf : Integrable f) (b : ℝ) :
    Integrable (uncurry (fun s x => f s * strip s x))
      (volume.prod (volume.restrict (Ioc 0 b))) := by
  have hm : Continuous (fun p : ℝ × ℝ => strip p.1 p.2) := by
    have := continuous_line
    unfold strip
    fun_prop
  have hb : Integrable (fun x : ℝ => 1+Real.exp (-x)) (volume.restrict (Ioc 0 b)) :=
    (show Continuous (fun x : ℝ => 1+Real.exp (-x)) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  apply (hf.norm.mul_prod hb).mono' (hf.1.comp_fst.mul hm.aestronglyMeasurable)
  filter_upwards with p
  change ‖f p.1 * strip p.1 p.2‖ ≤ ‖f p.1‖ * (1+Real.exp (-p.2))
  rw [norm_mul,strip]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [norm_one,Complex.norm_exp,Complex.mul_re,Complex.neg_re,line_re,Complex.ofReal_im,
    Complex.ofReal_re,mul_zero,sub_zero,neg_one_mul]

structure Pair (f g : ℝ → ℂ) (m : ℂ) : Prop where
  inner : ∀ s, Integrable (fun t => g t * form s t)
  outer : Integrable (fun s => f s * contour (fun t => g t * form s t))
  value : contour (fun s => f s * contour (fun t => g t * form s t)) = m

theorem pair_ramp {f : ℝ → ℂ} (hf : Integrable f) {b : ℝ} (hb : 0 ≤ b) :
    Pair f (ramp b) (inverse f 0 - inverse f b) where
  inner s := inner_ramp_integrable s b
  outer := by simp_rw [inner_ramp _ hb]; exact strip_integrable hf b
  value := by simp_rw [inner_ramp _ hb]; exact contour_strip hf b

theorem pair_curve {f : ℝ → ℂ} (hf : Integrable f) (b : ℝ) :
    Pair f (curve b) (∫ x in Ioc 0 b, inverse f 0 - inverse f x) where
  inner s := curve_mul_integrable b (inner_ramp_integrable s 0)
  outer := by
    simp_rw [inner_curve,← integral_const_mul]
    exact (strip_product_integrable hf b).integral_prod_left
  value := by
    simp_rw [inner_curve,← integral_const_mul,← contour_strip hf]
    unfold contour
    rw [integral_integral_swap (strip_product_integrable hf b),integral_div]

end SpectralChen.Mellin
end
end

-- MellinGram.lean
section
noncomputable section
namespace SpectralChen.Mellin
open MeasureTheory Set

lemma contour_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    contour (fun s => f s + g s) = contour f + contour g := by
  rw [contour,contour,contour,integral_add hf hg,add_div]

namespace Pair
variable {f g h : ℝ → ℂ} {x y : ℂ}

theorem add_left (hf : Pair f h x) (hg : Pair g h y) :
    Pair (fun s => f s + g s) h (x+y) where
  inner := hf.inner
  outer := by simp only [add_mul]; exact hf.outer.add hg.outer
  value := by simp only [add_mul]; rw [contour_add hf.outer hg.outer,hf.value,hg.value]

theorem add_right (hf : Pair h f x) (hg : Pair h g y) :
    Pair h (fun s => f s + g s) (x+y) where
  inner s := by simp only [add_mul]; exact (hf.inner s).add (hg.inner s)
  outer := by
    simp_rw [add_mul,contour_add (hf.inner _) (hg.inner _),mul_add]
    exact hf.outer.add hg.outer
  value := by
    simp_rw [add_mul,contour_add (hf.inner _) (hg.inner _),mul_add]
    rw [contour_add hf.outer hg.outer,hf.value,hg.value]

theorem scale_left (hf : Pair f g x) (c : ℂ) :
    Pair (fun s => c * f s) g (c*x) where
  inner := hf.inner
  outer := by simp only [mul_assoc]; exact hf.outer.const_mul _
  value := by simp only [mul_assoc]; rw [contour_mul,hf.value]

theorem scale_right (hf : Pair f g x) (c : ℂ) :
    Pair f (fun s => c * g s) (c*x) where
  inner s := by simp only [mul_assoc]; exact (hf.inner s).const_mul _
  outer := by simp_rw [mul_assoc c,contour_mul c,mul_left_comm _ c]; exact hf.outer.const_mul _
  value := by simp_rw [mul_assoc c,contour_mul c,mul_left_comm _ c]; rw [contour_mul,hf.value]

theorem eval (hf : Pair f g x) :
    contour (fun s => contour (fun t => f s*g t*form s t)) = x := by
  simp_rw [mul_assoc,contour_mul]
  exact hf.value

end Pair

theorem rr {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
    Pair (ramp a) (ramp b) a := by
  have h := pair_ramp (ramp_integrable a) hb
  rw [inverse,inverse,ramp_inverse,ramp_inverse,sub_zero,max_eq_left ha,
    max_eq_right (sub_nonpos.mpr hab),Complex.ofReal_zero,sub_zero] at h
  exact h

theorem cr {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b ≤ a) :
    Pair (curve a) (ramp b) ((a*b-b^2/2 : ℝ):ℂ) := by
  have h := pair_ramp (curve_integrable a) hb
  rw [inverse,inverse,curve_inverse ha le_rfl,curve_inverse ha hb,sub_zero,
    max_eq_left ha,max_eq_left (sub_nonneg.mpr hab),← Complex.ofReal_sub] at h
  rwa [show a*b-b^2/2 = a^2/2-(a-b)^2/2 by ring]

lemma integral_max_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in Ioc 0 b, max (a-x) 0) = a^2/2 := by
  have hh : Continuous (fun x : ℝ => max (a-x) 0) := by fun_prop
  rw [← intervalIntegral.integral_of_le (ha.trans hab),
    ← intervalIntegral.integral_add_adjacent_intervals (hh.intervalIntegrable 0 a)
      (hh.intervalIntegrable a b)]
  have h0 : (∫ x in (0:ℝ)..a, max (a-x) 0) = ∫ x in (0:ℝ)..a, a-x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ha] at hx
    exact max_eq_left (sub_nonneg.mpr hx.2)
  have h1 : (∫ x in a..b, max (a-x) 0) = ∫ _x in a..b, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact max_eq_right (sub_nonpos.mpr hx.1)
  rw [h0,h1,intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),
    integral_id,intervalIntegral.integral_const,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem rc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Pair (ramp a) (curve b) ((a*b-a^2/2 : ℝ):ℂ) := by
  have h := pair_curve (ramp_integrable a) b
  have hi : Integrable (fun x : ℝ => max (a-x) 0) (volume.restrict (Ioc 0 b)) :=
    (show Continuous (fun x : ℝ => max (a-x) 0) by fun_prop).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  simp only [inverse,ramp_inverse,sub_zero,max_eq_left ha,← Complex.ofReal_sub] at h
  rw [integral_complex_ofReal,integral_sub (integrable_const _) hi,integral_max_sub ha hab,
    setIntegral_const,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal
      (by linarith : 0 ≤ b-0),smul_eq_mul,sub_zero,mul_comm b] at h
  exact h

theorem cc {a : ℝ} (ha : 0 ≤ a) : Pair (curve a) (curve a) ((a^3/3 : ℝ):ℂ) := by
  have h := pair_curve (curve_integrable a) a
  have he : (∫ x in Ioc 0 a, inverse (curve a) 0 - inverse (curve a) x) =
      ∫ x in Ioc 0 a, ((a*x-x^2/2:ℝ):ℂ) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    change inverse (curve a) 0 - inverse (curve a) x = ((a*x-x^2/2:ℝ):ℂ)
    rw [inverse,inverse,curve_inverse ha le_rfl,curve_inverse ha hx.1.le,sub_zero,
      max_eq_left ha,max_eq_left (sub_nonneg.mpr hx.2),← Complex.ofReal_sub]
    congr 1
    ring
  rw [he,integral_complex_ofReal,← intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_div,integral_id,integral_pow] at h
  convert h using 2
  norm_num
  ring

end SpectralChen.Mellin
end
end
