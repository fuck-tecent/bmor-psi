import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsGammaStirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace AM103
open Real
noncomputable section

def q (x : ℝ) : ℝ := x * (Real.log x - 1)

def ent (x y r : ℝ) : ℝ :=
  q x + q y - q (x+y) + x * Real.log (1+r) + y * Real.log ((1+r)/r)

theorem ent_bounds {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) :
    0 ≤ ent x y r ∧ ent x y r ≤ (r*x-y)^2/(r*(x+y)) := by
  let u := (1+r)*x/(x+y)
  let v := ((1+r)/r)*y/(x+y)
  have huv : 0 < u ∧ 0 < v := by dsimp [u,v]; constructor <;> positivity
  have hxy : 0 < x+y := by positivity
  have h1r : 0 < 1+r := by positivity
  have he : ent x y r = x * Real.log u + y * Real.log v := by
    unfold ent q u v
    rw [Real.log_div (mul_ne_zero h1r.ne' hx.ne') hxy.ne',
        Real.log_div (mul_ne_zero (div_ne_zero h1r.ne' hr.ne') hy.ne') hxy.ne',
        Real.log_mul h1r.ne' hx.ne',
        Real.log_mul (div_ne_zero h1r.ne' hr.ne') hy.ne']
    ring
  rw [he]
  constructor
  · have a := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (inv_pos.mpr huv.1)) hx.le
    have b := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (inv_pos.mpr huv.2)) hy.le
    rw [Real.log_inv] at a b
    have hzero : x*(u⁻¹-1) + y*(v⁻¹-1) = 0 := by
      unfold u v
      field_simp [hx.ne',hy.ne',hr.ne',hxy.ne',h1r.ne']; ring
    linarith
  · have a := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos huv.1) hx.le
    have b := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos huv.2) hy.le
    have heq : x*(u-1) + y*(v-1) = (r*x-y)^2/(r*(x+y)) := by
      unfold u v
      field_simp [hr.ne', hxy.ne']; ring
    linarith

theorem ent_near {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 1/2 ≤ r)
    (hd : |y-r*x| ≤ Real.sqrt x/10) : 0 ≤ ent x y r ∧ ent x y r ≤ 1/50 := by
  have hr0 : 0 < r := by linarith
  obtain ⟨h0,h1⟩ := ent_bounds hx hy hr0
  have hsq : (r*x-y)^2 ≤ x/100 := by
    have hnn : 0 ≤ Real.sqrt x/10 := by positivity
    have hds := mul_self_le_mul_self (abs_nonneg _) hd
    have he : (Real.sqrt x/10)^2 = x/100 := by nlinarith [Real.sq_sqrt hx.le]
    rw [← sq,← sq,sq_abs,he] at hds
    nlinarith only [hds]
  have hden : x/2 ≤ r*(x+y) := by
    calc
      x/2 = (1/2)*x := by ring
      _ ≤ r*x := mul_le_mul_of_nonneg_right hr hx.le
      _ ≤ r*(x+y) := by gcongr; linarith
  refine ⟨h0,h1.trans ?_⟩
  apply (div_le_iff₀ (show 0 < r*(x+y) by positivity)).mpr
  linarith

end
end AM103

namespace AM103
open AnalyticNumberTheory.AnalyticTools.Gamma
noncomputable section

def argZ (s t : ℝ) : ℂ := (s:ℂ) + (t:ℂ)*Complex.I

def stExp (s t : ℝ) : ℂ :=
  let z := argZ s t
  Complex.log z * (z-1/2) - z + stirlingRemainder z

theorem gamma_exp (s : ℝ) {t : ℝ} (ht : 0 < t) :
    Complex.Gamma (argZ s t) = (Real.sqrt (2*Real.pi):ℂ) * Complex.exp (stExp s t) := by
  have hs := add_mul_I_mem_slitPlane s ht.ne'
  change argZ s t ∈ Complex.slitPlane at hs
  rw [complex_gamma_eq_stirling hs,Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hs),
      mul_assoc,←Complex.exp_add]
  congr 2
  unfold stExp
  ring

theorem log_norm_bounds (s : ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ Real.log ‖argZ s t‖ - Real.log t ∧
    Real.log ‖argZ s t‖ - Real.log t ≤ (s/t)^2/2 := by
  have hp : t ≤ ‖argZ s t‖ := by
    simpa [argZ,abs_of_pos ht] using (Complex.abs_im_le_norm (argZ s t))
  have hps : 0 < ‖argZ s t‖ := ht.trans_le hp
  have hnorm : ‖argZ s t‖ ^ 2 = s^2+t^2 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [argZ,pow_two]
  have hsq : (‖argZ s t‖/t)^2 = 1+(s/t)^2 := by
    rw [div_pow,hnorm,div_pow]
    field_simp
    ring
  have he := Real.log_le_sub_one_of_pos (show 0 < (‖argZ s t‖/t)^2 by positivity)
  rw [Real.log_pow,Real.log_div hps.ne' ht.ne',hsq] at he
  refine ⟨?_,by linarith⟩
  exact sub_nonneg.mpr (Real.log_le_log ht hp)

theorem im_stExp_bound {s t : ℝ} (hs : s ∈ Set.Icc (1/2:ℝ) 2) (ht : 1 ≤ t) :
    |(stExp s t).im - (q t+(s-1/2)*(Real.pi/2))| ≤ 7/t := by
  have ht0 : 0 < t := by linarith
  have hs0 : 0 ≤ s := by linarith [hs.1]
  have hformula : (stExp s t).im - (q t+(s-1/2)*(Real.pi/2)) =
      t*(Real.log ‖argZ s t‖ - Real.log t) -
        (s-1/2)*Real.arctan (s/t) + (stirlingRemainder (argZ s t)).im := by
    unfold stExp q
    simp only [Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.log_re,Complex.log_im]
    have hre : (argZ s t).re = s := by simp [argZ]
    have him : (argZ s t).im = t := by simp [argZ]
    have ha : (argZ s t).arg = Real.pi/2 - Real.arctan (s/t) := arg_add_mul_I_of_pos ht0
    rw [show (argZ s t - (1/2:ℂ)).re = s-1/2 by simp [hre],
        show (1/2:ℂ).im = 0 by norm_num,him,ha]
    ring
  obtain ⟨hl0,hl1⟩ := log_norm_bounds s ht0
  have hA : |t*(Real.log ‖argZ s t‖ - Real.log t)| ≤ 2/t := by
    rw [abs_of_nonneg (mul_nonneg ht0.le hl0)]
    have hsSq : s^2 ≤ 4 := by nlinarith [hs.2]
    calc
      _ ≤ t*((s/t)^2/2) := mul_le_mul_of_nonneg_left hl1 ht0.le
      _ = (s^2/2)/t := by field_simp
      _ ≤ 2/t := by gcongr; linarith
  have hB : |(s-1/2)*Real.arctan (s/t)| ≤ 3/t := by
    have hr0 : 0 ≤ Real.arctan (s/t) := Real.arctan_nonneg.mpr (by positivity)
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hs.1) hr0)]
    calc
      _ ≤ (3/2)*(2/t) := by
        gcongr
        · linarith [hs.2]
        · exact (Real.arctan_le_self (by positivity)).trans (by gcongr; exact hs.2)
      _ = _ := by ring
  have hC : |(stirlingRemainder (argZ s t)).im| ≤ 2/t := by
    apply (Complex.abs_im_le_norm _).trans
    have hb := norm_stirlingRemainder_strip_le hs (by rwa [abs_of_pos ht0])
    change ‖stirlingRemainder (argZ s t)‖ ≤ _ at hb
    apply hb.trans
    rw [abs_of_pos ht0]
    norm_num
    rw [show (21:ℝ)/(12*t) = (7/4)/t by ring]
    exact (div_le_div_iff_of_pos_right ht0).mpr (by norm_num)
  rw [hformula]
  have h1 := abs_sub (t*(Real.log ‖argZ s t‖ - Real.log t))
    ((s-1/2)*Real.arctan (s/t))
  have h2 := abs_add_le
    (t*(Real.log ‖argZ s t‖ - Real.log t) - (s-1/2)*Real.arctan (s/t))
    (stirlingRemainder (argZ s t)).im
  exact h2.trans ((add_le_add h1 (le_refl _)).trans
    ((add_le_add (add_le_add hA hB) hC).trans_eq (by ring)))

def ph (x y r : ℝ) : ℝ :=
  Real.pi/2 + x*Real.log (1+r) + y*Real.log ((1+r)/r)

def exponent (x y r : ℝ) : ℂ :=
  stExp (1/2) x + stExp (1/2) y - stExp 2 (x+y) + Complex.I*(ph x y r:ℂ)

theorem exponent_ratio {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Complex.Gamma (argZ (1/2) x) * Complex.Gamma (argZ (1/2) y) /
      Complex.Gamma (argZ 2 (x+y)) * Complex.exp (Complex.I * (ph x y r:ℂ)) =
    (Real.sqrt (2*Real.pi):ℂ)*Complex.exp (exponent x y r) := by
  have hxy : 0 < x+y := by positivity
  have hs : (Real.sqrt (2*Real.pi):ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [gamma_exp _ hx,gamma_exp _ hy,gamma_exp _ hxy]
  unfold exponent
  rw [Complex.exp_add,Complex.exp_sub,Complex.exp_add]
  field_simp [hs,Complex.exp_ne_zero]

theorem phase_near {x y r : ℝ} (hx : 1000 ≤ x) (hy : 100 ≤ y) (hr : 1/2 ≤ r)
    (hd : |y-r*x| ≤ Real.sqrt x/10) :
    |(exponent x y r).im| ≤ Real.pi/3 := by
  have hhx : 1 ≤ x := by linarith
  have hhy : 1 ≤ y := by linarith
  have hxy : 1 ≤ x+y := by linarith
  have h1 := im_stExp_bound (by norm_num : (1/2:ℝ) ∈ Set.Icc (1/2) 2) hhx
  have h2 := im_stExp_bound (by norm_num : (1/2:ℝ) ∈ Set.Icc (1/2) 2) hhy
  have h3 := im_stExp_bound (by norm_num : (2:ℝ) ∈ Set.Icc (1/2) 2) hxy
  rw [abs_le] at h1 h2 h3
  have hxE : 7/x ≤ 7/1000 := by gcongr
  have hyE : 7/y ≤ 7/100 := by gcongr
  have hxyE : 7/(x+y) ≤ 7/1000 := by gcongr; linarith
  have hi : (exponent x y r).im =
      (stExp (1/2) x).im + (stExp (1/2) y).im - (stExp 2 (x+y)).im + ph x y r := by
    simp [exponent]
  have hen := ent_near (by linarith : 0 < x) (by linarith : 0 < y) hr hd
  have he : q x + q y - (q (x+y) + (2-1/2)*(Real.pi/2)) + ph x y r =
      ent x y r - Real.pi/4 := by unfold ent ph; ring
  rw [hi,abs_le]
  constructor <;> nlinarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,hxE,hyE,hxyE,
    hen.1,hen.2,he,Real.pi_gt_three]

end
end AM103

namespace SignedSaddle
open AM103 AnalyticNumberTheory.AnalyticTools.Gamma
noncomputable section

def mainRe (s t : ℝ) : ℝ :=
  -(Real.pi/2)*t + (s-1/2)*Real.log t

def mainIm (s t : ℝ) : ℝ :=
  q t + (s-1/2)*(Real.pi/2)

def mainExp (s t : ℝ) : ℂ := (mainRe s t:ℂ) + Complex.I*(mainIm s t:ℂ)

def stErr (s t : ℝ) : ℂ := stExp s t - mainExp s t

theorem st_re_bound {s t : ℝ} (hs : s ∈ Set.Icc (1/2:ℝ) 2) (ht : 1 ≤ t) :
    |(stExp s t).re - mainRe s t| ≤ 15/t := by
  have ht0 : 0 < t := by linarith
  have hsqrt : 0 < Real.sqrt (2*Real.pi) := by positivity
  obtain ⟨r,hR,hr⟩ := norm_complex_gamma_strip_log_error_le hs (by rwa [abs_of_pos ht0])
  change ‖Complex.Gamma (argZ s t)‖ = _ at hR
  have hm := congrArg (fun z : ℂ => ‖z‖) (gamma_exp s ht0)
  simp only [norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hsqrt] at hm
  rw [abs_of_pos ht0, Real.rpow_def_of_pos ht0] at hR
  have he : (stExp s t).re = mainRe s t + r := by
    apply Real.exp_injective
    apply mul_left_cancel₀ hsqrt.ne'
    rw [←hm,hR,mainRe, Real.exp_add,Real.exp_add,mul_comm (s-1/2),mul_assoc,mul_assoc]
    ring
  rw [he,add_sub_cancel_left]
  apply hr.trans
  rw [abs_of_pos ht0]
  apply (div_le_div_iff_of_pos_right ht0).mpr
  norm_num [stirlingStripErrorConst]

theorem stErr_bound {s t : ℝ} (hs : s ∈ Set.Icc (1/2:ℝ) 2) (ht : 1 ≤ t) :
    ‖stErr s t‖ ≤ 22/t := by
  have hr : |(stErr s t).re| ≤ 15/t := by
    simpa [stErr,mainExp] using st_re_bound hs ht
  have hi : |(stErr s t).im| ≤ 7/t := by
    simpa [stErr,mainExp,mainIm] using im_stExp_bound hs ht
  exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add hr hi).trans_eq (by ring))

def amp (x y : ℝ) : ℝ := Real.sqrt (2*Real.pi) / ((x+y)*Real.sqrt (x+y))

def phase (x y : ℝ) : ℝ := AM103.ent x y 1

def model (x y : ℝ) : ℂ :=
  (amp x y:ℂ) * Complex.exp (Complex.I*((phase x y - 3*Real.pi/4):ℂ))

def gammaKernel (x y : ℝ) : ℂ :=
  Complex.Gamma (argZ (1/2) x)*Complex.Gamma (argZ (1/2) y)*
    Complex.exp (Complex.I*((x+y)*Real.log 2:ℝ)) / Complex.Gamma (argZ 2 (x+y))

def totalErr (x y : ℝ) : ℂ := stErr (1/2) x + stErr (1/2) y - stErr 2 (x+y)

theorem totalErr_bound {T x y : ℝ} (hT : 100 ≤ T) (hx : T ≤ x) (hy : T ≤ y) :
    ‖totalErr x y‖ ≤ 66/T := by
  have hx1 : 1 ≤ x := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hv1 : 1 ≤ x+y := by linarith
  have hxE := stErr_bound (by norm_num : (1/2:ℝ) ∈ Set.Icc (1/2) 2) hx1
  have hyE := stErr_bound (by norm_num : (1/2:ℝ) ∈ Set.Icc (1/2) 2) hy1
  have hvE := stErr_bound (by norm_num : (2:ℝ) ∈ Set.Icc (1/2) 2) hv1
  have hT0 : 0 < T := by linarith
  have hxE' : 22/x ≤ 22/T := by gcongr
  have hyE' : 22/y ≤ 22/T := by gcongr
  have hvE' : 22/(x+y) ≤ 22/T := by gcongr; linarith
  calc
    _ ≤ ‖stErr (1/2) x‖ + ‖stErr (1/2) y‖ + ‖stErr 2 (x+y)‖ := by
      unfold totalErr
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
    _ ≤ 22/T + 22/T + 22/T := add_le_add
      (add_le_add (hxE.trans hxE') (hyE.trans hyE')) (hvE.trans hvE')
    _ = _ := by ring

theorem main_exp_sum (x y : ℝ) :
    mainExp (1/2) x + mainExp (1/2) y - mainExp 2 (x+y) +
      Complex.I*((x+y)*Real.log 2:ℝ) =
        ((-(3/2)*Real.log (x+y):ℝ):ℂ) + Complex.I*((phase x y - 3*Real.pi/4):ℝ) := by
  unfold mainExp mainIm mainRe phase AM103.ent
  norm_num
  ring

theorem real_amp_exp {x y : ℝ} (h : 0 < x+y) :
    Real.sqrt (2*Real.pi) * Real.exp (-(3/2)*Real.log (x+y)) = amp x y := by
  have he : -(3/2)*Real.log (x+y) =
      -(Real.log (x+y) + Real.log (Real.sqrt (x+y))) := by
    rw [Real.log_sqrt h.le]
    ring
  rw [he,Real.exp_neg,Real.exp_add,Real.exp_log h,Real.exp_log (Real.sqrt_pos.mpr h)]
  unfold amp
  exact (div_eq_mul_inv _ _).symm

theorem gammaKernel_model {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    gammaKernel x y = model x y * Complex.exp (totalErr x y) := by
  have hxy : 0 < x+y := by positivity
  have hS : (Real.sqrt (2*Real.pi):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsum : stExp (1/2) x + stExp (1/2) y - stExp 2 (x+y) +
       Complex.I*((x+y)*Real.log 2:ℝ) =
        ((-(3/2)*Real.log (x+y):ℝ):ℂ) + Complex.I*((phase x y - 3*Real.pi/4):ℝ) +
          totalErr x y := by
    rw [←main_exp_sum]
    unfold totalErr stErr
    ring
  unfold gammaKernel
  rw [gamma_exp _ hx,gamma_exp _ hy,gamma_exp _ hxy]
  calc
    _ = (Real.sqrt (2*Real.pi):ℂ) *
          Complex.exp (stExp (1/2) x + stExp (1/2) y - stExp 2 (x+y) + Complex.I*((x+y)*Real.log 2:ℝ)) := by
      rw [Complex.exp_add,Complex.exp_sub,Complex.exp_add]
      field_simp [hS,Complex.exp_ne_zero]
    _ = _ := by
      rw [hsum,Complex.exp_add,Complex.exp_add,←Complex.ofReal_exp]
      unfold model
      rw [←mul_assoc,←mul_assoc,←Complex.ofReal_mul,real_amp_exp hxy]
      push_cast
      rfl

theorem model_norm {x y : ℝ} (h : 0 < x+y) : ‖model x y‖ = amp x y := by
  have ha : 0 ≤ amp x y := by unfold amp; positivity
  rw [model,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,Complex.norm_exp]
  simp

theorem gamma_model_error {T x y : ℝ} (hT : 100 ≤ T) (hx : T ≤ x) (hy : T ≤ y) :
    ‖gammaKernel x y - model x y‖ ≤ (132/T)*amp x y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hxy : 0 < x+y := by positivity
  have hE := totalErr_bound hT hx hy
  have h1 : 66/T ≤ 1 := by
    apply (div_le_iff₀ (show 0 < T by linarith)).mpr
    linarith
  rw [gammaKernel_model hx0 hy0]
  have he : model x y * Complex.exp (totalErr x y) - model x y =
      model x y * (Complex.exp (totalErr x y) - 1) := by ring
  rw [he,norm_mul,model_norm hxy]
  have hg := Complex.norm_exp_sub_one_le (hE.trans h1)
  have ha : 0 ≤ amp x y := by unfold amp; positivity
  calc
    _ ≤ amp x y*(2*‖totalErr x y‖) := mul_le_mul_of_nonneg_left hg ha
    _ ≤ amp x y*(2*(66/T)) := by gcongr
    _ = _ := by ring


end
end SignedSaddle

namespace SignedSaddle
open Set
noncomputable section

def H (x y : ℝ) : ℝ :=
  x*Real.log x+y*Real.log y-(x+y)*Real.log (x+y)+(x+y)*Real.log 2

def D (x y : ℝ) : ℝ := Real.log y - Real.log (x+y) + Real.log 2

def DD (x y : ℝ) : ℝ := x/(y*(x+y))

theorem H_phase (x y : ℝ) : H x y = AM103.ent x y 1 := by
  unfold H AM103.ent AM103.q
  norm_num
  ring

theorem H_diag {x : ℝ} (hx : 0 < x) : H x x = 0 := by
  have h2 : x+x = 2*x := by ring
  unfold H
  rw [h2,Real.log_mul (by norm_num) hx.ne']
  ring

theorem D_diag {x : ℝ} (hx : 0 < x) : D x x = 0 := by
  have h2 : x+x = 2*x := by ring
  unfold D
  rw [h2,Real.log_mul (by norm_num) hx.ne']
  ring

theorem H_deriv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (H x) (D x y) y := by
  have hv : 0 < x+y := by positivity
  have hi : HasDerivAt (fun u : ℝ => u) 1 y := hasDerivAt_id y
  have hvd : HasDerivAt (fun u : ℝ => x+u) 1 y := hi.const_add x
  have hlogv : HasDerivAt (fun u : ℝ => Real.log (x+u)) (1/(x+y)) y := by
    simpa [Function.comp_def,one_div] using (Real.hasDerivAt_log hv.ne').comp y hvd
  have hlogy : HasDerivAt Real.log (y⁻¹) y := Real.hasDerivAt_log hy.ne'
  have hMain := (((hi.mul hlogy).const_add (x*Real.log x)).sub
    (hvd.mul hlogv)).add (hvd.mul_const (Real.log 2))
  convert hMain using 1
  · rfl
  · unfold D
    field_simp
    ring

theorem D_deriv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (D x) (DD x y) y := by
  have hv : 0 < x+y := by positivity
  have hi : HasDerivAt (fun u : ℝ => u) 1 y := hasDerivAt_id y
  have hvd : HasDerivAt (fun u : ℝ => x+u) 1 y := hi.const_add x
  have hlogv : HasDerivAt (fun u : ℝ => Real.log (x+u)) (1/(x+y)) y := by
    simpa [Function.comp_def,one_div] using (Real.hasDerivAt_log hv.ne').comp y hvd
  have hm := ((Real.hasDerivAt_log hy.ne').sub hlogv).add_const (Real.log 2)
  convert hm using 1
  · rfl
  · unfold DD
    field_simp
    ring

theorem speed_lower {T x y : ℝ} (hT : 0 < T) (hx : x ∈ Icc T (2*T)) (hy : y ∈ Icc T (2*T)) :
    |y-x|/(4*T) ≤ |D x y| := by
  have hx0 : 0 < x := hT.trans_le hx.1
  have hy0 : 0 < y := hT.trans_le hy.1
  have hv0 : 0 < x+y := by positivity
  have h2y : 0 < 2*y := by positivity
  have he : D x y = Real.log (2*y/(x+y)) := by
    unfold D
    rw [Real.log_div h2y.ne' hv0.ne',Real.log_mul (by norm_num) hy0.ne']
    ring
  by_cases h : x ≤ y
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hv0 h2y)
    rw [Real.log_div hv0.ne' h2y.ne',Real.log_mul (by norm_num) hy0.ne'] at hlog
    have hl : (y-x)/(2*y) ≤ D x y := by
      have hdiv : (y-x)/(2*y) = 1-(x+y)/(2*y) := by field_simp; ring
      rw [hdiv,D]
      linarith
    calc
      _ = (y-x)/(4*T) := by rw [abs_of_nonneg (sub_nonneg.mpr h)]
      _ ≤ (y-x)/(2*y) := by
        apply div_le_div_of_nonneg_left (sub_nonneg.mpr h) h2y
        linarith [hy.2]
      _ ≤ _ := hl.trans (le_abs_self _)
  · have hxy : y ≤ x := (lt_of_not_ge h).le
    have hlog := Real.log_le_sub_one_of_pos (div_pos h2y hv0)
    have hl : (x-y)/(x+y) ≤ -D x y := by
      have heq : (x-y)/(x+y) = 1-(2*y)/(x+y) := by field_simp; ring
      rw [heq,he]
      linarith
    calc
      _ = (x-y)/(4*T) := by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy)]
      _ ≤ (x-y)/(x+y) := by
        apply div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hv0
        linarith [hx.2,hy.2]
      _ ≤ _ := hl.trans (neg_le_abs _)

theorem accel_upper {T x y : ℝ} (hT : 0 < T) (hx : T ≤ x) (hy : T ≤ y) :
    0 ≤ DD x y ∧ DD x y ≤ 1/T := by
  have hx0 := hT.trans_le hx
  have hy0 := hT.trans_le hy
  unfold DD
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ (x+y)/(y*(x+y)) := by gcongr; linarith
    _ = 1/y := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left zero_le_one hT hy

def rescaled (x u : ℝ) : ℝ := H x (x+u*Real.sqrt x) - u^2/4

def rescaledDeriv (x u : ℝ) : ℝ := Real.sqrt x * D x (x+u*Real.sqrt x) - u/2

theorem rescaled_deriv {x u : ℝ} (hx : 0 < x) (hy : 0 < x+u*Real.sqrt x) :
    HasDerivAt (rescaled x) (rescaledDeriv x u) u := by
  have hlin := ((hasDerivAt_id u).mul_const (Real.sqrt x)).const_add x
  have hh := (H_deriv hx hy).comp u hlin
  have hdr := (hh.sub (((hasDerivAt_id u).pow 2).div_const 4))
  convert hdr using 1
  · rfl
  · unfold rescaledDeriv
    norm_num
    ring

theorem rescaled_deriv2 {x u : ℝ} (hx : 0 < x) (hy : 0 < x+u*Real.sqrt x) :
    HasDerivAt (rescaledDeriv x) (x*DD x (x+u*Real.sqrt x)-1/2) u := by
  have hlin := ((hasDerivAt_id u).mul_const (Real.sqrt x)).const_add x
  have hh := (D_deriv hx hy).comp u hlin
  have hdr := (hh.const_mul (Real.sqrt x)).sub ((hasDerivAt_id u).div_const 2)
  convert hdr using 1
  · rfl
  · linear_combination -(DD x (x+u*Real.sqrt x)) * (Real.sq_sqrt hx.le)

theorem rescaled_quadratic {x R u : ℝ} (hx : 0 < x) (hR : 0 ≤ R)
    (hRx : 2*R ≤ Real.sqrt x) (hu : |u| ≤ R) :
    |rescaled x u| ≤ 3*R^3/Real.sqrt x := by
  let E : Set ℝ := Icc (-R) R
  have hxs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h0 : 0 ∈ E := ⟨by linarith,hR⟩
  have hu' : u ∈ E := abs_le.mp hu
  have bounds (w : ℝ) (hw : w ∈ E) : x/2 ≤ x+w*Real.sqrt x ∧ x+w*Real.sqrt x ≤ 3*x/2 := by
    have h1 := mul_le_mul_of_nonneg_right hw.1 hxs.le
    have h2 := mul_le_mul_of_nonneg_right hw.2 hxs.le
    have h3 := mul_le_mul_of_nonneg_right hRx hxs.le
    rw [←sq,Real.sq_sqrt hx.le] at h3
    constructor <;> nlinarith only [h1,h2,h3]
  have hit (w : ℝ) (hw : w ∈ E) :
      |x*DD x (x+w*Real.sqrt x)-1/2| ≤ 3*R/Real.sqrt x := by
    let y := x+w*Real.sqrt x
    obtain ⟨ha,hb⟩ := bounds w hw
    change x/2 ≤ y at ha
    change y ≤ 3*x/2 at hb
    have hy : 0 < y := by linarith
    have hs : 0 < x+y := by positivity
    have hn : 0 < 2*y*(x+y) := by positivity
    have hm : x*DD x y-1/2 = -((y-x)*(y+2*x)/(2*y*(x+y))) := by
      unfold DD
      field_simp [hx.ne',hy.ne',hs.ne']
      ring
    have hh : (y+2*x)/(2*y*(x+y)) ≤ 3/x := by
      apply (div_le_div_iff₀ hn hx).mpr
      have hM := mul_le_mul_of_nonneg_left hb hx.le
      have hN : 2*(x/2)*(x+x/2) ≤ 2*y*(x+y) := by gcongr
      nlinarith only [hM,hN,sq_nonneg x]
    have hDiff : |y-x| ≤ R*Real.sqrt x := by
      change |x+w*Real.sqrt x-x| ≤ _
      rw [show x+w*Real.sqrt x-x = w*Real.sqrt x by ring,abs_mul,abs_of_pos hxs]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr hw) hxs.le
    change |x*DD x y-1/2| ≤ _
    rw [hm,abs_neg,abs_div,abs_of_pos hn,abs_mul,abs_of_pos (by positivity : 0 < y+2*x),mul_div_assoc]
    calc
      _ ≤ (R*Real.sqrt x)*(3/x) := mul_le_mul hDiff hh (by positivity) (by positivity)
      _ = _ := by field_simp [hxs.ne',hx.ne']; nlinarith [Real.sq_sqrt hx.le]
  have hD0 : rescaledDeriv x 0 = 0 := by simp [rescaledDeriv,D_diag hx]
  have hE0 : rescaled x 0 = 0 := by simp [rescaled,H_diag hx]
  have hB (w : ℝ) (hw : w ∈ E) : ‖rescaledDeriv x w‖ ≤ 3*R^2/Real.sqrt x := by
    have hm := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (rescaled_deriv2 hx (by linarith [(bounds z hz).1])).hasDerivWithinAt)
      (fun z hz => by simpa only [Real.norm_eq_abs] using hit z hz) h0 hw
    rw [hD0,sub_zero,sub_zero,Real.norm_eq_abs] at hm
    exact hm.trans ((mul_le_mul_of_nonneg_left (abs_le.mpr hw) (by positivity)).trans_eq (by ring))
  have hm := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (rescaled_deriv hx (by linarith [(bounds z hz).1])).hasDerivWithinAt)
    hB h0 hu'
  rw [hE0,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at hm
  exact hm.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring))

end
end SignedSaddle

namespace SignedSaddle
open Finset Set MeasureTheory
noncomputable section

def signature (B : Finset ℝ) (y : ℝ) : ℂ :=
  (-1:ℂ)^(B.filter (fun b => b ≤ y)).card

theorem norm_signature (B : Finset ℝ) (y : ℝ) : ‖signature B y‖ = 1 := by
  simp [signature,norm_pow]

theorem signature_insert {B : Finset ℝ} {b : ℝ} (hb : b ∉ B) (y : ℝ) :
    signature (insert b B) y = if b ≤ y then -signature B y else signature B y := by
  unfold signature
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (fun he => hb (mem_filter.mp he).1),pow_succ]
    simp
  · rfl

theorem signature_measurable (B : Finset ℝ) : Measurable (signature B) := by
  induction B using Finset.induction_on with
  | empty =>
    have he : signature (∅ : Finset ℝ) = fun _ => (1:ℂ) := by funext; simp [signature]
    rw [he]
    exact measurable_const
  | insert b B hb ih =>
    have he : signature (insert b B) = fun y =>
        if y ∈ Ici b then -(signature B y) else signature B y := funext (signature_insert hb)
    rw [he]
    exact Measurable.piecewise measurableSet_Ici ih.neg ih

theorem signature_mul_integrable (B : Finset ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun y => signature B y * f y) := by
  apply hf.norm.mono' ((signature_measurable B).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with y
  change ‖signature B y * f y‖ ≤ ‖f y‖
  rw [norm_mul,norm_signature,one_mul]

def signedIntegral (B : Finset ℝ) (f : ℝ → ℂ) (a c : ℝ) : ℂ :=
  ∫ y in a..c, signature B y * f y

theorem signed_insert_left {B : Finset ℝ} {b a c : ℝ} (hb : b ∉ B)
    (ha : b ≤ a) (hac : a ≤ c) (f : ℝ → ℂ) :
    signedIntegral (insert b B) f a c = -signedIntegral B f a c := by
  unfold signedIntegral
  rw [←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr_Ioo_of_le hac
  intro x hx
  change signature (insert b B) x * f x = -(signature B x * f x)
  rw [signature_insert hb,ite_eq_left (ha.trans hx.1.le),neg_mul]

theorem signed_insert_right {B : Finset ℝ} {b a c : ℝ} (hb : b ∉ B) (hc : c ≤ b)
    (hac : a ≤ c) (f : ℝ → ℂ) :
    signedIntegral (insert b B) f a c = signedIntegral B f a c := by
  unfold signedIntegral
  apply intervalIntegral.integral_congr_Ioo_of_le hac
  intro x hx
  change signature (insert b B) x * f x = signature B x * f x
  rw [signature_insert hb,ite_eq_right (not_le.mpr (hx.2.trans_le hc))]

theorem signed_insert_mid {B : Finset ℝ} {b a c : ℝ} {f : ℝ → ℂ} (hf : Integrable f)
    (hb : b ∉ B) (ha : a ≤ b) (hc : b ≤ c) :
    signedIntegral (insert b B) f a c = signedIntegral B f a b - signedIntegral B f b c := by
  have hi := signature_mul_integrable (insert b B) hf
  calc
    _ = signedIntegral (insert b B) f a b + signedIntegral (insert b B) f b c :=
      (intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable).symm
    _ = _ := by rw [signed_insert_right hb le_rfl ha,signed_insert_left hb le_rfl hc]; rfl

def logEnds (B : Finset ℝ) (Q : ℝ → ℂ) (a c : ℝ) : ℝ :=
  ∑ b ∈ B.filter (fun b => a ≤ b ∧ b ≤ c), ‖Q b‖

theorem logEnds_mono {B B' : Finset ℝ} (h : B ⊆ B') (Q : ℝ → ℂ) (a c : ℝ) :
    logEnds B Q a c ≤ logEnds B' Q a c := by
  unfold logEnds
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ h) (fun _ _ _ => norm_nonneg _)

theorem logEnds_insert {B : Finset ℝ} {b a c : ℝ} (hb : b ∉ B) (ha : a ≤ b) (hc : b ≤ c)
    (Q : ℝ → ℂ) :
    logEnds (insert b B) Q a c = ‖Q b‖ + logEnds B Q a b + logEnds B Q b c := by
  unfold logEnds
  rw [filter_insert,ite_eq_left (show a ≤ b ∧ b ≤ c from ⟨ha,hc⟩),
    sum_insert (fun h => hb (mem_filter.mp h).1)]
  have he : (∑ p ∈ B.filter (fun p => a ≤ p ∧ p ≤ c), ‖Q p‖) =
      (∑ p ∈ B.filter (fun p => a ≤ p ∧ p ≤ b), ‖Q p‖) +
        (∑ p ∈ B.filter (fun p => b ≤ p ∧ p ≤ c), ‖Q p‖) := by
    rw [sum_filter,sum_filter,sum_filter,←sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hne : p ≠ b := fun he' => hb (he' ▸ hp)
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · simp [hlt.le,not_le.mpr hlt,(hlt.trans_le hc).le]
    · simp [hgt.le,not_le.mpr hgt,(ha.trans_lt hgt).le]
  rw [he,add_assoc]

theorem signed_integral_bound (B : Finset ℝ) {f : ℝ → ℂ} (hf : Integrable f)
    (Q : ℝ → ℂ) {e : ℝ → ℝ} (he : Integrable e) {a c : ℝ} (hac : a ≤ c)
    (hbase : ∀ u v : ℝ, a ≤ u → v ≤ c → u ≤ v →
      ‖∫ y in u..v, f y‖ ≤ ‖Q u‖ + ‖Q v‖ + ∫ y in u..v, e y) :
    ‖signedIntegral B f a c‖ ≤ ‖Q a‖ + ‖Q c‖ + 2*logEnds B Q a c + ∫ y in a..c, e y := by
  induction B using Finset.induction_on generalizing a c with
  | empty => simpa [signedIntegral,signature,logEnds] using hbase a c le_rfl le_rfl hac
  | insert b B hb ih =>
    by_cases hba : b ≤ a
    · rw [signed_insert_left hb hba hac,norm_neg]
      have hle := logEnds_mono (show B ⊆ insert b B from subset_insert _ _) Q a c
      linarith only [ih hac hbase,hle]
    · by_cases hcb : c ≤ b
      · rw [signed_insert_right hb hcb hac]
        have hle := logEnds_mono (show B ⊆ insert b B from subset_insert _ _) Q a c
        linarith only [ih hac hbase,hle]
      · have hab : a ≤ b := (lt_of_not_ge hba).le
        have hbc : b ≤ c := (lt_of_not_ge hcb).le
        have hleft := ih hab (fun u v hu hv huv => hbase u v hu (hv.trans hbc) huv)
        have hright := ih hbc (fun u v hu hv huv => hbase u v (hab.trans hu) hv huv)
        have hAdd := intervalIntegral.integral_add_adjacent_intervals
          (a:=a) (b:=b) (c:=c) he.intervalIntegrable he.intervalIntegrable
        rw [signed_insert_mid hf hb hab hbc,logEnds_insert hb hab hbc]
        have hnorm := norm_sub_le (signedIntegral B f a b) (signedIntegral B f b c)
        linarith only [hleft,hright,hAdd,hnorm]

end
end SignedSaddle

namespace SignedSaddle
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

def box (T : ℝ) : Set (ℝ × ℝ) := Icc T (2*T) ×ˢ Icc T (2*T)

def sign2 (B : Finset ℝ) (p : ℝ × ℝ) : ℂ := signature B p.1 * signature B p.2

def signedG (B : Finset ℝ) (p : ℝ × ℝ) : ℂ := sign2 B p * gammaKernel p.1 p.2

def signedM (B : Finset ℝ) (p : ℝ × ℝ) : ℂ := sign2 B p * model p.1 p.2

theorem sign2_measurable (B : Finset ℝ) : Measurable (sign2 B) :=
  ((signature_measurable B).comp measurable_fst).mul ((signature_measurable B).comp measurable_snd)

theorem sign2_norm (B : Finset ℝ) (p : ℝ × ℝ) : ‖sign2 B p‖ = 1 := by
  simp [sign2,norm_signature]

theorem gamma_line_cont {s : ℝ} (hs : 0 < s) : Continuous (fun u => Complex.Gamma (AM103.argZ s u)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have hG : DifferentiableAt ℂ Complex.Gamma (AM103.argZ s u) := by
    apply Complex.differentiableAt_Gamma
    intro m h
    have he := congrArg Complex.re h
    simp only [AM103.argZ,Complex.neg_re,Complex.natCast_re,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.I_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero] at he
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  exact hG.continuousAt.comp (by unfold AM103.argZ; fun_prop)

theorem gammaKernel_cont (T : ℝ) (_hT : 0 < T) :
    ContinuousOn (fun p : ℝ × ℝ => gammaKernel p.1 p.2) (box T) := by
  have h1 : Continuous (fun p : ℝ × ℝ => Complex.Gamma (AM103.argZ (1/2) p.1)) :=
    (gamma_line_cont (s:=1/2) (by norm_num)).comp continuous_fst
  have h2 : Continuous (fun p : ℝ × ℝ => Complex.Gamma (AM103.argZ (1/2) p.2)) :=
    (gamma_line_cont (s:=1/2) (by norm_num)).comp continuous_snd
  have h3 : Continuous (fun p : ℝ × ℝ => Complex.Gamma (AM103.argZ 2 (p.1+p.2))) :=
    (gamma_line_cont (s:=2) (by norm_num)).comp (continuous_fst.add continuous_snd)
  have h4 : Continuous (fun p : ℝ × ℝ => Complex.exp
      (Complex.I*(((p.1+p.2)*Real.log 2:ℝ):ℂ))) := by fun_prop
  apply ((h1.mul h2 |>.mul h4).continuousOn.div h3.continuousOn)
  intro p _
  have hz : 0 < (AM103.argZ 2 (p.1+p.2)).re := by norm_num [AM103.argZ]
  exact Complex.Gamma_ne_zero_of_re_pos hz


theorem model_measurable : Measurable (fun p : ℝ × ℝ => model p.1 p.2) := by
  unfold model amp phase AM103.ent AM103.q
  fun_prop


theorem signed_integrable {f : ℝ × ℝ → ℂ} {S : Set (ℝ × ℝ)} {B : Finset ℝ}
    (h : IntegrableOn f S) : IntegrableOn (fun p => sign2 B p * f p) S := by
  apply h.norm.mono' ((sign2_measurable B).aestronglyMeasurable.mul h.aestronglyMeasurable)
  filter_upwards [] with p
  change ‖sign2 B p*f p‖ ≤ ‖f p‖
  rw [norm_mul,sign2_norm,one_mul]

theorem gamma_integrable (T : ℝ) (hT : 0 < T) (B : Finset ℝ) :
    IntegrableOn (signedG B) (box T) := by
  apply signed_integrable
  exact (gammaKernel_cont T hT).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem model_plain_integrable (T : ℝ) (hT : 0 < T) :
    IntegrableOn (fun p : ℝ × ℝ => model p.1 p.2) (box T) := by
  let C := Real.sqrt (2*Real.pi)/(T*Real.sqrt T)
  have hi : IntegrableOn (fun _ : ℝ × ℝ => C) (box T) :=
    integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_ne_top (by finiteness)
  apply hi.mono' model_measurable.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc :
    MeasurableSet (box T))] with p hp
  have hsum : T ≤ p.1+p.2 := by linarith [hp.1.1,hp.2.1]
  rw [model_norm (hT.trans_le hsum)]
  apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
  exact mul_le_mul hsum (Real.sqrt_le_sqrt hsum) (Real.sqrt_nonneg _) (hT.trans_le hsum).le

theorem model_integrable (T : ℝ) (hT : 0 < T) (B : Finset ℝ) :
    IntegrableOn (signedM B) (box T) := signed_integrable (model_plain_integrable T hT)

theorem box_volume {T : ℝ} (hT : 0 ≤ T) : (volume : Measure (ℝ × ℝ)).real (box T) = T^2 := by
  rw [measureReal_def,box,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc]
  rw [show 2*T-T=T by ring,ENNReal.toReal_mul,ENNReal.toReal_ofReal hT,pow_two]

theorem gamma_model_integral {T : ℝ} (hT : 100 ≤ T) (B : Finset ℝ) :
    ‖(∫ p in box T, signedG B p) - ∫ p in box T, signedM B p‖ ≤
      132*Real.sqrt (2*Real.pi)/Real.sqrt T := by
  have hT0 : 0 < T := by linarith
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT0
  have hv : MeasurableSet (box T) := measurableSet_Icc.prod measurableSet_Icc
  let C : ℝ := 132*Real.sqrt (2*Real.pi)/(T^2*Real.sqrt T)
  have hf : ∀ p ∈ box T, ‖signedG B p-signedM B p‖ ≤ C := by
    intro p hp
    have hh : ‖signedG B p-signedM B p‖ = ‖gammaKernel p.1 p.2-model p.1 p.2‖ := by
      unfold signedG signedM
      rw [←mul_sub,norm_mul,sign2_norm,one_mul]
    rw [hh]
    refine (gamma_model_error hT hp.1.1 hp.2.1).trans ?_
    have hvp : T ≤ p.1+p.2 := by linarith [hp.1.1,hp.2.1]
    have hW : T*Real.sqrt T ≤ (p.1+p.2)*Real.sqrt (p.1+p.2) :=
      mul_le_mul hvp (Real.sqrt_le_sqrt hvp) hsT.le (by linarith)
    have hA : amp p.1 p.2 ≤ Real.sqrt (2*Real.pi)/(T*Real.sqrt T) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hW
    calc
      _ ≤ (132/T)*(Real.sqrt (2*Real.pi)/(T*Real.sqrt T)) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
      _ = _ := by unfold C; ring
  rw [←integral_sub (gamma_integrable T hT0 B) (model_integrable T hT0 B)]
  have hi : IntegrableOn (fun _ : ℝ × ℝ => C) (box T) :=
    integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_ne_top (by finiteness)
  have he := norm_integral_le_of_norm_le hi (by
    filter_upwards [ae_restrict_mem hv] with p hp
    exact hf p hp)
  have hm : (∫ p in box T, C) = T^2*C := by
    rw [setIntegral_const,box_volume hT0.le,smul_eq_mul]
  rw [hm] at he
  refine he.trans_eq ?_
  unfold C
  field_simp

end
end SignedSaddle

namespace SignedSaddle
open Set
noncomputable section

def wave (x y : ℝ) : ℂ :=
  Complex.exp (Complex.I*((H x y-3*Real.pi/4:ℝ):ℂ))

def ampDeriv (x y : ℝ) : ℝ := -(3/2)*amp x y/(x+y)

def farPrim (x y : ℝ) : ℂ := model x y/(Complex.I*(D x y:ℂ))

def farErr (x y : ℝ) : ℂ :=
  wave x y * ((ampDeriv x y*D x y - amp x y*DD x y:ℝ):ℂ) /
    (Complex.I*(D x y:ℂ)^2)

theorem amp_deriv {x y : ℝ} (hv : 0 < x+y) :
    HasDerivAt (amp x) (ampDeriv x y) y := by
  have hs := Real.sqrt_pos.mpr hv
  have hlin : HasDerivAt (fun t : ℝ => x+t) 1 y := (hasDerivAt_id y).const_add x
  have hS : HasDerivAt (fun t : ℝ => Real.sqrt (x+t)) (1/(2*Real.sqrt (x+y))) y := by
    simpa only [Function.comp_def,mul_one] using
      (Real.hasDerivAt_sqrt hv.ne').comp y hlin
  have hden := hlin.mul hS
  have hnum := hasDerivAt_const y (Real.sqrt (2*Real.pi))
  have hf := hnum.div hden (mul_ne_zero hv.ne' hs.ne')
  convert hf using 1
  · rfl
  · unfold ampDeriv amp
    simp only [Pi.mul_apply,zero_mul,one_mul,zero_sub]
    have he : Real.sqrt (x+y)+(x+y)*(1/(2*Real.sqrt (x+y))) =
        (3/2)*Real.sqrt (x+y) := by
      field_simp
      nlinarith [Real.sq_sqrt hv.le]
    rw [he]
    field_simp

theorem wave_deriv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (wave x) (Complex.I*(D x y:ℂ)*wave x y) y := by
  have h0 := ((H_deriv hx hy).sub_const (3*Real.pi/4)).ofReal_comp
  have hh := (h0.const_mul Complex.I).cexp
  convert hh using 1
  · rfl
  · unfold wave
    ring

theorem wave_norm (x y : ℝ) : ‖wave x y‖ = 1 := by
  rw [wave,Complex.norm_exp]
  simp

theorem model_wave (x y : ℝ) : model x y = (amp x y:ℂ)*wave x y := by
  rw [model,wave,phase,H_phase]
  push_cast
  rfl

theorem model_deriv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (model x)
      ((ampDeriv x y:ℂ)*wave x y + model x y*(Complex.I*(D x y:ℂ))) y := by
  have hA := (amp_deriv (x:=x) (y:=y) (by positivity)).ofReal_comp
  have hW := wave_deriv hx hy
  have h0 := hA.mul hW
  convert h0 using 1
  · funext y
    exact model_wave x y
  · rw [model_wave]
    ring

theorem farPrim_deriv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hD : D x y ≠ 0) :
    HasDerivAt (farPrim x) (model x y + farErr x y) y := by
  have hd := (((D_deriv hx hy).ofReal_comp).const_mul Complex.I)
  have hd0 : Complex.I*(D x y:ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hD)
  have h := (model_deriv hx hy).div hd hd0
  convert h using 1
  · rfl
  · rw [model_wave]
    unfold farErr
    push_cast
    field_simp [Complex.I_ne_zero,Complex.ofReal_ne_zero.mpr hD]
    ring

theorem amp_bound {T x y : ℝ} (hT : 0 < T) (hx : T ≤ x) (hy : T ≤ y) :
    0 ≤ amp x y ∧ amp x y ≤ 3/(T*Real.sqrt T) := by
  have hxy : 0 < x+y := by linarith
  have hn : T ≤ x+y := by linarith
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hR : Real.sqrt (2*Real.pi) ≤ 3 := by
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith [Real.pi_lt_four]⟩
  unfold amp
  refine ⟨by positivity,?_⟩
  apply (div_le_div_of_nonneg_right hR (show 0 ≤ (x+y)*Real.sqrt (x+y) by positivity)).trans
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact mul_le_mul hn (Real.sqrt_le_sqrt hn) hs.le hxy.le

theorem farPrim_bound {T x y : ℝ} (hT : 0 < T) (hx : x ∈ Icc T (2*T)) (hy : y ∈ Icc T (2*T))
    (hne : y ≠ x) :
    ‖farPrim x y‖ ≤ 12/(Real.sqrt T*|y-x|) := by
  have hxy : 0 < x+y := by linarith [hx.1,hy.1]
  have hdn := speed_lower hT hx hy
  have hdelta : 0 < |y-x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hD : 0 < |D x y| := (div_pos hdelta (by positivity)).trans_le hdn
  rw [farPrim,norm_div,model_norm hxy,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ amp x y / (|y-x|/(4*T)) :=
      div_le_div_of_nonneg_left (amp_bound hT hx.1 hy.1).1 (by positivity) hdn
    _ ≤ (3/(T*Real.sqrt T)) / (|y-x|/(4*T)) :=
      div_le_div_of_nonneg_right (amp_bound hT hx.1 hy.1).2 (by positivity)
    _ = _ := by field_simp; ring

theorem farErr_bound {T x y : ℝ} (hT : 0 < T) (hx : x ∈ Icc T (2*T)) (hy : y ∈ Icc T (2*T))
    (hne : y ≠ x) :
    ‖farErr x y‖ ≤ 66/(Real.sqrt T*|y-x|^2) := by
  have hxy : 0 < x+y := by linarith [hx.1,hy.1]
  have hxyT : T ≤ x+y := by linarith [hx.1,hy.1]
  have hdn := speed_lower hT hx hy
  have hdelta : 0 < |y-x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hdeltaT : |y-x| ≤ T := by rw [abs_le]; constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have hD : 0 < |D x y| := (div_pos hdelta (by positivity)).trans_le hdn
  have hsqrt : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hAmp := amp_bound hT hx.1 hy.1
  have hdd := accel_upper hT hx.1 hy.1
  have hder : |ampDeriv x y| ≤ (9/2)/(T^2*Real.sqrt T) := by
    have hsign : ampDeriv x y ≤ 0 := by
      unfold ampDeriv
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num : -(3/2:ℝ) ≤ 0) hAmp.1) hxy.le
    rw [abs_of_nonpos hsign,ampDeriv,←neg_div,neg_mul,neg_neg]
    calc
      _ ≤ (3/2*amp x y)/T := div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hAmp.1) hT hxyT
      _ ≤ (3/2*(3/(T*Real.sqrt T)))/T := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hAmp.2 (by norm_num)) hT.le
      _ = _ := by ring
  have heq : (|ampDeriv x y| * |D x y| + amp x y*DD x y)/|D x y|^2 =
      |ampDeriv x y| / |D x y| + (amp x y*DD x y)/|D x y|^2 := by field_simp
  rw [farErr,norm_div,norm_mul,wave_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul,
    Complex.norm_I,one_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  have h1 : |ampDeriv x y| / |D x y| ≤ 18/(Real.sqrt T*|y-x|^2) := by
    calc
      _ ≤ ((9/2)/(T^2*Real.sqrt T))/(|y-x|/(4*T)) :=
        (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hdn).trans
          (div_le_div_of_nonneg_right hder (by positivity))
      _ = 18/(Real.sqrt T * |y-x| * T) := by field_simp; norm_num
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        rw [pow_two,←mul_assoc]
        exact mul_le_mul_of_nonneg_left hdeltaT (by positivity)
  have h2 : (amp x y*DD x y)/|D x y|^2 ≤ 48/(Real.sqrt T*|y-x|^2) := by
    have hsq := pow_le_pow_left₀ (show 0 ≤ |y-x|/(4*T) by positivity) hdn 2
    calc
      _ ≤ ((3/(T*Real.sqrt T))*(1/T))/(|y-x|/(4*T))^2 :=
        (div_le_div_of_nonneg_left (mul_nonneg hAmp.1 hdd.1) (by positivity) hsq).trans
          (div_le_div_of_nonneg_right
            (mul_le_mul hAmp.2 hdd.2 hdd.1 (by positivity)) (by positivity))
      _ = _ := by field_simp; ring
  have htri := abs_sub (ampDeriv x y*D x y) (amp x y*DD x y)
  rw [abs_mul,abs_of_nonneg (mul_nonneg hAmp.1 hdd.1)] at htri
  calc
    _ ≤ _ := div_le_div_of_nonneg_right htri (sq_nonneg _)
    _ = _ := heq
    _ ≤ _ := (add_le_add h1 h2).trans_eq (by ring)

end
end SignedSaddle

namespace SignedSaddle
open Set MeasureTheory Filter
open scoped Interval
noncomputable section

def tailMajor (T x y : ℝ) : ℝ := 66/(Real.sqrt T*|y-x|^2)

theorem tailMajor_nonneg (T x y : ℝ) : 0 ≤ tailMajor T x y := by
  unfold tailMajor
  positivity

theorem farErr_meas (x : ℝ) : Measurable (farErr x) := by
  unfold farErr wave ampDeriv amp H D DD
  fun_prop

theorem model_line_meas (x : ℝ) : Measurable (model x) := by
  show Measurable (fun y : ℝ => model x y)
  unfold model amp phase AM103.ent AM103.q
  fun_prop

theorem tailMajor_meas (T x : ℝ) : Measurable (tailMajor T x) := by unfold tailMajor; fun_prop

theorem major_integral {T x a c r : ℝ} (hT : 0 < T) (hr : 0 < r)
    (hac : a ≤ c) (hside : c ≤ x-r ∨ x+r ≤ a) :
    (∫ y in a..c, tailMajor T x y) ≤ 66/(Real.sqrt T*r) := by
  let C := 66/Real.sqrt T
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hs (y : ℝ) (hy : y ∈ uIcc a c) : y ≠ x := by
    rw [uIcc_of_le hac] at hy
    intro he
    rw [he] at hy
    rcases hside with h|h <;> linarith [hy.1,hy.2]
  have hE : EqOn (tailMajor T x) (fun y => C/(x-y)^2) (uIcc a c) := by
    intro y _
    unfold tailMajor C
    rw [abs_sub_comm y x,sq_abs]
    field_simp
  rw [intervalIntegral.integral_congr hE]
  have hInt : IntervalIntegrable (fun y : ℝ => C/(x-y)^2) volume a c := by
    have hh : ContinuousOn (fun y : ℝ => (x-y)^2) (uIcc a c) := by fun_prop
    have hcN : ContinuousOn (fun _ : ℝ => C) (uIcc a c) := continuousOn_const
    exact (hcN.div hh (fun y hy => pow_ne_zero _ (sub_ne_zero.mpr (hs y hy).symm))).intervalIntegrable
  have hder (y : ℝ) (hy : y ∈ uIcc a c) :
      HasDerivAt (fun y : ℝ => C/(x-y)) (C/(x-y)^2) y := by
    have hne : x-y ≠ 0 := sub_ne_zero.mpr (hs y hy).symm
    have hl : HasDerivAt (fun y : ℝ => x-y) (-1) y := (hasDerivAt_id y).const_sub x
    have h' := (hasDerivAt_const y C).div hl hne
    convert h' using 1
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hInt]
  rcases hside with hleft|hright
  · have ha0 : 0 < x-a := by linarith
    have hc0 : 0 < x-c := by linarith
    calc
      _ ≤ C/(x-c) := sub_le_self _ (div_nonneg hC ha0.le)
      _ ≤ C/r := div_le_div_of_nonneg_left hC hr (by linarith)
      _ = _ := by unfold C; ring
  · have ha0 : 0 < a-x := by linarith
    have hc0 : 0 < c-x := by linarith
    rw [show x-c=-(c-x) by ring,show x-a=-(a-x) by ring,div_neg,div_neg]
    calc
      _ ≤ C/(a-x) := by linarith [div_nonneg hC hc0.le]
      _ ≤ C/r := div_le_div_of_nonneg_left hC hr (by linarith)
      _ = _ := by unfold C; ring

set_option maxHeartbeats 1800000 in
theorem far_local_integral {T x a c r : ℝ} (hT : 0 < T) (hx : x ∈ Icc T (2*T))
    (ha : T ≤ a) (hc : c ≤ 2*T) (hr : 0 < r) (hac : a ≤ c)
    (hside : c ≤ x-r ∨ x+r ≤ a) (B : Finset ℝ) :
    ‖signedIntegral B (model x) a c‖ ≤ 90/(Real.sqrt T*r) +
      2 * logEnds B (farPrim x) a c := by
  let g := (Icc a c).indicator (model x)
  let e := (Icc a c).indicator (tailMajor T x)
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hxf : 0 < x := hT.trans_le hx.1
  have hyT (y : ℝ) (hy : y ∈ Icc a c) : y ∈ Icc T (2*T) :=
    ⟨ha.trans hy.1,hy.2.trans hc⟩
  have hsep (y : ℝ) (hy : y ∈ Icc a c) : r ≤ |y-x| := by
    rcases hside with hl|hR
    · exact (show r ≤ -(y-x) by linarith [hy.2]).trans (neg_le_abs _)
    · exact (show r ≤ y-x by linarith [hy.1]).trans (le_abs_self _)
  have hne (y : ℝ) (hy : y ∈ Icc a c) : y ≠ x := by
    intro he
    have hh := hsep y hy
    simp [he] at hh
    linarith
  have hDb (y : ℝ) (hy : y ∈ Icc a c) : D x y ≠ 0 := by
    have he := speed_lower hT hx (hyT y hy)
    have h := (div_pos (hr.trans_le (hsep y hy)) (by positivity : 0 < 4*T)).trans_le he
    exact abs_pos.mp h
  have hgi : Integrable g := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Icc
    have hi : IntegrableOn (fun _ : ℝ => 3/(T*Real.sqrt T)) (Icc a c) :=
      integrableOn_const isCompact_Icc.measure_ne_top (by finiteness)
    apply hi.mono' (model_line_meas x).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hy' := (hyT y hy).1
    rw [model_norm (by linarith)]
    exact (amp_bound hT hx.1 hy').2
  have hei : Integrable e := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Icc
    have hi : IntegrableOn (fun _ : ℝ => 66/(Real.sqrt T*r^2)) (Icc a c) :=
      integrableOn_const isCompact_Icc.measure_ne_top (by finiteness)
    apply hi.mono' (tailMajor_meas T x).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_of_nonneg (tailMajor_nonneg T x y)]
    unfold tailMajor
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (hsep y hy) 2) hsT.le
  have hBase (u v : ℝ) (hu : a ≤ u) (hv : v ≤ c) (huv : u ≤ v) :
      ‖∫ y in u..v, g y‖ ≤ ‖farPrim x u‖ + ‖farPrim x v‖ + ∫ y in u..v, e y := by
    have hmem : uIcc u v ⊆ Icc a c := by rw [uIcc_of_le huv]; exact Icc_subset_Icc hu hv
    have hsub : Ioc u v ⊆ Icc a c :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc hu hv)
    have hM : IntervalIntegrable (model x) volume u v := by
      exact hgi.intervalIntegrable.congr
        (fun y hy => by
          have h' : y ∈ uIcc u v := uIoc_subset_uIcc hy
          exact indicator_of_mem (hmem h') (model x))
    have hTail : IntervalIntegrable (tailMajor T x) volume u v := by
      exact hei.intervalIntegrable.congr
        (fun y hy => indicator_of_mem (hmem (uIoc_subset_uIcc hy)) (tailMajor T x))
    have hErr : IntervalIntegrable (farErr x) volume u v := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
      apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mp hTail).mono'
        (farErr_meas x).aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact farErr_bound hT hx (hyT y (hsub hy)) (hne y (hsub hy))
    have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => farPrim_deriv hxf (hT.trans_le (hyT y (hmem hy)).1) (hDb y (hmem hy)))
      (hM.add hErr)
    rw [intervalIntegral.integral_add hM hErr] at hF
    have hsplit := eq_sub_of_add_eq hF
    have hgEq : (∫ y in u..v, g y) = ∫ y in u..v, model x y :=
      intervalIntegral.integral_congr (fun y hy => indicator_of_mem (hmem hy) _)
    have heEq : (∫ y in u..v, e y) = ∫ y in u..v, tailMajor T x y :=
      intervalIntegral.integral_congr (fun y hy => indicator_of_mem (hmem hy) _)
    have hE : ‖∫ y in u..v, farErr x y‖ ≤ ∫ y in u..v, tailMajor T x y := by
      apply intervalIntegral.norm_integral_le_of_norm_le huv _ hTail
      filter_upwards [] with y hy
      exact farErr_bound hT hx (hyT y (hsub hy)) (hne y (hsub hy))
    rw [hgEq,heEq,hsplit]
    refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (le_refl _))).trans ?_
    rw [add_comm ‖farPrim x v‖]
    exact add_le_add (le_refl _) hE
  have hsigned := signed_integral_bound B hgi (farPrim x) hei hac hBase
  have hS : signedIntegral B g a c = signedIntegral B (model x) a c := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hac] at hy
    simp [g,hy]
  have hE : (∫ y in a..c, e y) = ∫ y in a..c, tailMajor T x y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hac] at hy
    simp [e,hy]
  rw [hS,hE] at hsigned
  have hQl (y : ℝ) (hy : y ∈ Icc a c) : ‖farPrim x y‖ ≤ 12/(Real.sqrt T*r) :=
    (farPrim_bound hT hx (hyT y hy) (hne y hy)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (hsep y hy) hsT.le))
  refine hsigned.trans ?_
  have hQ1 := hQl a ⟨le_rfl,hac⟩
  have hQ2 := hQl c ⟨hac,le_rfl⟩
  have he0 := major_integral hT hr hac hside
  calc
    _ ≤ 12/(Real.sqrt T*r) + 12/(Real.sqrt T*r) + 2*logEnds B (farPrim x) a c +
        66/(Real.sqrt T*r) := add_le_add (add_le_add (add_le_add hQ1 hQ2) (le_refl _)) he0
    _ = _ := by ring

end
end SignedSaddle

namespace SignedSaddle
open Set MeasureTheory
open scoped Interval
noncomputable section

def cutCost (r T b : ℝ) (x : ℝ) : ℝ :=
  (Icc (b-T) (b-r)).indicator (fun x => (b-x)⁻¹) x +
    (Icc (b+r) (b+T)).indicator (fun x => (x-b)⁻¹) x

theorem cutCost_nonneg {r T : ℝ} (hr : 0 < r) (b x : ℝ) : 0 ≤ cutCost r T b x := by
  unfold cutCost
  apply add_nonneg
  · classical
    by_cases hx : x ∈ Icc (b-T) (b-r)
    · rw [indicator_of_mem hx]
      exact inv_nonneg.mpr (by linarith [hx.2])
    · rw [indicator_of_notMem hx]
  · classical
    by_cases hx : x ∈ Icc (b+r) (b+T)
    · rw [indicator_of_mem hx]
      exact inv_nonneg.mpr (by linarith [hx.1])
    · rw [indicator_of_notMem hx]

theorem cutCost_eq {r T b x : ℝ} (hr : 0 < r) (hl : r ≤ |x-b|) (hu : |x-b| ≤ T) :
    cutCost r T b x = |x-b|⁻¹ := by
  unfold cutCost
  by_cases hx : x ≤ b
  · rw [abs_of_nonpos (sub_nonpos.mpr hx)] at hl hu ⊢
    rw [indicator_of_mem (show x ∈ Icc (b-T) (b-r) from ⟨by linarith,by linarith⟩),
        indicator_of_notMem (show x ∉ Icc (b+r) (b+T) from fun h => by linarith [h.1]),add_zero]
    congr 1
    ring
  · have hx' : b ≤ x := le_of_lt (lt_of_not_ge hx)
    rw [abs_of_nonneg (sub_nonneg.mpr hx')] at hl hu ⊢
    rw [indicator_of_notMem (show x ∉ Icc (b-T) (b-r) from fun h => by linarith [h.2]),
        indicator_of_mem (show x ∈ Icc (b+r) (b+T) from ⟨by linarith,by linarith⟩),zero_add]

theorem continuousOn_cut_left {r T b : ℝ} (hr : 0 < r) :
    ContinuousOn (fun x : ℝ => (b-x)⁻¹) (Icc (b-T) (b-r)) := by
  apply (continuousOn_const.sub continuousOn_id).inv₀
  intro x hx
  have hx' : x ≤ b-r := hx.2
  change b-x ≠ 0
  linarith

theorem continuousOn_cut_right {r T b : ℝ} (hr : 0 < r) :
    ContinuousOn (fun x : ℝ => (x-b)⁻¹) (Icc (b+r) (b+T)) := by
  apply (continuousOn_id.sub continuousOn_const).inv₀
  intro x hx
  have hx' : b+r ≤ x := hx.1
  change x-b ≠ 0
  linarith

theorem cutCost_integrable {r T : ℝ} (hr : 0 < r) (b : ℝ) : Integrable (cutCost r T b) :=
  ((continuousOn_cut_left (T:=T) (b:=b) hr).integrableOn_compact isCompact_Icc
    |>.integrable_indicator measurableSet_Icc).add
  ((continuousOn_cut_right (T:=T) (b:=b) hr).integrableOn_compact isCompact_Icc
    |>.integrable_indicator measurableSet_Icc)

theorem cutCost_integral {r T : ℝ} (hr : 0 < r) (hrT : r ≤ T) (b : ℝ) :
    ∫ x, cutCost r T b x = 2*Real.log (T/r) := by
  unfold cutCost
  rw [integral_add
    ((continuousOn_cut_left (T:=T) (b:=b) hr).integrableOn_compact isCompact_Icc
    |>.integrable_indicator measurableSet_Icc)
    ((continuousOn_cut_right (T:=T) (b:=b) hr).integrableOn_compact isCompact_Icc
    |>.integrable_indicator measurableSet_Icc),
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (by linarith : b-T ≤ b-r),
    ←intervalIntegral.integral_of_le (by linarith : b+r ≤ b+T)]
  have hR := intervalIntegral.integral_comp_sub_right (fun x : ℝ => x⁻¹)
    (a := b+r) (b := b+T) b
  rw [show b+r-b=r by ring,show b+T-b=T by ring,integral_inv_of_pos hr (hr.trans_le hrT)] at hR
  have hL := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹)
    (a := b-T) (b := b-r) b
  rw [show b-(b-T)=T by ring,show b-(b-r)=r by ring,
      integral_inv_of_pos hr (hr.trans_le hrT)] at hL
  rw [hL,hR]
  ring

theorem cutCost_box {r T : ℝ} (hr : 1 ≤ r) (hrT : r ≤ T) (b : ℝ) :
    (∫ x in Icc T (2*T), cutCost r T b x) ≤ 2*Real.log T := by
  have hr' : 0 < r := by linarith
  refine (setIntegral_le_integral (cutCost_integrable hr' b) ?_).trans ?_
  · exact Filter.Eventually.of_forall (cutCost_nonneg hr' b)
  rw [cutCost_integral hr' hrT b]
  have hT : 0 < T := hr'.trans_le hrT
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    ((div_le_iff₀ hr').2 (by nlinarith))) (by norm_num)

end
end SignedSaddle

namespace SignedSaddle
open Set MeasureTheory Filter
noncomputable section

def nearSet (T R : ℝ) : Set (ℝ × ℝ) :=
  box T ∩ { p | |p.2-p.1| ≤ R*Real.sqrt p.1 }

def breakRect (r b : ℝ) : Set (ℝ × ℝ) :=
  Icc (b-r) (b+r) ×ˢ Icc (b-r) (b+r)

def breakUnion (B : Finset ℝ) (r : ℝ) : Set (ℝ × ℝ) := ⋃ b ∈ B, breakRect r b

theorem nearSet_measurable (T R : ℝ) : MeasurableSet (nearSet T R) := by
  unfold nearSet box
  apply (measurableSet_Icc.prod measurableSet_Icc).inter
  exact (isClosed_le (by fun_prop) (by fun_prop)).measurableSet

theorem breakRect_contains {r b x y : ℝ} (hx : |x-b| ≤ r) (hy : |y-b| ≤ r) :
    (x,y) ∈ breakRect r b := by
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  obtain ⟨h3,h4⟩ := abs_le.mp hy
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem signature_same {B : Finset ℝ} {r x y : ℝ} (h : |y-x| ≤ r)
    (hu : (x,y) ∉ breakUnion B r) : signature B x = signature B y := by
  unfold signature
  congr 2
  ext b
  simp only [Finset.mem_filter]
  by_cases hb : b ∈ B
  · simp only [hb,true_and]
    constructor
    · intro hxb
      by_contra! hyb
      apply hu
      apply mem_iUnion.mpr
      refine ⟨b,mem_iUnion.mpr ⟨hb,breakRect_contains ?_ ?_⟩⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr hxb)]
        linarith [(abs_le.mp h).1]
      · rw [abs_of_nonpos (sub_nonpos.mpr hyb.le)]
        linarith [(abs_le.mp h).1]
    · intro hyb
      by_contra! hxb
      apply hu
      apply mem_iUnion.mpr
      refine ⟨b,mem_iUnion.mpr ⟨hb,breakRect_contains ?_ ?_⟩⟩
      · rw [abs_of_nonpos (sub_nonpos.mpr hxb.le)]
        linarith [(abs_le.mp h).2]
      · rw [abs_of_nonneg (sub_nonneg.mpr hyb)]
        linarith [(abs_le.mp h).2]
  · simp [hb]

theorem signature_sq (B : Finset ℝ) (x : ℝ) : signature B x * signature B x = 1 := by
  unfold signature
  rw [←pow_add]
  have h (k : ℕ) : (-1:ℂ)^(k+k) = 1 := by
    rw [show k+k=2*k by omega,pow_mul]
    norm_num
  exact h _

theorem breakRect_volume {r : ℝ} (hr : 0 ≤ r) (b : ℝ) :
    (volume : Measure (ℝ × ℝ)) (breakRect r b) = ENNReal.ofReal (4*r^2) := by
  rw [breakRect,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc]
  rw [show (b+r)-(b-r)=2*r by ring,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem breakUnion_volume {B : Finset ℝ} {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (ℝ × ℝ)) (breakUnion B r) ≤ ENNReal.ofReal ((B.card:ℝ)*(4*r^2)) := by
  calc
    _ ≤ ∑ b ∈ B, (volume : Measure (ℝ × ℝ)) (breakRect r b) :=
      measure_biUnion_finset_le B (breakRect r)
    _ = _ := by
      rw [Finset.sum_congr rfl (fun b _ => breakRect_volume hr b),Finset.sum_const,nsmul_eq_mul,
        ←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]

theorem signNear_bound {T R : ℝ} (hT : 0 < T) (hR : 0 ≤ R) (B : Finset ℝ) :
    ‖(∫ p in nearSet T R, signedM B p) - ∫ p in nearSet T R, model p.1 p.2‖ ≤
      48*R^2*(B.card:ℝ)/Real.sqrt T := by
  let r := R*Real.sqrt (2*T)
  let U := nearSet T R ∩ breakUnion B r
  have hr : 0 ≤ r := by unfold r; positivity
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hUn : U ⊆ nearSet T R := inter_subset_left
  have hUb : U ⊆ breakUnion B r := inter_subset_right
  have hsub : nearSet T R ⊆ box T := inter_subset_left
  have hvol := (measure_mono hUb).trans (breakUnion_volume (B:=B) hr)
  have hvol' : (volume : Measure (ℝ × ℝ)) U < ⊤ := hvol.trans_lt ENNReal.ofReal_lt_top
  have hreal : (volume : Measure (ℝ × ℝ)).real U ≤ (B.card:ℝ)*(4*r^2) := by
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
    rw [ENNReal.toReal_ofReal (show 0 ≤ (B.card:ℝ)*(4*r^2) by positivity)] at he
    exact he
  have hi1 := (model_integrable T hT B).mono_set hsub
  have hi2 := (model_plain_integrable T hT).mono_set hsub
  rw [←integral_sub hi1 hi2]
  have he : (∫ p in U, signedM B p-model p.1 p.2) =
      ∫ p in nearSet T R, signedM B p-model p.1 p.2 := by
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (nearSet_measurable T R) hUn
    intro p hp
    have hpn : p ∈ nearSet T R := hp.1
    have hout : p ∉ breakUnion B r := fun hb => hp.2 ⟨hpn,hb⟩
    have hle : |p.2-p.1| ≤ r := hpn.2.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hpn.1.1.2) hR)
    have he0 := signature_same (B:=B) hle hout
    unfold signedM sign2
    rw [he0,signature_sq,one_mul,sub_self]
  rw [←he]
  have hb : ∀ p ∈ U, ‖signedM B p-model p.1 p.2‖ ≤ 6/(T*Real.sqrt T) := by
    intro p hp
    have hx : T ≤ p.1 := hp.1.1.1.1
    have hy : T ≤ p.2 := hp.1.1.2.1
    have ha := (amp_bound hT hx hy).2
    have hv : 0 < p.1+p.2 := by linarith
    have hr := norm_sub_le (signedM B p) (model p.1 p.2)
    have hs : ‖signedM B p‖ = amp p.1 p.2 := by unfold signedM; rw [norm_mul,sign2_norm,one_mul,model_norm hv]
    rw [hs,model_norm hv] at hr
    exact hr.trans ((add_le_add ha ha).trans_eq (by ring))
  calc
    _ ≤ 6/(T*Real.sqrt T)*(volume : Measure (ℝ × ℝ)).real U :=
      norm_setIntegral_le_of_norm_le_const hvol' hb
    _ ≤ 6/(T*Real.sqrt T)*((B.card:ℝ)*(4*r^2)) :=
      mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = _ := by
      unfold r
      rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*T)]
      field_simp
      ring

end
end SignedSaddle

namespace SignedSaddle
open Set Filter
open scoped Topology
noncomputable section

def ampShift (w : ℝ) : ℝ := Real.sqrt (2*Real.pi)/((2+w)*Real.sqrt (2+w))

def centerAmp : ℝ := Real.sqrt Real.pi/2

def osc (u : ℝ) : ℂ :=
  (centerAmp:ℂ)*Complex.exp (Complex.I*((u^2/4-3*Real.pi/4:ℝ):ℂ))

theorem ampShift_zero : ampShift 0 = centerAmp := by
  unfold ampShift centerAmp
  rw [add_zero,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have h : (Real.sqrt 2:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp

theorem ampShift_cont : ContinuousAt ampShift 0 := by
  unfold ampShift
  have hlinear : Continuous (fun w : ℝ => 2+w) := continuous_const.add continuous_id
  have hden := hlinear.mul (Real.continuous_sqrt.comp hlinear)
  exact continuousAt_const.div hden.continuousAt (by
    change (2+0)*Real.sqrt (2+0) ≠ 0
    positivity)

theorem amp_rescale {x u : ℝ} (hx : 0 < x)
    (hy : 0 < x + (x+u*Real.sqrt x)) :
    x*Real.sqrt x * amp x (x+u*Real.sqrt x) = ampShift (u/Real.sqrt x) := by
  have hxs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsc : x*(u/Real.sqrt x) = u*Real.sqrt x := by
    field_simp
    linear_combination -u*Real.sq_sqrt hx.le
  have he : x+(x+u*Real.sqrt x) = x*(2+u/Real.sqrt x) := by rw [mul_add,hsc]; ring
  have hR : 0 < 2+u/Real.sqrt x := pos_of_mul_pos_right (he ▸ hy) hx.le
  unfold amp ampShift
  rw [he,Real.sqrt_mul hx.le]
  have hs2 := (Real.sqrt_pos.mpr hR).ne'
  have h := hR.ne'
  field_simp

theorem norm_osc (u : ℝ) : ‖osc u‖ = centerAmp := by
  rw [osc,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by unfold centerAmp; positivity),Complex.norm_exp]
  simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,Real.exp_zero,mul_one]

theorem wave_dist (a b : ℝ) :
    ‖Complex.exp (Complex.I*(a:ℂ)) - Complex.exp (Complex.I*(b:ℂ))‖ ≤ |a-b| := by
  have he : Complex.exp (Complex.I*(a:ℂ)) =
      Complex.exp (Complex.I*(b:ℂ))*Complex.exp (Complex.I*((a-b:ℝ):ℂ)) := by
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  have hm : ‖Complex.exp (Complex.I*(b:ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
  rw [he]
  rw [show Complex.exp (Complex.I*(b:ℂ))*Complex.exp (Complex.I*((a-b:ℝ):ℂ)) -
      Complex.exp (Complex.I*(b:ℂ)) = Complex.exp (Complex.I*(b:ℂ)) *
        (Complex.exp (Complex.I*((a-b:ℝ):ℂ))-1) by ring,norm_mul,hm,one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le

theorem scaled_model_close (R ε : ℝ) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ x u : ℝ, T ≤ x → |u| ≤ R →
      ‖((x*Real.sqrt x:ℝ):ℂ)*model x (x+u*Real.sqrt x)-osc u‖ < ε := by
  obtain ⟨d,hd,hc⟩ := Metric.continuousAt_iff.mp ampShift_cont (ε/2) (by positivity)
  obtain ⟨W,hW⟩ := exists_gt (max 1 (max (2*R) (max (R/d) ((centerAmp*(3*R^3))/(ε/2)))))
  have hW' := lt_of_le_of_lt (le_max_right (1:ℝ) _) hW
  have hW1 := lt_of_le_of_lt (le_max_left (1:ℝ) _) hW
  have hW0 : 0 < W := by linarith
  have hWR := lt_of_le_of_lt (le_max_left (2*R) _) hW'
  have hW'' := lt_of_le_of_lt (le_max_right (2*R) _) hW'
  have hWd := lt_of_le_of_lt (le_max_left (R/d) _) hW''
  have hWε := lt_of_le_of_lt (le_max_right (R/d) _) hW''
  refine ⟨W^2,by nlinarith [mul_nonneg (show 0≤W-1 by linarith) (show 0≤W+1 by linarith)],?_⟩
  intro x u hx hu
  have hx0 : 0 < x := (sq_pos_of_pos hW0).trans_le hx
  have hxs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hxW : W ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hx
  have hRxs : 2*R ≤ Real.sqrt x := hWR.le.trans hxW
  have huR := (abs_le.mp hu).1
  have hux : 0 < x+(x+u*Real.sqrt x) := by
    have h1 := mul_le_mul_of_nonneg_right huR hxs.le
    have h2 := mul_le_mul_of_nonneg_right hRxs hxs.le
    rw [←sq,Real.sq_sqrt hx0.le] at h2
    nlinarith only [h1,h2,hx0]
  have hfrac : |u/Real.sqrt x| < d := by
    rw [abs_div,abs_of_pos hxs]
    refine (div_le_div_of_nonneg_left (abs_nonneg u) hW0 hxW).trans_lt ?_
    apply (div_lt_iff₀ hW0).mpr
    exact hu.trans_lt (by rw [mul_comm]; exact (div_lt_iff₀ hd).mp hWd)
  have hval : |ampShift (u/Real.sqrt x)-centerAmp| < ε/2 := by
    have hh := hc (x:=u/Real.sqrt x) (by simpa only [Real.dist_eq,sub_zero] using hfrac)
    simpa only [Real.dist_eq,ampShift_zero] using hh
  have hp := rescaled_quadratic hx0 hR hRxs hu
  have hmodel :
      (((x*Real.sqrt x:ℝ):ℂ)*model x (x+u*Real.sqrt x)) =
        (ampShift (u/Real.sqrt x):ℂ) *
          Complex.exp (Complex.I*((H x (x+u*Real.sqrt x)-3*Real.pi/4:ℝ):ℂ)) := by
    unfold model phase
    rw [H_phase,←mul_assoc,←Complex.ofReal_mul,amp_rescale hx0 hux]
    push_cast
    rfl
  rw [hmodel,osc]
  let A := ampShift (u/Real.sqrt x)
  let c := centerAmp
  let z := H x (x+u*Real.sqrt x)-3*Real.pi/4
  let w := u^2/4-3*Real.pi/4
  change ‖(A:ℂ)*Complex.exp (Complex.I*(z:ℂ)) -
     (c:ℂ)*Complex.exp (Complex.I*(w:ℂ))‖ < ε
  have hzc : ‖Complex.exp (Complex.I*(z:ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
  have hc0 : 0 ≤ c := by unfold c centerAmp; positivity
  have hw : |z-w| ≤ 3*R^3/Real.sqrt x := by
    convert hp using 2
    unfold z w rescaled
    ring
  have hWε' : c*(3*R^3/Real.sqrt x) < ε/2 := by
    calc
      _ = (c*(3*R^3))/Real.sqrt x := by ring
      _ ≤ ((c*(3*R^3))/W) := div_le_div_of_nonneg_left (by positivity) hW0 hxW
      _ < _ := (div_lt_iff₀ hW0).mpr (by
        simpa only [c,mul_comm] using
          (div_lt_iff₀ (show 0 < ε/2 by positivity)).mp hWε)
  have he : (A:ℂ)*Complex.exp (Complex.I*(z:ℂ)) - (c:ℂ)*Complex.exp (Complex.I*(w:ℂ)) =
       ((A:ℂ)-(c:ℂ))*Complex.exp (Complex.I*(z:ℂ)) +
          (c:ℂ)*(Complex.exp (Complex.I*(z:ℂ))-Complex.exp (Complex.I*(w:ℂ))) := by ring
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul,norm_mul,hzc,mul_one,←Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hc0]
  have hl : c*‖Complex.exp (Complex.I*(z:ℂ))-Complex.exp (Complex.I*(w:ℂ))‖ < ε/2 :=
    (mul_le_mul_of_nonneg_left ((wave_dist z w).trans hw) hc0).trans_lt hWε'
  change |A-c| < ε/2 at hval
  linarith only [hl,hval]

end
end SignedSaddle

namespace SignedSaddle
open Set MeasureTheory Filter
open scoped Interval Topology
noncomputable section

def scaledKernel (x u : ℝ) : ℂ :=
  ((x*Real.sqrt x:ℝ):ℂ)*model x (x+u*Real.sqrt x)

def rowNear (R x : ℝ) : ℂ := ∫ u in -R..R, scaledKernel x u

def rowOsc (R : ℝ) : ℂ := ∫ u in -R..R, osc u

def allNear (R T : ℝ) : ℂ := ∫ x in T..2*T, ((x⁻¹:ℝ):ℂ)*rowNear R x

theorem scaledKernel_meas :
    Measurable (fun p : ℝ × ℝ => scaledKernel p.1 p.2) := by
  unfold scaledKernel model amp phase AM103.ent AM103.q
  fun_prop

theorem scaledKernel_line_meas (X : ℝ) : Measurable (scaledKernel X) := by
  show Measurable (fun u : ℝ => scaledKernel X u)
  unfold scaledKernel model amp phase AM103.ent AM103.q
  fun_prop

theorem osc_cont : Continuous osc := by unfold osc; fun_prop

theorem rowNear_meas (R : ℝ) (hR : 0 ≤ R) : Measurable (rowNear R) := by
  have hneg : -R ≤ R := by linarith
  have hs : StronglyMeasurable (fun x : ℝ =>
      ∫ u in Ioc (-R) R, scaledKernel x u) :=
    scaledKernel_meas.stronglyMeasurable.integral_prod_right'
  convert hs.measurable
  rw [rowNear,intervalIntegral.integral_of_le hneg]

theorem rowNear_eq (R x : ℝ) : rowNear R x =
    (x:ℂ)*(∫ y in x-(R*Real.sqrt x)..x+(R*Real.sqrt x), model x y) := by
  have he : (Real.sqrt x) •
      (∫ u in -R..R, model x (x+Real.sqrt x*u)) =
      ∫ y in x+Real.sqrt x*(-R)..x+Real.sqrt x*R, model x y :=
    intervalIntegral.smul_integral_comp_add_mul (model x) (Real.sqrt x) x
  have hf : (fun u : ℝ => model x (x+u*Real.sqrt x)) =
      (fun u : ℝ => model x (x+Real.sqrt x*u)) := by
    funext u
    rw [mul_comm u]
  rw [show x+Real.sqrt x*(-R)=x-R*Real.sqrt x by ring,
      show x+Real.sqrt x*R=x+R*Real.sqrt x by ring,Complex.real_smul] at he
  unfold rowNear scaledKernel
  rw [intervalIntegral.integral_const_mul,hf,Complex.ofReal_mul,mul_assoc,he]

set_option maxHeartbeats 1500000 in
theorem rowNear_error (R X θ : ℝ) (hR : 0 ≤ R) (_hθ : 0 < θ)
    (hPt : ∀ u : ℝ, |u| ≤ R → ‖scaledKernel X u-osc u‖ < θ) :
    ‖rowNear R X-rowOsc R‖ ≤ 2*R*θ := by
  have hR' : -R ≤ R := by linarith
  have hs : IntervalIntegrable (scaledKernel X) volume (-R) R := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hR').mpr
    have hFinite : volume (Ioc (-R) R) ≠ ⊤ := by
      have hm : volume (Ioc (-R) R) ≤ volume (Icc (-R) R) := measure_mono Ioc_subset_Icc_self
      exact (hm.trans_lt isCompact_Icc.measure_lt_top).ne
    have hi : IntegrableOn (fun _ : ℝ => centerAmp+θ) (Ioc (-R) R) :=
      integrableOn_const hFinite (by finiteness)
    apply hi.mono' (scaledKernel_line_meas X).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu' : |u| ≤ R := abs_le.mpr ⟨hu.1.le,hu.2⟩
    have ha := norm_add_le (scaledKernel X u - osc u) (osc u)
    rw [sub_add_cancel,norm_osc] at ha
    linarith only [ha,(hPt u hu').le]
  rw [rowNear,rowOsc,←intervalIntegral.integral_sub hs (osc_cont.intervalIntegrable _ _)]
  have hNorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -R) (b := R) (C := θ)
    (f := fun u => scaledKernel X u-osc u)
    (by intro u hu; rw [uIoc_of_le hR'] at hu; exact (hPt u (abs_le.mpr ⟨hu.1.le,hu.2⟩)).le)
  rw [abs_of_nonneg (by linarith : 0 ≤ R-(-R))] at hNorm
  exact hNorm.trans_eq (by ring)

theorem rowNear_limit {R : ℝ} (hR : 0 < R) :
    Tendsto (allNear R) atTop (𝓝 ((Real.log 2:ℂ)*rowOsc R)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let θ := ε/(4*R)
  have hθ : 0 < θ := by unfold θ; positivity
  obtain ⟨X,hX,hPt⟩ := scaled_model_close R θ hR.le hθ
  apply eventually_atTop.mpr
  refine ⟨X,fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT2 : T ≤ 2*T := by linarith
  let L := rowOsc R
  have hrow : ∀ x : ℝ, T ≤ x → ‖rowNear R x-L‖ ≤ 2*R*θ :=
    fun x hx => rowNear_error R x θ hR.le hθ (fun u hu => hPt x u (hT.trans hx) hu)
  let a : ℝ → ℂ := fun x => ((x⁻¹:ℝ):ℂ)*rowNear R x
  let b : ℝ → ℂ := fun x => ((x⁻¹:ℝ):ℂ)*L
  have hb : IntervalIntegrable b volume T (2*T) := by
    apply ContinuousOn.intervalIntegrable
    have h : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc T (2*T)) := by
      apply continuousOn_id.inv₀
      rw [uIcc_of_le hT2]
      exact fun x hx => (hT0.trans_le hx.1).ne'
    exact (Complex.continuous_ofReal.comp_continuousOn h).mul continuousOn_const
  have ha : IntervalIntegrable a volume T (2*T) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT2).mpr
    have hMeas : Measurable a := by
      unfold a
      exact (Complex.continuous_ofReal.measurable.comp measurable_inv).mul (rowNear_meas R hR.le)
    have hBound : ∀ x ∈ Ioc T (2*T), ‖a x‖ ≤ T⁻¹*(2*R*θ+‖L‖) := by
      intro x hx
      have hxn : 0 < x := hT0.trans hx.1
      have h1 := norm_add_le (rowNear R x-L) L
      rw [sub_add_cancel] at h1
      unfold a
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hxn.le)]
      exact mul_le_mul (inv_anti₀ hT0 hx.1.le) (h1.trans (add_le_add (hrow x hx.1.le) (le_refl _)))
        (norm_nonneg _) (inv_nonneg.mpr hT0.le)
    have hi : IntegrableOn (fun _ : ℝ => T⁻¹*(2*R*θ+‖L‖)) (Ioc T (2*T)) :=
      integrableOn_const ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne (by finiteness)
    apply hi.mono' hMeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hBound x hx
  have hmain : (∫ x in T..2*T, b x) = (Real.log 2:ℂ)*L := by
    unfold b
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,
      integral_inv_of_pos hT0 (by positivity),mul_div_cancel_right₀ _ hT0.ne']
  rw [dist_eq_norm]
  change ‖(∫ x in T..2*T, a x) - (Real.log 2:ℂ)*L‖ < ε
  rw [←hmain,←intervalIntegral.integral_sub ha hb]
  have hC := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := T) (b := 2*T) (f := fun x => a x-b x) (C := T⁻¹*(2*R*θ))
    (by
      intro x hx
      rw [uIoc_of_le hT2] at hx
      have hxn : 0 < x := hT0.trans hx.1
      unfold a b
      rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hxn.le)]
      exact mul_le_mul (inv_anti₀ hT0 hx.1.le) (hrow x hx.1.le) (norm_nonneg _) (inv_nonneg.mpr hT0.le))
  rw [show 2*T-T=T by ring,abs_of_pos hT0] at hC
  refine hC.trans_lt ?_
  calc
    _ = ε/2 := by unfold θ; field_simp; norm_num
    _ < ε := by linarith

end
end SignedSaddle

namespace SignedSaddle
open Set MeasureTheory
open scoped Interval
noncomputable section

def fullNearSet (T R : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc T (2*T) ∧ |p.2-p.1| ≤ R*Real.sqrt p.1}

theorem fullNear_meas (T R : ℝ) : MeasurableSet (fullNearSet T R) := by
  change MeasurableSet ((Prod.fst ⁻¹' Icc T (2*T)) ∩ {p : ℝ×ℝ | |p.2-p.1| ≤ R*Real.sqrt p.1})
  apply (measurableSet_Icc.preimage measurable_fst).inter
  exact (isClosed_le (by fun_prop) (by fun_prop)).measurableSet

theorem near_subset_full (T R : ℝ) : nearSet T R ⊆ fullNearSet T R :=
  fun _ h => ⟨h.1.1,h.2⟩

theorem fullNear_rect {T R : ℝ} (hR : 0 ≤ R) :
    fullNearSet T R ⊆ Icc T (2*T) ×ˢ Icc (T-R*Real.sqrt (2*T)) (2*T+R*Real.sqrt (2*T)) := by
  intro p hp
  have h := abs_le.mp (hp.2.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp.1.2) hR))
  exact ⟨hp.1,⟨by linarith [hp.1.1,h.1],by linarith [hp.1.2,h.2]⟩⟩

theorem fullNear_model_bound {T R : ℝ} (hT : 0 < T) (hR : 0 ≤ R)
    (hr : R*Real.sqrt (2*T) ≤ T) {p : ℝ × ℝ} (hp : p ∈ fullNearSet T R) :
    ‖model p.1 p.2‖ ≤ 3/(T*Real.sqrt T) := by
  have hY := (fullNear_rect hR hp).2.1
  have hsum : T ≤ p.1+p.2 := by linarith [hp.1.1]
  have hsum' : 0 < p.1+p.2 := hT.trans_le hsum
  rw [model_norm hsum']
  have hpi : Real.sqrt (2*Real.pi) ≤ 3 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith [Real.pi_lt_four]⟩
  unfold amp
  apply (div_le_div_of_nonneg_right hpi (by positivity)).trans
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact mul_le_mul hsum (Real.sqrt_le_sqrt hsum) (Real.sqrt_nonneg _) hsum'.le

theorem fullNear_integrable {T R : ℝ} (hT : 0 < T) (hR : 0 ≤ R)
    (hr : R*Real.sqrt (2*T) ≤ T) :
    IntegrableOn (fun p : ℝ × ℝ => model p.1 p.2) (fullNearSet T R) := by
  have hfin : (volume : Measure (ℝ × ℝ)) (fullNearSet T R) ≠ ⊤ :=
    ((measure_mono (fullNear_rect (T:=T) hR)).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  have hC : IntegrableOn (fun _ : ℝ × ℝ => 3/(T*Real.sqrt T)) (fullNearSet T R) :=
    integrableOn_const hfin (by finiteness)
  apply hC.mono' model_measurable.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (fullNear_meas T R)] with p hp
  exact fullNear_model_bound hT hR hr hp

set_option maxHeartbeats 1400000 in
theorem fullNear_eq {T R : ℝ} (hT : 0 < T) (hR : 0 ≤ R)
    (hr : R*Real.sqrt (2*T) ≤ T) :
    (∫ p in fullNearSet T R, model p.1 p.2) = allNear R T := by
  let r := R*Real.sqrt (2*T)
  let f := (fullNearSet T R).indicator (fun p : ℝ × ℝ => model p.1 p.2)
  have hf : Integrable f :=
    (fullNear_integrable hT hR hr).integrable_indicator (fullNear_meas T R)
  have hfw : (∫ p in fullNearSet T R, model p.1 p.2) =
      ∫ p in Icc T (2*T) ×ˢ Icc (T-r) (2*T+r), f p := by
    rw [←integral_indicator (fullNear_meas T R),
        ←integral_indicator (measurableSet_Icc.prod measurableSet_Icc),indicator_indicator,
        inter_eq_right.mpr (fullNear_rect hR)]
  rw [hfw,Measure.volume_eq_prod,setIntegral_prod f (by
    rw [←Measure.volume_eq_prod]
    exact hf.integrableOn),allNear,intervalIntegral.integral_of_le (by linarith : T ≤ 2*T),
    ←integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  let rx := R*Real.sqrt x
  have hxr : 0 ≤ rx := by unfold rx; positivity
  have hs : rx ≤ r := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.2) hR
  have hs' : Icc (x-rx) (x+rx) ⊆ Icc (T-r) (2*T+r) :=
    Icc_subset_Icc (by linarith [hx.1]) (by linarith [hx.2])
  have hf' : (fun y : ℝ => f (x,y)) = (Icc (x-rx) (x+rx)).indicator (model x) := by
    funext y
    have hbin : (x,y) ∈ fullNearSet T R ↔ y ∈ Icc (x-rx) (x+rx) := by
      change (x ∈ Icc T (2*T) ∧ |y-x| ≤ rx) ↔ _
      rw [and_iff_right hx,abs_le]
      constructor <;> intro hh <;> exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
    by_cases h : y ∈ Icc (x-rx) (x+rx)
    · exact (indicator_of_mem (hbin.mpr h) _).trans (indicator_of_mem h _).symm
    · exact (indicator_of_notMem (h ∘ hbin.mp) _).trans (indicator_of_notMem h _).symm
  change (∫ y in Icc (T-r) (2*T+r), (fun y => f (x,y)) y) = ((x⁻¹:ℝ):ℂ)*rowNear R x
  rw [hf',←integral_indicator measurableSet_Icc,indicator_indicator,inter_eq_right.mpr hs',
      integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
      ←intervalIntegral.integral_of_le (by linarith : x-rx ≤ x+rx),rowNear_eq,
      ←mul_assoc,←Complex.ofReal_mul,inv_mul_cancel₀ (hT.trans_le hx.1).ne',
      Complex.ofReal_one,one_mul]

theorem fullNear_boundary {T R : ℝ} (hR : 0 ≤ R) :
    fullNearSet T R \ nearSet T R ⊆
      breakRect (R*Real.sqrt (2*T)) T ∪ breakRect (R*Real.sqrt (2*T)) (2*T) := by
  intro p hp
  have hx := hp.1.1
  have hv := abs_le.mp (hp.1.2.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.2) hR))
  have hy : p.2 < T ∨ 2*T < p.2 := by
    by_contra! h
    exact hp.2 ⟨⟨hx,⟨h.1,h.2⟩⟩,hp.1.2⟩
  rcases hy with hl|hu
  · left
    exact breakRect_contains (abs_le.mpr ⟨by linarith [hx.1,hv.1,hv.2],
      by linarith [hx.1,hv.1]⟩)
      (abs_le.mpr ⟨by linarith [hx.1,hv.1],by linarith [hx.1,hv.2]⟩)
  · right
    exact breakRect_contains (abs_le.mpr ⟨by linarith [hx.2,hv.2],
      by linarith [hx.2,hv.1,hv.2]⟩)
      (abs_le.mpr ⟨by linarith [hx.2,hv.1],by linarith [hx.2,hv.2]⟩)

theorem nearClip_bound {T R : ℝ} (hT : 0 < T) (hR : 0 ≤ R)
    (hr : R*Real.sqrt (2*T) ≤ T) :
    ‖allNear R T - ∫ p in nearSet T R, model p.1 p.2‖ ≤ 48*R^2/Real.sqrt T := by
  let r := R*Real.sqrt (2*T)
  let S := fullNearSet T R \ nearSet T R
  have hS' : MeasurableSet S := (fullNear_meas T R).diff (nearSet_measurable T R)
  have hS : S ⊆ fullNearSet T R := sdiff_subset
  have hv : (volume : Measure (ℝ × ℝ)) S ≤ ENNReal.ofReal (8*r^2) := by
    calc
      _ ≤ (volume : Measure (ℝ × ℝ)) (breakRect r T ∪ breakRect r (2*T)) :=
        measure_mono (fullNear_boundary hR)
      _ ≤ (volume : Measure (ℝ × ℝ)) (breakRect r T)+
          (volume : Measure (ℝ × ℝ)) (breakRect r (2*T)) := measure_union_le _ _
      _ = _ := by
        rw [breakRect_volume (by positivity),breakRect_volume (by positivity : 0 ≤ r),
            ←ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have hreal : (volume : Measure (ℝ × ℝ)).real S ≤ 8*r^2 := by
    have hv' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
    rwa [ENNReal.toReal_ofReal (by positivity)] at hv'
  rw [←fullNear_eq hT hR hr,←setIntegral_sdiff (nearSet_measurable T R) (fullNear_integrable hT hR hr) (near_subset_full T R)]
  calc
    _ ≤ 3/(T*Real.sqrt T)*(volume : Measure (ℝ × ℝ)).real S :=
      norm_setIntegral_le_of_norm_le_const (hv.trans_lt ENNReal.ofReal_lt_top)
        (fun p hp => fullNear_model_bound hT hR hr (hS hp))
    _ ≤ 3/(T*Real.sqrt T)*(8*r^2) := mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = _ := by
      dsimp [r]
      rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*T)]
      field_simp
      ring

end
end SignedSaddle

namespace SignedSaddle
open MeasureTheory Set
open scoped Interval
noncomputable section

def farSet (T R : ℝ) : Set (ℝ × ℝ) := box T \ nearSet T R

def rowCut (T R : ℝ) (B : Finset ℝ) (x : ℝ) : ℝ :=
  ∑ b ∈ B, cutCost (R*Real.sqrt T) T b x

theorem rowCut_nonneg {T R : ℝ} (hr : 0 < R*Real.sqrt T) (B : Finset ℝ) (x : ℝ) :
    0 ≤ rowCut T R B x :=
  Finset.sum_nonneg fun b _ => cutCost_nonneg hr b x

theorem rowCut_integrable {T R : ℝ} (hr : 0 < R*Real.sqrt T) (B : Finset ℝ) :
    Integrable (rowCut T R B) :=
  integrable_finsetSum _ fun b _ => cutCost_integrable hr b

theorem rowCut_integral {T R : ℝ} (hr : 1 ≤ R*Real.sqrt T) (hrT : R*Real.sqrt T ≤ T)
    (B : Finset ℝ) :
    (∫ x in Icc T (2*T), rowCut T R B x) ≤ (B.card:ℝ)*(2*Real.log T) := by
  have hr' : 0 < R*Real.sqrt T := by linarith
  unfold rowCut
  rw [integral_finsetSum _ (fun b _ => (cutCost_integrable hr' b).integrableOn)]
  calc
    _ ≤ ∑ b ∈ B, (2*Real.log T) := Finset.sum_le_sum fun b _ => cutCost_box hr hrT b
    _ = _ := by simp

theorem logEnds_cut {T R x a c : ℝ} (hT : 0 < T) (hR : 0 < R) (hx : x ∈ Icc T (2*T))
    (ha : T ≤ a) (hc : c ≤ 2*T)
    (hs : c ≤ x-R*Real.sqrt x ∨ x+R*Real.sqrt x ≤ a) (B : Finset ℝ) :
    logEnds B (farPrim x) a c ≤ (12/Real.sqrt T)*rowCut T R B x := by
  have hr : 0 < R*Real.sqrt T := by positivity
  have hr' : R*Real.sqrt T ≤ R*Real.sqrt x :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.1) hR.le
  classical
  unfold logEnds rowCut
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun b hb => ?_)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun b _ _ =>
      mul_nonneg (by positivity) (cutCost_nonneg hr b x)))
  have hb' : a ≤ b ∧ b ≤ c := (Finset.mem_filter.mp hb).2
  have hbT : b ∈ Icc T (2*T) := ⟨ha.trans hb'.1,hb'.2.trans hc⟩
  have hlo : R*Real.sqrt T ≤ |b-x| := by
    refine hr'.trans ?_
    rcases hs with hs|hs
    · exact (show R*Real.sqrt x ≤ -(b-x) by linarith [hb'.2]).trans (neg_le_abs _)
    · exact (show R*Real.sqrt x ≤ b-x by linarith [hb'.1]).trans (le_abs_self _)
  have hhi : |b-x| ≤ T :=
    abs_le.mpr ⟨by linarith [hbT.1,hx.2],by linarith [hbT.2,hx.1]⟩
  have hne : b ≠ x := sub_ne_zero.mp (abs_pos.mp (hr.trans_le hlo))
  rw [cutCost_eq hr (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]),abs_sub_comm x b]
  exact (farPrim_bound hT hx hbT hne).trans_eq (by ring)

def farRow (T R : ℝ) (B : Finset ℝ) (x : ℝ) : ℂ :=
  ∫ y in Icc T (2*T), (farSet T R).indicator (signedM B) (x,y)

theorem farSet_meas (T R : ℝ) : MeasurableSet (farSet T R) :=
  (measurableSet_Icc.prod measurableSet_Icc).diff (nearSet_measurable T R)

theorem farBox_eq {T R : ℝ} (hT : 0 < T) (B : Finset ℝ) :
    (∫ p in farSet T R, signedM B p) = ∫ x in Icc T (2*T), farRow T R B x := by
  let f := (farSet T R).indicator (signedM B)
  have hf : Integrable f :=
    ((model_integrable T hT B).mono_set sdiff_subset).integrable_indicator (farSet_meas T R)
  have hfw : (∫ p in farSet T R, signedM B p) =
      ∫ p in Icc T (2*T) ×ˢ Icc T (2*T), f p := by
    rw [←integral_indicator (farSet_meas T R),
        ←integral_indicator (measurableSet_Icc.prod measurableSet_Icc),indicator_indicator,
        inter_eq_right.mpr (by exact sdiff_subset : farSet T R ⊆ Icc T (2*T) ×ˢ Icc T (2*T))]
  rw [hfw,Measure.volume_eq_prod,setIntegral_prod f (by
    rw [←Measure.volume_eq_prod]
    exact hf.integrableOn)]
  rfl

theorem farRow_integrable {T R : ℝ} (hT : 0 < T) (B : Finset ℝ) :
    IntegrableOn (farRow T R B) (Icc T (2*T)) := by
  let f := (farSet T R).indicator (signedM B)
  have hf : Integrable f :=
    ((model_integrable T hT B).mono_set sdiff_subset).integrable_indicator (farSet_meas T R)
  have hprod : Integrable f ((volume.restrict (Icc T (2*T))).prod
      (volume.restrict (Icc T (2*T)))) := by
    rw [Measure.prod_restrict,←Measure.volume_eq_prod]
    exact hf.integrableOn
  exact hprod.integral_prod_left

def farSeg (B : Finset ℝ) (x a c : ℝ) : ℂ :=
  if a ≤ c then signedIntegral B (model x) a c else 0

theorem farRow_eq {T R x : ℝ} (hT : 0 < T) (hR : 0 < R) (hx : x ∈ Icc T (2*T))
    (B : Finset ℝ) :
    farRow T R B x = signature B x *
      (farSeg B x T (x-R*Real.sqrt x) + farSeg B x (x+R*Real.sqrt x) (2*T)) := by
  let r := R*Real.sqrt x
  let S := Ico T (x-r) ∪ Ioc (x+r) (2*T)
  let q := fun y => signature B y * model x y
  have hx0 : 0 < x := hT.trans_le hx.1
  have hr : 0 < r := by unfold r; positivity
  have hS : MeasurableSet S := measurableSet_Ico.union measurableSet_Ioc
  have hleft : Ico T (x-r) ⊆ Icc T (2*T) :=
    fun y hy => ⟨hy.1,by linarith [hy.2,hx.2]⟩
  have hright : Ioc (x+r) (2*T) ⊆ Icc T (2*T) :=
    fun y hy => ⟨by linarith [hy.1,hx.1],hy.2⟩
  have hsub : S ⊆ Icc T (2*T) := union_subset hleft hright
  have hxS (y : ℝ) : (x,y) ∈ farSet T R ↔ y ∈ S := by
    change ((x ∈ Icc T (2*T) ∧ y ∈ Icc T (2*T)) ∧ ¬
      ((x ∈ Icc T (2*T) ∧ y ∈ Icc T (2*T)) ∧ |y-x| ≤ r)) ↔ _
    simp only [hx,true_and]
    change (y ∈ Icc T (2*T) ∧ ¬ (y ∈ Icc T (2*T) ∧ |y-x| ≤ r)) ↔
      (y ∈ Ico T (x-r) ∨ y ∈ Ioc (x+r) (2*T))
    constructor
    · rintro ⟨hy,hn⟩
      have hh : r < |y-x| := lt_of_not_ge (fun he => hn ⟨hy,he⟩)
      by_cases h : y ≤ x
      · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hh
        exact Or.inl ⟨hy.1,by linarith⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))] at hh
        exact Or.inr ⟨by linarith,hy.2⟩
    · rintro (hy|hy)
      · exact ⟨hleft hy,fun h => by linarith [hy.2,(abs_le.mp h.2).1]⟩
      · exact ⟨hright hy,fun h => by linarith [hy.1,(abs_le.mp h.2).2]⟩
  have he : (fun y => (farSet T R).indicator (signedM B) (x,y)) =
      fun y => signature B x * S.indicator q y := by
    funext y
    by_cases h : y ∈ S
    · rw [indicator_of_mem ((hxS y).mpr h),indicator_of_mem h]
      unfold q signedM sign2
      rw [mul_assoc]
    · rw [indicator_of_notMem (h ∘ (hxS y).mp),indicator_of_notMem h,mul_zero]
  unfold farRow
  rw [he,integral_const_mul,←integral_indicator measurableSet_Icc,indicator_indicator,
      inter_eq_right.mpr hsub,integral_indicator hS]
  congr 1
  have hiq : IntegrableOn q (Icc T (2*T)) := by
    have hC : IntegrableOn (fun _ : ℝ => 3/(T*Real.sqrt T)) (Icc T (2*T)) :=
      integrableOn_const isCompact_Icc.measure_ne_top (by finiteness)
    apply hC.mono' (((signature_measurable B).mul (model_line_meas x)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    change ‖q y‖ ≤ _
    rw [show ‖q y‖=‖model x y‖ by unfold q; rw [norm_mul,norm_signature,one_mul],
      model_norm (by linarith [hx.1,hy.1])]
    exact (amp_bound hT hx.1 hy.1).2
  have hdis : Disjoint (Ico T (x-r)) (Ioc (x+r) (2*T)) := by
    rw [Set.disjoint_left]
    intro y hl hu
    linarith [hl.2,hu.1]
  dsimp only [S]
  rw [setIntegral_union hdis measurableSet_Ioc (hiq.mono_set hleft) (hiq.mono_set hright)]
  rw [integral_Ico_eq_integral_Ioc]
  congr 1
  · by_cases h : T ≤ x-r
    · rw [farSeg,ite_eq_left h,signedIntegral,intervalIntegral.integral_of_le h]
    · rw [farSeg,ite_eq_right h,Ioc_eq_empty (by linarith),setIntegral_empty]
  · by_cases h : x+r ≤ 2*T
    · rw [farSeg,ite_eq_left h,signedIntegral,intervalIntegral.integral_of_le h]
    · rw [farSeg,ite_eq_right h,Ioc_eq_empty (by linarith),setIntegral_empty]

theorem farRow_bound {T R x : ℝ} (hT : 0 < T) (hR : 0 < R)
    (hx : x ∈ Icc T (2*T)) (B : Finset ℝ) :
    ‖farRow T R B x‖ ≤ 180/(R*T) + (48/Real.sqrt T)*rowCut T R B x := by
  have hX : 0 < x := hT.trans_le hx.1
  let r := R*Real.sqrt x
  have hr : 0 < r := by unfold r; positivity
  have hr0 : 0 < R*Real.sqrt T := by positivity
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hr' : R*Real.sqrt T ≤ r :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.1) hR.le
  have hdiv : 90/(Real.sqrt T*r) ≤ 90/(R*T) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    calc
      _ = Real.sqrt T*(R*Real.sqrt T) := by rw [show Real.sqrt T*(R*Real.sqrt T) = R*(Real.sqrt T)^2 by ring,Real.sq_sqrt hT.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hr' hsT.le
  have hseg (a c : ℝ) (ha : T ≤ a) (hc : c ≤ 2*T)
      (hs : c ≤ x-r ∨ x+r ≤ a) :
      ‖farSeg B x a c‖ ≤ 90/(R*T)+(24/Real.sqrt T)*rowCut T R B x := by
    by_cases h : a ≤ c
    · rw [farSeg,ite_eq_left h]
      refine (far_local_integral hT hx ha hc hr h hs B).trans ?_
      refine (add_le_add hdiv (mul_le_mul_of_nonneg_left
        (logEnds_cut hT hR hx ha hc hs B) (by norm_num : 0 ≤ (2:ℝ)))).trans_eq ?_
      ring
    · rw [farSeg,ite_eq_right h,norm_zero]
      exact add_nonneg (by positivity) (mul_nonneg (by positivity) (rowCut_nonneg hr0 B x))
  rw [farRow_eq hT hR hx B,norm_mul,norm_signature,one_mul]
  refine (norm_add_le _ _).trans ((add_le_add (hseg T (x-r) le_rfl
    (by linarith [hx.2]) (Or.inl le_rfl)) (hseg (x+r) (2*T)
    (by linarith [hx.1]) le_rfl (Or.inr le_rfl))).trans_eq ?_)
  ring

theorem farBox_bound {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (hr : 1 ≤ R*Real.sqrt T) (hrT : R*Real.sqrt T ≤ T) (B : Finset ℝ) :
    ‖∫ p in farSet T R, signedM B p‖ ≤ 180/R + 96*(B.card:ℝ)*Real.log T/Real.sqrt T := by
  have hr' : 0 < R*Real.sqrt T := by linarith
  have hi : IntegrableOn (fun _ : ℝ => 180/(R*T)) (Icc T (2*T)) :=
    integrableOn_const isCompact_Icc.measure_ne_top (by finiteness)
  have hi' := ((rowCut_integrable hr' B).const_mul (48/Real.sqrt T)).integrableOn
    (s := Icc T (2*T))
  rw [farBox_eq hT B]
  have h := norm_integral_le_of_norm_le (hi.add hi') (f := farRow T R B) (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact farRow_bound hT hR hx B)
  refine h.trans ?_
  rw [integral_add' hi hi',setIntegral_const,Measure.real,Real.volume_Icc,
      show 2*T-T=T by ring,ENNReal.toReal_ofReal hT.le,smul_eq_mul,integral_const_mul]
  calc
    _ ≤ T*(180/(R*T)) +(48/Real.sqrt T)*((B.card:ℝ)*(2*Real.log T)) :=
      by exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (rowCut_integral hr hrT B) (by positivity))
    _ = _ := by field_simp; ring

end
end SignedSaddle

namespace SignedSaddle
open Complex Set MeasureTheory Filter
open scoped Topology Interval
noncomputable section

def gauss (b : ℂ) (x : ℝ) : ℂ := Complex.exp (-b*(x:ℂ)^2)
def gaussPrim (b : ℂ) (x : ℝ) : ℂ := gauss b x / (-2*b*(x:ℂ))
def gaussErr (b : ℂ) (x : ℝ) : ℂ := gauss b x / (2*b*(x:ℂ)^2)

theorem gauss_deriv (b : ℂ) (x : ℝ) :
    HasDerivAt (gauss b) ((-b*(2*(x:ℂ)))*gauss b x) x := by
  have hx : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hh := ((hx.pow 2).const_mul (-b)).cexp
  convert hh using 1
  · rfl
  · simp only [Pi.pow_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat,mul_one,gauss]
    ring

theorem gaussPrim_deriv {b : ℂ} (hb : b ≠ 0) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (gaussPrim b) (gauss b x + gaussErr b x) x := by
  have hX : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hX' := hX.const_mul (-2*b)
  have hx' : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hD : -2*b*(x:ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hb) hx'
  have hd := (gauss_deriv b x).div hX' hD
  convert hd using 1
  · rfl
  · unfold gaussErr
    field_simp [hb,hx']
    ring

theorem gauss_cont (b : ℂ) : Continuous (gauss b) := by
  unfold gauss
  fun_prop

theorem gauss_norm_le_one {b : ℂ} (h : 0 ≤ b.re) (x : ℝ) : ‖gauss b x‖ ≤ 1 := by
  rw [gauss,Complex.norm_exp]
  apply Real.exp_le_one_iff.mpr
  simp only [Complex.neg_re,←Complex.ofReal_pow,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (sq_nonneg _)

theorem gaussPrim_norm {b : ℂ} (hb : 1/4 ≤ ‖b‖) (h : 0 ≤ b.re) {x : ℝ}
    (hx : 0 < x) : ‖gaussPrim b x‖ ≤ 2/x := by
  have hb0 : 0 < ‖b‖ := by linarith
  rw [gaussPrim,norm_div,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hx]
  calc
    _ ≤ 1/(2*‖b‖*x) := div_le_div_of_nonneg_right (gauss_norm_le_one h x) (by positivity)
    _ ≤ 2/x := by
      apply (div_le_div_iff₀ (show 0 < 2*‖b‖*x by positivity) hx).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hb hx.le]

theorem gaussErr_norm {b : ℂ} (hb : 1/4 ≤ ‖b‖) (h : 0 ≤ b.re) {x : ℝ}
    (hx : 0 < x) : ‖gaussErr b x‖ ≤ 2/x^2 := by
  have hb0 : 0 < ‖b‖ := by linarith
  rw [gaussErr,norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hx]
  calc
    _ ≤ 1/(2*‖b‖*x^2) := div_le_div_of_nonneg_right (gauss_norm_le_one h x) (by positivity)
    _ ≤ 2/x^2 := by
      apply (div_le_div_iff₀ (show 0 < 2*‖b‖*x^2 by positivity) (sq_pos_of_pos hx)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg x)]

theorem tail_integral {b : ℂ} (hb : 1/4 ≤ ‖b‖) (h : 0 ≤ b.re) {a c : ℝ}
    (ha : 0 < a) (hac : a ≤ c) :
    ‖∫ x in a..c, gauss b x‖ ≤ 6/a := by
  have hb0 : b ≠ 0 := by
    intro hz
    simp [hz] at hb
    linarith
  have hc : 0 < c := ha.trans_le hac
  have hcont : ContinuousOn (gaussErr b) (uIcc a c) := by
    apply (gauss_cont b).continuousOn.div
    · exact (continuous_const.mul (Complex.continuous_ofReal.pow 2)).continuousOn
    · intro x hx
      rw [uIcc_of_le hac] at hx
      exact mul_ne_zero (mul_ne_zero (by norm_num) hb0)
        (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ha.trans_le hx.1).ne'))
  have hInt : IntervalIntegrable (gaussErr b) volume a c := hcont.intervalIntegrable
  have hG : IntervalIntegrable (gauss b) volume a c := (gauss_cont b).intervalIntegrable a c
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => by rw [uIcc_of_le hac] at hx; exact gaussPrim_deriv hb0 (ha.trans_le hx.1).ne') (hG.add hInt)
  rw [intervalIntegral.integral_add hG hInt] at he
  have hrepr : (∫ x in a..c, gauss b x) = gaussPrim b c - gaussPrim b a - ∫ x in a..c, gaussErr b x :=
    eq_sub_of_add_eq he
  have hInv : IntervalIntegrable (fun x : ℝ => 2/x^2) volume a c := by
    have hg : ContinuousOn (fun x : ℝ => x^2) (uIcc a c) :=
      (continuous_id.pow 2).continuousOn
    exact (continuousOn_const.div hg (fun x hx =>
      pow_ne_zero _ (ha.trans_le (mem_Icc.mp (uIcc_of_le hac ▸ hx)).1).ne')).intervalIntegrable
  have hv : (∫ x in a..c, (2:ℝ)/x^2) = 2/a-2/c := by
    have hder (x : ℝ) (hx : x ∈ uIcc a c) :
        HasDerivAt (fun y : ℝ => -2/y) (2/x^2) x := by
      rw [uIcc_of_le hac] at hx
      have hx0 := (ha.trans_le hx.1).ne'
      simpa only [div_eq_mul_inv,neg_mul_neg] using (hasDerivAt_inv hx0).const_mul (-2:ℝ)
    convert intervalIntegral.integral_eq_sub_of_hasDerivAt hder hInv using 1
    ring
  have hE : ‖∫ x in a..c, gaussErr b x‖ ≤ 2/a-2/c := by
    rw [←hv]
    apply intervalIntegral.norm_integral_le_of_norm_le hac _ hInv
    filter_upwards [] with x hx
    exact gaussErr_norm hb h (ha.trans_le hx.1.le)
  rw [hrepr]
  calc
    _ ≤ ‖gaussPrim b c‖ + ‖gaussPrim b a‖ + ‖∫ x in a..c, gaussErr b x‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (le_refl _))
    _ ≤ 2/c + 2/a + (2/a-2/c) :=
      by exact add_le_add (add_le_add (gaussPrim_norm hb h hc) (gaussPrim_norm hb h ha)) hE
    _ = 4/a := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) ha.le

end
end SignedSaddle

namespace SignedSaddle
open Complex Set MeasureTheory Filter
open scoped Topology Interval
noncomputable section

def damp (a : ℝ) : ℂ := (a:ℂ) - Complex.I/4

def gaussianValue (a : ℝ) : ℂ := ((Real.pi:ℂ)/damp a)^(1/2:ℂ)/2

def fresnelValue : ℂ := (Real.sqrt Real.pi:ℂ)*Complex.exp (Complex.I*(Real.pi/4:ℝ))

theorem damp_re (a : ℝ) : (damp a).re = a := by norm_num [damp,Complex.div_re]

theorem damp_im (a : ℝ) : (damp a).im = -1/4 := by norm_num [damp,Complex.div_im]

theorem damp_norm (a : ℝ) : 1/4 ≤ ‖damp a‖ := by
  have h := Complex.abs_im_le_norm (damp a)
  simpa only [damp_im,show |(-1:ℝ)/4|=1/4 by norm_num] using h

theorem damp_diff {a x : ℝ} (ha : 0 ≤ a) :
    ‖gauss (damp 0) x - gauss (damp a) x‖ ≤ a*x^2 := by
  have he : gauss (damp a) x = gauss (damp 0) x * Complex.exp ((-a*x^2:ℝ):ℂ) := by
    unfold gauss
    rw [←Complex.exp_add]
    congr 1
    unfold damp
    push_cast
    ring
  have h1 : ‖gauss (damp 0) x‖ = 1 := by
    rw [gauss,Complex.norm_exp,←Complex.ofReal_pow,Complex.mul_re,Complex.neg_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,damp_re,neg_zero,zero_mul,Real.exp_zero]
  rw [he]
  have hf : gauss (damp 0) x - gauss (damp 0) x * Complex.exp ((-a*x^2:ℝ):ℂ) =
      gauss (damp 0) x * (1-Complex.exp ((-a*x^2:ℝ):ℂ)) := by ring
  rw [hf,norm_mul,h1,one_mul,←Complex.ofReal_exp,
    ←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have h2 : 0 ≤ 1 - Real.exp (-a*x^2) := by
    have hh := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (sq_nonneg x))
    linarith
  rw [abs_of_nonneg h2]
  linarith only [Real.add_one_le_exp (-a*x^2)]

theorem damp_diff_int {a R : ℝ} (ha : 0 ≤ a) (hR : 0 ≤ R) :
    ‖(∫ x in (0:ℝ)..R, gauss (damp 0) x) -
       (∫ x in (0:ℝ)..R, gauss (damp a) x)‖ ≤ a*R^3 := by
  rw [←intervalIntegral.integral_sub ((gauss_cont _).intervalIntegrable _ _) ((gauss_cont _).intervalIntegrable _ _)]
  have he : ‖∫ x in (0:ℝ)..R, gauss (damp 0) x - gauss (damp a) x‖ ≤
      ∫ x in (0:ℝ)..R, a*R^2 := by
    apply intervalIntegral.norm_integral_le_of_norm_le hR ?_ intervalIntegrable_const
    filter_upwards [] with x hx
    exact (damp_diff ha).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hx.2 _) ha)
  rw [intervalIntegral.integral_const] at he
  convert he using 1
  simp
  ring

theorem tail_to_infty {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ‖∫ x in Ioi R, gauss (damp a) x‖ ≤ 6/R := by
  have hi : Integrable (gauss (damp a)) := integrable_cexp_neg_mul_sq (by rwa [damp_re])
  have ht := (intervalIntegral_tendsto_integral_Ioi R hi.integrableOn tendsto_id).norm
  apply le_of_tendsto ht
  exact eventually_atTop.mpr ⟨R,fun c hc => tail_integral (damp_norm _) (by rw [damp_re]; exact ha.le) hR hc⟩

theorem gaussianValue_close {a R : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ‖(∫ x in (0:ℝ)..R, gauss (damp a) x) - gaussianValue a‖ ≤ 6/R := by
  have hd : 0 < (damp a).re := by rwa [damp_re]
  have hi : Integrable (gauss (damp a)) := integrable_cexp_neg_mul_sq hd
  have he : (∫ x in Ioi (0:ℝ), gauss (damp a) x) =
      (∫ x in (0:ℝ)..R, gauss (damp a) x) + ∫ x in Ioi R, gauss (damp a) x := by
    rw [intervalIntegral.integral_of_le hR.le,←Set.Ioc_union_Ioi_eq_Ioi hR.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hi.integrableOn hi.integrableOn]
  have hf : (∫ x in Ioi (0:ℝ), gauss (damp a) x) = gaussianValue a :=
    integral_gaussian_complex_Ioi hd
  rw [←hf,he]
  rw [sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg]
  exact tail_to_infty ha hR

theorem right_gaussianValue : ContinuousAt gaussianValue 0 := by
  have hc : Continuous (fun a : ℝ => damp a) := by unfold damp; fun_prop
  have hn : damp 0 ≠ 0 := by
    intro hz
    have hi := damp_im 0
    rw [hz,Complex.zero_im] at hi
    norm_num at hi
  have hquot : ContinuousAt (fun a : ℝ => (Real.pi:ℂ)/damp a) 0 :=
    continuousAt_const.div hc.continuousAt hn
  have he : (Real.pi:ℂ)/damp 0 = ((4*Real.pi:ℝ):ℂ)*Complex.I := by
    unfold damp
    push_cast
    field_simp
    simp
  have hs : (Real.pi:ℂ)/damp 0 ∈ Complex.slitPlane := by
    rw [he,Complex.mem_slitPlane_iff]
    simp
  have hcip : ContinuousAt (fun z : ℂ => z ^ (1/2:ℂ)) ((Real.pi:ℂ)/damp 0) :=
    continuousAt_cpow_const hs
  have hc2 : ContinuousAt ((fun z : ℂ => z^(1/2:ℂ)) ∘
      (fun a : ℝ => (Real.pi:ℂ)/damp a)) 0 := ContinuousAt.comp hcip hquot
  change ContinuousAt (fun a : ℝ => ((Real.pi:ℂ)/damp a)^(1/2:ℂ)) 0 at hc2
  exact hc2.div_const 2

theorem gaussianValue_zero : gaussianValue 0 = fresnelValue := by
  have he : (Real.pi:ℂ)/damp 0 = ((4*Real.pi:ℝ):ℂ)*Complex.I := by
    unfold damp
    push_cast
    field_simp
    simp
  have h0 : 0 < 4*Real.pi := by positivity
  have hN : (((4*Real.pi:ℝ):ℂ)*Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr h0.ne') Complex.I_ne_zero
  rw [gaussianValue,fresnelValue,he,Complex.cpow_def_of_ne_zero hN,
    mul_comm (((4*Real.pi:ℝ):ℂ)) Complex.I,Complex.log_mul_ofReal _ h0 Complex.I Complex.I_ne_zero,
    Complex.log_I]
  have hmul : ((Real.log (4*Real.pi):ℝ):ℂ) / 2 = (Real.log (Real.sqrt (4*Real.pi)):ℝ) := by
    rw [Real.log_sqrt h0.le]
    push_cast
    ring
  have hh : (((Real.log (4*Real.pi):ℝ):ℂ) + (Real.pi:ℂ)/2*Complex.I)*(1/2:ℂ) =
      ((Real.log (Real.sqrt (4*Real.pi)):ℝ):ℂ) + Complex.I*(Real.pi/4:ℝ) := by
    rw [←hmul]
    push_cast
    ring
  rw [hh,Complex.exp_add,←Complex.ofReal_exp,Real.exp_log (Real.sqrt_pos.mpr h0)]
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4=2 by norm_num]
  push_cast
  ring

theorem fresnel_half :
    Tendsto (fun R : ℝ => ∫ x in (0:ℝ)..R, gauss (damp 0) x) atTop (𝓝 fresnelValue) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let R : ℝ := max 1 (48/ε)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have htail : 6/R ≤ ε/8 := by
    apply (div_le_iff₀ hR).mpr
    have hq := (div_le_iff₀ hε).mp (le_max_right (1:ℝ) (48/ε))
    change 48 ≤ R*ε at hq
    nlinarith only [hq]
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧
      ‖gaussianValue a-fresnelValue‖ < ε/4 ∧ a*R^3 < ε/4 := by
    have ht : Tendsto gaussianValue (𝓝[>] (0:ℝ)) (𝓝 (gaussianValue 0)) :=
      right_gaussianValue.mono_left nhdsWithin_le_nhds
    rw [gaussianValue_zero] at ht
    have h1 := (Metric.tendsto_nhds.mp ht) (ε/4) (by positivity)
    have hc0 : ContinuousAt (fun a : ℝ => a*R^3) 0 := continuousAt_id.mul_const _
    have hc : Tendsto (fun a : ℝ => a*R^3) (𝓝[>] 0) (𝓝 (0:ℝ)) := by
      simpa using hc0.mono_left nhdsWithin_le_nhds
    have h2 := hc.eventually (Iio_mem_nhds (show 0 < ε/4 by positivity))
    filter_upwards [self_mem_nhdsWithin,h1,h2] with a ha h1a h2a
    exact ⟨ha,by simpa only [dist_eq_norm] using h1a,h2a⟩
  obtain ⟨a,ha,h1,h2⟩ := hsmall.exists
  apply eventually_atTop.mpr
  refine ⟨R,fun S hS => ?_⟩
  have hAdd := (intervalIntegral.integral_add_adjacent_intervals
    ((gauss_cont (damp 0)).intervalIntegrable 0 R) ((gauss_cont (damp 0)).intervalIntegrable R S) :
    (∫ t in (0:ℝ)..R, gauss (damp 0) t) + (∫ t in R..S, gauss (damp 0) t) =
      ∫ t in (0:ℝ)..S, gauss (damp 0) t)
  let a₀ := ∫ t in (0:ℝ)..R, gauss (damp 0) t
  let a₁ := ∫ t in (0:ℝ)..R, gauss (damp a) t
  let b := ∫ t in R..S, gauss (damp 0) t
  have ht1 : ‖b‖ ≤ 6/R := tail_integral (damp_norm _) (by norm_num [damp_re]) hR hS
  have ht2 : ‖a₀-a₁‖ ≤ a*R^3 := damp_diff_int ha.le hR.le
  have ht3 : ‖a₁-gaussianValue a‖ ≤ 6/R := gaussianValue_close ha hR
  rw [dist_eq_norm,←hAdd]
  change ‖a₀+b-fresnelValue‖ < ε
  rw [show a₀+b-fresnelValue = b+(a₀-a₁)+(a₁-gaussianValue a)+(gaussianValue a-fresnelValue) by ring]
  have h4 := (norm_add_le (b+(a₀-a₁)+(a₁-gaussianValue a)) (gaussianValue a-fresnelValue)).trans
    (add_le_add (norm_add_le _ _) (le_refl _))
  have h3 := add_le_add (norm_add_le b (a₀-a₁)) (le_refl ‖a₁-gaussianValue a‖)
  refine lt_of_le_of_lt (h4.trans (add_le_add h3 (le_refl _))) ?_
  calc
    _ ≤ ε/8 + ε/4 + ε/8 + ε/4 :=
      by exact add_le_add (add_le_add (add_le_add (ht1.trans htail) (ht2.trans h2.le)) (ht3.trans htail)) h1.le
    _ < ε := by linarith

end
end SignedSaddle

namespace SignedSaddle
open Filter MeasureTheory Set
open scoped Interval Topology
noncomputable section

def finalTerm : ℂ := -Complex.I*Real.pi*Real.log 2

def oscScale : ℂ := (centerAmp:ℂ)*Complex.exp (Complex.I*((-3*Real.pi/4:ℝ):ℂ))

theorem osc_eq (u : ℝ) : osc u = oscScale*gauss (damp 0) u := by
  unfold osc oscScale gauss damp
  rw [mul_assoc,←Complex.exp_add]
  congr 2
  push_cast
  ring

theorem rowOsc_eq (R : ℝ) :
    rowOsc R = (2*oscScale)*(∫ u in (0:ℝ)..R, gauss (damp 0) u) := by
  have hC : Continuous (gauss (damp 0)) := by unfold gauss; fun_prop
  have hF := intervalIntegral.integral_comp_neg (f := gauss (damp 0)) (a := (0:ℝ)) (b := R)
  have hE : (fun u : ℝ => gauss (damp 0) (-u)) = gauss (damp 0) := by
    funext u
    unfold gauss
    rw [Complex.ofReal_neg,neg_sq]
  rw [hE,neg_zero] at hF
  unfold rowOsc
  simp_rw [osc_eq]
  rw [intervalIntegral.integral_const_mul,←intervalIntegral.integral_add_adjacent_intervals
      (hC.intervalIntegrable (-R) 0) (hC.intervalIntegrable 0 R),←hF]
  ring

theorem fresnel_eval : (Real.log 2:ℂ)*((2*oscScale)*fresnelValue) = finalTerm := by
  unfold oscScale fresnelValue finalTerm centerAmp
  push_cast
  have he : Complex.exp (Complex.I*(-3*(Real.pi:ℂ)/4)) *
      Complex.exp (Complex.I*((Real.pi:ℂ)/4)) = -Complex.I := by
    rw [←Complex.exp_add]
    rw [show Complex.I*(-3*(Real.pi:ℂ)/4) + Complex.I*((Real.pi:ℂ)/4) =
        -(Real.pi:ℂ)/2*Complex.I by ring,Complex.exp_neg_pi_div_two_mul_I]
  have hs : (Real.sqrt Real.pi:ℂ)*(Real.sqrt Real.pi:ℂ) = (Real.pi:ℂ) := by
    exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  calc
    _ = (Real.log 2:ℂ)*
      ((Real.sqrt Real.pi:ℂ)*(Real.sqrt Real.pi:ℂ)*
       (Complex.exp (Complex.I*(-3*(Real.pi:ℂ)/4))*
        Complex.exp (Complex.I*((Real.pi:ℂ)/4)))) := by ring
    _ = _ := by rw [hs,he]; ring

theorem rowOsc_limit :
    Tendsto (fun R => (Real.log 2:ℂ)*rowOsc R) atTop (𝓝 finalTerm) := by
  rw [←fresnel_eval]
  exact (fresnel_half.const_mul (2*oscScale) |>.const_mul (Real.log 2:ℂ)).congr
    (fun R => by rw [rowOsc_eq])

theorem sqrtInv_limit : Tendsto (fun T : ℝ => 1/Real.sqrt T) atTop (𝓝 0) := by
  apply (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  simp only [Real.sqrt_eq_rpow,Real.rpow_neg hT.le,one_div]

theorem powerInv_limit {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun T : ℝ => T^((1/2:ℝ)-δ)/Real.sqrt T) atTop (𝓝 0) := by
  apply (tendsto_rpow_neg_atTop hδ).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [Real.sqrt_eq_rpow,←Real.rpow_sub hT]
  ring_nf

theorem logPowerInv_limit {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun T : ℝ => T^((1/2:ℝ)-δ)*Real.log T/Real.sqrt T) atTop (𝓝 0) := by
  apply (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  change Real.log T/(T^δ) = T^((1/2:ℝ)-δ)*Real.log T/Real.sqrt T
  have he : T^((1/2:ℝ)-δ) * T^(-(1/2:ℝ)) = T^(-δ) := by
    rw [←Real.rpow_add hT]
    ring_nf
  calc
    _ = Real.log T*T^(-δ) := by rw [div_eq_mul_inv,Real.rpow_neg hT.le]
    _ = Real.log T*(T^((1/2:ℝ)-δ)*T^(-(1/2:ℝ))) := by rw [he]
    _ = _ := by rw [Real.rpow_neg hT.le,Real.sqrt_eq_rpow,div_eq_mul_inv]; ring

end
end SignedSaddle

namespace SignedSaddle
open Filter MeasureTheory Set
open scoped Interval Topology
noncomputable section

def decay (δ R T : ℝ) : ℝ := (132*Real.sqrt (2*Real.pi)+48*R^2)*(1/Real.sqrt T) +
  (48*R^2)*(T^((1/2:ℝ)-δ)/Real.sqrt T) +
  96*(T^((1/2:ℝ)-δ)*Real.log T/Real.sqrt T)

theorem decay_limit {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    Tendsto (decay δ R) atTop (𝓝 0) := by
  unfold decay
  simpa only [decay,mul_zero,add_zero] using
    ((sqrtInv_limit.const_mul (132*Real.sqrt (2*Real.pi)+48*R^2)).add
      ((powerInv_limit hδ).const_mul (48*R^2))).add ((logPowerInv_limit hδ).const_mul 96)

theorem total_bound {δ R T : ℝ} (hR : 0 < R) (hT : 100 ≤ T)
    (hr : 1 ≤ R*Real.sqrt T) (hr' : R*Real.sqrt (2*T) ≤ T)
    (B : Finset ℝ) (hB : (B.card:ℝ) ≤ T^((1/2:ℝ)-δ)) :
    ‖(∫ p in box T, signedG B p)-allNear R T‖ ≤ 180/R+decay δ R T := by
  have hT0 : 0 < T := by linarith
  have hR0 : 0 ≤ R := hR.le
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hRT : R*Real.sqrt T ≤ T := (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by linarith : T ≤ 2*T)) hR0).trans hr'
  let G := ∫ p in box T, signedG B p
  let M := ∫ p in box T, signedM B p
  let N := ∫ p in nearSet T R, signedM B p
  let A := ∫ p in nearSet T R, model p.1 p.2
  let H := allNear R T
  let F := ∫ p in farSet T R, signedM B p
  have hm : M = N+F := by
    have h := setIntegral_sdiff (nearSet_measurable T R) (model_integrable T hT0 B)
      (inter_subset_left : nearSet T R ⊆ box T)
    unfold M N F farSet
    linear_combination -h
  have hG : ‖G-M‖ ≤ 132*Real.sqrt (2*Real.pi)/Real.sqrt T := gamma_model_integral hT B
  have hA : ‖N-A‖ ≤ 48*R^2*(B.card:ℝ)/Real.sqrt T := signNear_bound hT0 hR0 B
  have hN : ‖A-H‖ ≤ 48*R^2/Real.sqrt T := by
    rw [norm_sub_rev]
    exact nearClip_bound hT0 hR0 hr'
  have hF : ‖F‖ ≤ 180/R+96*(B.card:ℝ)*Real.log T/Real.sqrt T :=
    farBox_bound hT0 hR hr hRT B
  change ‖G-H‖ ≤ _
  rw [show G-H = (G-M)+(N-A)+(A-H)+F by rw [hm]; ring]
  calc
    _ ≤ ‖G-M‖+‖N-A‖+‖A-H‖+‖F‖ :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _)) (le_refl _))) (le_refl _))
    _ ≤ 132*Real.sqrt (2*Real.pi)/Real.sqrt T +
      48*R^2*(B.card:ℝ)/Real.sqrt T + 48*R^2/Real.sqrt T +
      (180/R+96*(B.card:ℝ)*Real.log T/Real.sqrt T) :=
      by exact add_le_add (add_le_add (add_le_add hG hA) hN) hF
    _ ≤ 132*Real.sqrt (2*Real.pi)/Real.sqrt T +
      48*R^2*T^((1/2:ℝ)-δ)/Real.sqrt T + 48*R^2/Real.sqrt T +
      (180/R+96*T^((1/2:ℝ)-δ)*Real.log T/Real.sqrt T) := by
      gcongr
    _ = _ := by unfold decay; ring

theorem whole {δ ε : ℝ} (hδ : 0 < δ) (_hδ2 : δ < 1/2) (hε : 0 < ε) :
    ∃ U : ℝ, 2 ≤ U ∧ ∀ T : ℝ, U ≤ T → ∀ B : Finset ℝ,
      (B.card:ℝ) ≤ T^((1/2:ℝ)-δ) →
      IntegrableOn (signedG B) (box T) ∧
        ‖(∫ p in box T, signedG B p)-finalTerm‖ ≤ ε := by
  have hd : 0 < ε/4 := by linarith
  obtain ⟨R0,hR0⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp rowOsc_limit (ε/4) hd)
  let R := max R0 (max 1 (720/ε))
  have hRl : 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR : 0 < R := by linarith
  have hconst : ‖(Real.log 2:ℂ)*rowOsc R-finalTerm‖ < ε/4 := by
    simpa only [dist_eq_norm] using hR0 R (le_max_left _ _)
  have hFar : 180/R ≤ ε/4 := by
    have h := (div_le_iff₀ hε).mp ((le_max_right (1:ℝ) (720/ε)).trans (le_max_right R0 _))
    apply (div_le_iff₀ hR).mpr
    nlinarith
  obtain ⟨U1,hU1⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp
    (rowNear_limit hR) (ε/4) hd)
  obtain ⟨U2,hU2⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp
    (decay_limit hδ R) (ε/4) hd)
  let U := max 100 (max (2*R^2) (max U1 U2))
  refine ⟨U,(by unfold U; linarith [le_max_left (100:ℝ) (max (2*R^2) (max U1 U2))]),
    fun T hT B hB => ?_⟩
  have hT100 : 100 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hT2 : 2*R^2 ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hT3 : U1 ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hT))
  have hT4 : U2 ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hT))
  have hr : 1 ≤ R*Real.sqrt T := by
    have hh := Real.sqrt_le_sqrt hT1
    rw [Real.sqrt_one] at hh
    nlinarith [mul_nonneg (show 0 ≤ R-1 by linarith) (show 0 ≤ Real.sqrt T-1 by linarith)]
  have hr' : R*Real.sqrt (2*T) ≤ T := by
    apply (sq_le_sq₀ (by positivity) hT0.le).mp
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*T)]
    nlinarith [mul_nonneg hT0.le (show 0 ≤ T-2*R^2 by linarith)]
  refine ⟨gamma_integrable T hT0 B,?_⟩
  let g := ∫ p in box T, signedG B p
  let a := allNear R T
  let l := (Real.log 2:ℂ)*rowOsc R
  have hNear : ‖a-l‖ < ε/4 := by simpa only [a,l,dist_eq_norm] using hU1 T hT3
  have hDecay : decay δ R T ≤ ε/4 := by
    have hh := hU2 T hT4
    rw [Real.dist_eq,sub_zero] at hh
    exact (le_abs_self _).trans hh.le
  change ‖g-finalTerm‖ ≤ ε
  rw [show g-finalTerm=(g-a)+(a-l)+(l-finalTerm) by ring]
  have hTotal := total_bound (δ:=δ) hR hT100 hr hr' B hB
  change ‖g-a‖ ≤ _ at hTotal
  calc
    _ ≤ ‖g-a‖+‖a-l‖+‖l-finalTerm‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
    _ ≤ ε := by linarith only [hTotal,hFar,hNear,hconst,hDecay]

end
end SignedSaddle
/-!
  AM127. Entropy phase and the uniform signed stationary term.
  Source: ShueiTsuki, centered.triangle.log.saving, release v1, AM127.
  https://github.com/ShueiTsuki/centered.triangle.log.saving/releases/tag/v1
  The vertical-strip complex Stirling estimates are imported from the verified
  AnalyticToolsGammaStirling development. The argument includes the AM103
  entropy and Stirling helper calculations, an elementary finite-breakpoint
  partition estimate, and an independent evaluation of the undamped Fresnel limit.
-/
theorem Conjectures.TriangleLogSaving.Am127 : (
open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

let ρ := fun t : ℝ => (1/2:ℂ)+Complex.I*t
let G := fun x y : ℝ =>
 Complex.Gamma (ρ x)*Complex.Gamma (ρ y)*e ((x+y)*Real.log 2) /
 Complex.Gamma (1+ρ x+ρ y)
∀ δ ε : ℝ, 0 < δ → δ < 1/2 → 0 < ε →
 ∃ U : ℝ, 2 ≤ U ∧ ∀ T : ℝ, U ≤ T → ∀ B : Finset ℝ,
 (B.card:ℝ) ≤ T^(1/2-δ) →
 let σ := fun x : ℝ => (-1:ℂ)^(B.filter (fun b => b ≤ x)).card
 let I := Set.Icc T (2*T)
 let f := fun p : ℝ × ℝ => σ p.1*σ p.2*G p.1 p.2
 IntegrableOn f (I ×ˢ I) ∧
 ‖(∫ p in I ×ˢ I, f p)+Complex.I*Real.pi*Real.log 2‖ ≤ ε
) := by
  dsimp only
  intro δ ε hδ hδ2 hε
  obtain ⟨U,hU,h⟩ := SignedSaddle.whole hδ hδ2 hε
  refine ⟨U,hU,?_⟩
  intro T hT B hB
  have hargs (t : ℝ) : (1/2:ℂ)+Complex.I*(t:ℂ) = AM103.argZ (1/2) t := by
    unfold AM103.argZ
    push_cast
    ring
  have hsum (x y : ℝ) :
      1+((1/2:ℂ)+Complex.I*(x:ℂ))+((1/2:ℂ)+Complex.I*(y:ℂ)) =
        AM103.argZ 2 (x+y) := by
    unfold AM103.argZ
    push_cast
    ring
  have hF :
      (fun p : ℝ × ℝ =>
        (-1:ℂ)^(B.filter (fun b => b ≤ p.1)).card *
        (-1:ℂ)^(B.filter (fun b => b ≤ p.2)).card *
        (Complex.Gamma ((1/2:ℂ)+Complex.I*(p.1:ℂ)) *
         Complex.Gamma ((1/2:ℂ)+Complex.I*(p.2:ℂ)) *
         Complex.exp (Complex.I*(((p.1+p.2)*Real.log 2:ℝ):ℂ)) /
         Complex.Gamma (1+((1/2:ℂ)+Complex.I*(p.1:ℂ))+((1/2:ℂ)+Complex.I*(p.2:ℂ))))) =
        SignedSaddle.signedG B := by
    funext p
    rw [hsum,hargs,hargs]
    rfl
  simp only [hF]
  have ⟨hi,he⟩ := h T hT B hB
  refine ⟨hi,?_⟩
  rw [show SignedSaddle.finalTerm = -(Complex.I*(Real.pi:ℂ)*(Real.log 2:ℂ)) by
    unfold SignedSaddle.finalTerm; ring,sub_neg_eq_add] at he
  exact he
