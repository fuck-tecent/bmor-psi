import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart092

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: ExactSixthInner

namespace Wu2008DoubleSieve.Phase25

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence SharpMassBalance

open PositiveSixthFTC DynamicSixthEnvelope

open scoped Interval

noncomputable section

def S (c h : ℝ) : ℝ := (8/3)/c-4*h/c^2+2*h^2/c^3-(2/3)*h^3/c^4

def T2 (c h : ℝ) : ℝ := -4*h/c+2*h^2/c^2-(2/3)*h^3/c^3

def T3 (c h : ℝ) : ℝ := 2*h^2/c-(2/3)*h^3/c^2

def T4 (c h : ℝ) : ℝ := -(2/3)*h^3/c

def g (h z : ℝ) : ℝ := (8/3)/z-4*h/z^2+2*h^2/z^3-(2/3)*h^3/z^4

def P (c h z : ℝ) : ℝ := S c h*(log z-log (c-z))-
  T2 c h*z⁻¹-(T3 c h/2)*(z⁻¹)^2-(T4 c h/3)*(z⁻¹)^3

theorem S_factor {c h : ℝ} (hc : c ≠ 0) :
    S c h = (2/3)*(c-h)*((c-h)^2+3*c^2)/c^4 := by
  unfold S
  field_simp [hc]
  ring

theorem S_pos {c h : ℝ} (hc : 0 < c) (hh : h < c) : 0 < S c h := by
  rw [S_factor hc.ne']
  exact div_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hh))
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by norm_num) (sq_pos_of_pos hc))))
    (pow_pos hc 4)

theorem partial_fractions {c h z : ℝ} (hc : c ≠ 0) (hz : z ≠ 0)
    (hcz : c-z ≠ 0) :
    S c h*(1/z+1/(c-z))+T2 c h/z^2+T3 c h/z^3+T4 c h/z^4 =
      g h z/(c-z) := by
  unfold S T2 T3 T4 g
  field_simp [hc,hz,hcz]
  ring

theorem P_derivative {c h z : ℝ} (hc : c ≠ 0) (hz : z ≠ 0)
    (hcz : c-z ≠ 0) : HasDerivAt (P c h) (g h z/(c-z)) z := by
  rw [← partial_fractions hc hz hcz]
  have hi := hasDerivAt_id z
  have hd := (hasDerivAt_const z c).sub hi
  have hv := hi.inv hz
  have hh := (((((hasDerivAt_log hz).sub (hd.log hcz)).const_mul (S c h)).sub
    (hv.const_mul (T2 c h))).sub ((hv.pow 2).const_mul (T3 c h/2))).sub
    ((hv.pow 3).const_mul (T4 c h/3))
  convert hh using 1 <;> first | rfl | (dsimp; field_simp; ring)

def exactKernel (x y : ℝ) : ℝ :=
  (2*(lam-x-y)/(1/2-x-y)^2+(2/3)*(lam-x-y)^3/(1/2-x-y)^4)/(x*y)

def innerPrimitive (x y : ℝ) : ℝ := -P (1/2-x) (2*a) (1/2-x-y)/x

theorem kernel_identity {x y : ℝ} (hy : y ≠ 0) (_hz : 1/2-x-y ≠ 0) :
    exactKernel x y = g (2*a) (1/2-x-y)/((1/2-x-(1/2-x-y))*x) := by
  unfold exactKernel g lam
  field_simp [hy]
  ring

theorem inner_derivative {x y : ℝ} (hx : x ≠ 0) (hc : 1/2-x ≠ 0)
    (hy : y ≠ 0) (hz : 1/2-x-y ≠ 0) :
    HasDerivAt (innerPrimitive x) (exactKernel x y) y := by
  have hcy : 1/2-x-(1/2-x-y) ≠ 0 := by convert hy using 1; ring
  have hp := ((P_derivative (h := 2*a) hc hz hcy).comp y
    ((hasDerivAt_const y (1/2-x)).sub (hasDerivAt_id y))).neg.div_const x
  rw [kernel_identity hy hz]
  convert hp using 1 <;> first | rfl | (field_simp; ring)

theorem mask_geometry {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc b (lam-x)) :
    0 < x ∧ 0 < y ∧ 0 < 1/2-x ∧ 0 < 1/2-x-y ∧ 2*a ≤ 1/2-x-y := by
  have ha := geometry.1
  have hb := geometry.2.2.1
  have hyp := hb.trans_le hy.1
  have hu : y ≤ 1/2-2*a-x := hy.2
  exact ⟨ha.trans_le hx.1,hb.trans_le hy.1,by linarith,by linarith,by linarith⟩

theorem retained_exact_lower {x y : ℝ} (hx : x ∈ Icc a b)
    (hy : y ∈ Icc b (lam-x)) :
    exactKernel x y ≤ truncatedSixthZeroDeltaRegular 0 (x,y) := by
  have hp := truncatedSixthLower_parameters
  have hys := hy.2.trans (moving_geometry hx).2
  have hr : truncatedSixthLowerRegion 0 x y := by
    refine ⟨hx.1,hx.2,hy.1,hys,?_⟩
    dsimp [truncatedSixthLowerC]
    have hd : y ≤ 1/2-2*a-x := hy.2
    linarith
  have hb := truncatedSixthLower_region_bounds (by norm_num : (0 : ℝ) ≤ 0) hr
  have hz := (mask_geometry hx hy).2.2.2.1
  have hu : 2 ≤ truncatedSixthLowerS 0 x y := hb.2.2.2.1
  have hl := (log_lower (t := truncatedSixthLowerS 0 x y-1) (by linarith)).trans (lower_ge_log hu)
  have hdiv := div_le_div_of_nonneg_right hl (mul_pos (mul_pos hb.1 hb.2.1) hz).le
  rw [truncatedSixthZeroDelta_regular_eq (by norm_num) hx ⟨hy.1,hys⟩,ite_eq_left hr]
  simp only [truncatedSixthLowerC,sub_zero]
  change _ ≤ wuLowerCoefficient (truncatedSixthLowerS 0 x y)/(x*y*(1/2-x-y))
  calc
    _ = lowerLog (truncatedSixthLowerS 0 x y-1)/(x*y*(1/2-x-y)) := by
      have hz' : 1-x*2-y*2 ≠ 0 := by linarith
      simp only [exactKernel,lowerLog,truncatedSixthLowerS,truncatedSixthLowerC,lam,sub_zero]
      field_simp [hp.1.ne',hb.1.ne',hb.2.1.ne',hz.ne',hz']
      ring
    _ ≤ _ := hdiv

theorem inner_integrable {x : ℝ} (hx : x ∈ Icc a b) :
    IntervalIntegrable (exactKernel x) volume b (lam-x) := by
  apply ContinuousOn.intervalIntegrable
  have hn (y : ℝ) (hy : y ∈ uIcc b (lam-x)) :=
    mask_geometry hx (uIcc_of_le (moving_geometry hx).1 ▸ hy)
  have h₁ : Continuous (fun y : ℝ => lam - x - y) :=
    continuous_const.sub continuous_id
  have h₂ : Continuous (fun y : ℝ => 1 / 2 - x - y) :=
    continuous_const.sub continuous_id
  have hz (y : ℝ) (hy : y ∈ uIcc b (lam - x)) : 1 / 2 - x - y ≠ 0 :=
    (hn y hy).2.2.2.1.ne'
  have hfirst : ContinuousOn (fun y : ℝ => 2 * (lam - x - y) / (1 / 2 - x - y) ^ 2)
      (uIcc b (lam - x)) :=
    (continuous_const.mul h₁).continuousOn.div (h₂.pow 2).continuousOn
      (fun y hy => pow_ne_zero 2 (hz y hy))
  have hsecond : ContinuousOn (fun y : ℝ => (2 / 3) * (lam - x - y) ^ 3 / (1 / 2 - x - y) ^ 4)
      (uIcc b (lam - x)) :=
    (continuous_const.mul (h₁.pow 3)).continuousOn.div (h₂.pow 4).continuousOn
      (fun y hy => pow_ne_zero 4 (hz y hy))
  exact (hfirst.add hsecond).div (continuous_const.mul continuous_id).continuousOn
    (fun y hy => mul_ne_zero (hn y hy).1.ne' (hn y hy).2.1.ne')

def movingExact (x : ℝ) : ℝ := innerPrimitive x (lam-x)-innerPrimitive x b

theorem inner_ftc {x : ℝ} (hx : x ∈ Icc a b) :
    (∫ y in b..lam-x, exactKernel x y) = movingExact x := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (inner_integrable hx)
  intro y hy
  have hg := mask_geometry hx (uIcc_of_le (moving_geometry hx).1 ▸ hy)
  exact inner_derivative hg.1.ne' hg.2.2.1.ne' hg.2.1.ne' hg.2.2.2.1.ne'

end

end Wu2008DoubleSieve.Phase25

end

section

-- Source: ExactSixthOuter

namespace Wu2008DoubleSieve.Phase25

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence SharpMassBalance

open PositiveSixthFTC DynamicSixthEnvelope

open scoped Interval

noncomputable section

def reciprocalPart (c : ℝ) : ℝ :=
  -T2 c (2*a)*(1/(c-b)-1/(2*a))-
  (T3 c (2*a)/2)*(1/(c-b)^2-1/(2*a)^2)-
  (T4 c (2*a)/3)*(1/(c-b)^3-1/(2*a)^3)

def rationalInner (c : ℝ) : ℝ :=
  (S c (2*a)*(lowerLog ((c-b)/(2*a))+lowerLog ((c-2*a)/b))+reciprocalPart c)/(1/2-c)

theorem endpoint_difference {c : ℝ} (hcb : 0 < c-b) (hca : 0 < c-2*a) :
    P c (2*a) (c-b)-P c (2*a) (2*a) =
      S c (2*a)*(log ((c-b)/(2*a))+log ((c-2*a)/b))+reciprocalPart c := by
  have ha : 2*a ≠ 0 := mul_ne_zero (by norm_num) geometry.1.ne'
  rw [log_div hcb.ne' ha,log_div hca.ne' geometry.2.2.1.ne']
  have he : c-(c-b) = b := by ring
  unfold P reciprocalPart
  rw [he]
  simp only [div_eq_mul_inv,← inv_pow]
  ring

theorem movingExact_endpoint (x : ℝ) :
    movingExact x = (P (1/2-x) (2*a) (1/2-x-b)-P (1/2-x) (2*a) (2*a))/x := by
  have he : 1/2-x-(lam-x) = 2*a := by unfold lam; ring
  unfold movingExact innerPrimitive
  rw [he]
  ring

theorem outer_geometry {x : ℝ} (hx : x ∈ Icc a b) :
    0 < x ∧ 0 < 1/2-x ∧ 0 < 1/2-x-b ∧ 0 < 1/2-x-2*a ∧
      2*a+b ≤ 1/2-x := by
  have hg := mask_geometry hx (left_mem_Icc.mpr (moving_geometry hx).1)
  have hb := geometry.2.2.1
  have hu := (moving_geometry hx).1
  dsimp [lam] at hu
  exact ⟨hg.1,hg.2.2.1,hg.2.2.2.1,by linarith,by linarith⟩

theorem rationalInner_lower {x : ℝ} (hx : x ∈ Icc a b) :
    rationalInner (1/2-x) ≤ movingExact x := by
  have hg := outer_geometry hx
  have h1 : 1 ≤ (1/2-x-b)/(2*a) :=
    (le_div_iff₀ (mul_pos (by norm_num) geometry.1)).mpr (by linarith [hg.2.2.2.2])
  have h2 : 1 ≤ (1/2-x-2*a)/b :=
    (le_div_iff₀ geometry.2.2.1).mpr (by linarith [hg.2.2.2.2])
  have hs := S_pos (h := 2*a) hg.2.1 (by linarith [hg.2.2.2.1])
  have hl := mul_le_mul_of_nonneg_left (add_le_add (log_lower h1) (log_lower h2)) hs.le
  rw [movingExact_endpoint,endpoint_difference hg.2.2.1 hg.2.2.2.1]
  unfold rationalInner
  have he : (1/2 : ℝ)-(1/2-x) = x := by ring
  rw [he]
  exact div_le_div_of_nonneg_right (add_le_add hl (le_refl _)) hg.1.le

theorem rationalInner_form {c : ℝ} :
    rationalInner c = (S c (2*a)*
      (2*((c-b-2*a)/(c-b+2*a))+(2/3)*((c-b-2*a)/(c-b+2*a))^3+
        (2*((c-2*a-b)/(c-2*a+b))+(2/3)*((c-2*a-b)/(c-2*a+b))^3))+
      reciprocalPart c)/(1/2-c) := by
  unfold rationalInner lowerLog
  have ha : (2*a : ℝ) ≠ 0 := mul_ne_zero (by norm_num) geometry.1.ne'
  have hb := geometry.2.2.1.ne'
  have ratio (u v : ℝ) (hv : v ≠ 0) : (u/v-1)/(u/v+1) = (u-v)/(u+v) := by
    have hn : u/v-1 = (u-v)/v := by field_simp
    have hd : u/v+1 = (u+v)/v := by field_simp
    rw [hn,hd,div_div_div_cancel_right₀ hv]
  rw [ratio (c-b) (2*a) ha,ratio (c-2*a) b hb]
  ring

def polez : ℝ := (0/1 : ℝ)

def qz1 : ℝ := (-49567200438732775104505597343750/23008349855801338564177287 : ℝ)

def qz2 : ℝ := (1075528748514450781250000/74431051250800938669 : ℝ)

def qz3 : ℝ := (-37286775935937500000000/74431051250800938669 : ℝ)

def poleb : ℝ := (25/206 : ℝ)

def qb1 : ℝ := (11427930937637312/1247524545012993 : ℝ)

def qb2 : ℝ := (-12231922384000/31987808846487 : ℝ)

def qb3 : ℝ := (13579520000/820200226833 : ℝ)

def polem : ℝ := (-8025/273362 : ℝ)

def qm1 : ℝ := (5881521176595880647341526130945946624/3729428911866529810567814389353 : ℝ)

def qm2 : ℝ := (3363828436053428489284198400/160576045277259764403081 : ℝ)

def qm3 : ℝ := (1790845239135518720000/9174662665813102599 : ℝ)

def polep : ℝ := (8025/273362 : ℝ)

def qp1 : ℝ := (47281093382566382680686050047210345/81907349569106498625605362704 : ℝ)

def qp2 : ℝ := (-24028082877059327513590975/3966594372121038683058 : ℝ)

def qp3 : ℝ := (3023249857471697500/79142529336307767 : ℝ)

def kx : ℝ := (12963658609426086898463268417154149083835937/3930690938520897436844665512632963691908496 : ℝ)

theorem outer_partial_fractions {c : ℝ} (hc : c ≠ 0) (hb : c-b ≠ 0)
    (hm : c-b+2*a ≠ 0) (hp : c-2*a+b ≠ 0) (hx : 1/2-c ≠ 0) :
    rationalInner c = qz1/(c-polez)^1+qz2/(c-polez)^2+qz3/(c-polez)^3+qb1/(c-poleb)^1+qb2/(c-poleb)^2+qb3/(c-poleb)^3+qm1/(c-polem)^1+qm2/(c-polem)^2+qm3/(c-polem)^3+qp1/(c-polep)^1+qp2/(c-polep)^2+qp3/(c-polep)^3+kx/(1/2-c) := by
  rw [rationalInner_form]
  have em : c-b+2*a = c-polem := by
    norm_num [polem,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta]
    ring
  have ep : c-2*a+b = c-polep := by
    norm_num [polep,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta]
    ring
  rw [em] at hm
  rw [ep] at hp
  unfold S reciprocalPart T2 T3 T4
  rw [em,ep]
  change c-b ≠ 0 at hb
  have hz : c-polez ≠ 0 := by simpa only [polez,zero_div,sub_zero] using hc
  have hb' : c-poleb ≠ 0 := hb
  have hx' : 1-2*c ≠ 0 := by intro h; apply hx; linarith
  field_simp [hc,hb,hm,hp,hx,hx',hz,hb',geometry.1.ne']
  norm_num [qz1,qz2,qz3,qb1,qb2,qb3,qm1,qm2,qm3,qp1,qp2,qp3,kx,polez,poleb,polem,polep,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta]
  field_simp [hx']
  ring

theorem denom_z {x : ℝ} (hx : x ∈ Icc a b) : (1/2-x-polez) ≠ 0 := by
  have hl := hx.1
  have hu := hx.2
  norm_num [polez,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta] at hl hu ⊢
  linarith

theorem denom_b {x : ℝ} (hx : x ∈ Icc a b) : (1/2-x-poleb) ≠ 0 := by
  have hl := hx.1
  have hu := hx.2
  norm_num [poleb,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta] at hl hu ⊢
  linarith

theorem denom_m {x : ℝ} (hx : x ∈ Icc a b) : (1/2-x-polem) ≠ 0 := by
  have hl := hx.1
  have hu := hx.2
  norm_num [polem,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta] at hl hu ⊢
  linarith

theorem denom_p {x : ℝ} (hx : x ∈ Icc a b) : (1/2-x-polep) ≠ 0 := by
  have hl := hx.1
  have hu := hx.2
  norm_num [polep,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta] at hl hu ⊢
  linarith

private theorem wu1278_continuousOn_pole_terms {I : Set ℝ} (v q₁ q₂ q₃ : ℝ)
    (hv : ∀ x ∈ I, 1 / 2 - x - v ≠ 0) :
    ContinuousOn (fun x : ℝ => q₁/(1/2-x-v)^1 + q₂/(1/2-x-v)^2 + q₃/(1/2-x-v)^3) I := by
  have hden : Continuous (fun x : ℝ => 1/2-x-v) :=
    (continuous_const.sub continuous_id).sub continuous_const
  have hterm (q : ℝ) (n : ℕ) : ContinuousOn (fun x : ℝ => q / (1/2-x-v)^n) I :=
    continuousOn_const.div (hden.pow n).continuousOn
      (fun x hx => pow_ne_zero n (hv x hx))
  exact ((hterm q₁ 1).add (hterm q₂ 2)).add (hterm q₃ 3)

theorem rationalInner_integrable :
    IntervalIntegrable (fun x => rationalInner (1/2-x)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  have hmem (x : ℝ) (hx : x ∈ uIcc a b) : x ∈ Icc a b := uIcc_of_le geometry.2.1 ▸ hx
  have hz := wu1278_continuousOn_pole_terms polez qz1 qz2 qz3 (fun x hx => denom_z (hmem x hx))
  have hb := wu1278_continuousOn_pole_terms poleb qb1 qb2 qb3 (fun x hx => denom_b (hmem x hx))
  have hm := wu1278_continuousOn_pole_terms polem qm1 qm2 qm3 (fun x hx => denom_m (hmem x hx))
  have hp := wu1278_continuousOn_pole_terms polep qp1 qp2 qp3 (fun x hx => denom_p (hmem x hx))
  have hx₀ : ContinuousOn (fun x : ℝ => kx / x) (uIcc a b) :=
    continuousOn_const.div continuousOn_id (fun x hx => (outer_geometry (hmem x hx)).1.ne')
  apply ((((hz.add hb).add hm).add hp).add hx₀).congr
  intro x hx
  have hg := outer_geometry (hmem x hx)
  have hplus : 1/2-x-b+2*a ≠ 0 := (add_pos hg.2.2.1 (mul_pos (by norm_num) geometry.1)).ne'
  have hminus : 1/2-x-2*a+b ≠ 0 := (add_pos hg.2.2.2.1 geometry.2.2.1).ne'
  have he : (1/2 : ℝ)-(1/2-x) = x := by ring
  change rationalInner (1/2-x) = _
  rw [outer_partial_fractions hg.2.1.ne' hg.2.2.1.ne' hplus hminus (by rw [he]; exact hg.1.ne'), he]
  simp only [Pi.add_apply]
  abel

theorem actual_sixth_ge_rationalInner :
    (4*∫ x in a..b, rationalInner (1/2-x)) ≤ truncatedSixthLowerF6lin := by
  have hc : Continuous (fun v : ℝ × ℝ => truncatedSixthZeroDeltaRegular 0 (v.1,v.2)) :=
    truncatedSixthZeroDelta_regular_continuous.comp (f := fun v : ℝ × ℝ => (0,v)) (by fun_prop)
  have hinner : Continuous (fun x : ℝ => ∫ y in b..s, truncatedSixthZeroDeltaRegular 0 (x,y)) := by
    apply gamma5Gain_moving_integral
      (f := fun x y : ℝ => truncatedSixthZeroDeltaRegular 0 (x,y)) hc <;> fun_prop
  have hpoint (x : ℝ) (hx : x ∈ Icc a b) : rationalInner (1/2-x) ≤
      ∫ y in b..s, truncatedSixthZeroDeltaRegular 0 (x,y) := by
    have hc1 := hc.comp (f := fun y : ℝ => (x,y)) (by fun_prop)
    have hi := intervalIntegral.integral_mono_on (μ := volume) (moving_geometry hx).1
      (inner_integrable hx) (hc1.intervalIntegrable b (lam-x))
      (fun y hy => retained_exact_lower hx hy)
    rw [inner_ftc hx] at hi
    have hn : 0 ≤ ∫ y in (lam-x)..s, truncatedSixthZeroDeltaRegular 0 (x,y) :=
      intervalIntegral.integral_nonneg (moving_geometry hx).2
        (fun y hy => ClassicalPositiveBounds.sixth_regular_nonneg hx
          ⟨(moving_geometry hx).1.trans hy.1,hy.2⟩)
    have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc1.intervalIntegrable b (lam-x)) (hc1.intervalIntegrable (lam-x) s)
    simp only [Function.comp_apply] at hi he
    linarith [rationalInner_lower hx]
  have hi := intervalIntegral.integral_mono_on (μ := volume) geometry.2.1
    rationalInner_integrable (hinner.intervalIntegrable a b) hpoint
  have he := truncatedSixthZeroDelta_extension_eq (by norm_num : (0 : ℝ) ≤ 0)
  change (4*∫ x in a..b, ∫ y in b..s, truncatedSixthZeroDeltaRegular 0 (x,y)) =
    truncatedSixthLowerF6lin at he
  linarith

def outerPrimitive (x : ℝ) : ℝ := -qz1*log (1/2-x-polez)+qz2/(1/2-x-polez)+(qz3/2)/(1/2-x-polez)^2+-qb1*log (1/2-x-poleb)+qb2/(1/2-x-poleb)+(qb3/2)/(1/2-x-poleb)^2+-qm1*log (1/2-x-polem)+qm2/(1/2-x-polem)+(qm3/2)/(1/2-x-polem)^2+-qp1*log (1/2-x-polep)+qp2/(1/2-x-polep)+(qp3/2)/(1/2-x-polep)^2+kx*log x

theorem outer_derivative {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivAt outerPrimitive (rationalInner (1/2-x)) x := by
  have hg := outer_geometry hx
  have hplus : 1/2-x-b+2*a ≠ 0 := ne_of_gt (by linarith [hg.2.2.1,geometry.1])
  have hminus : 1/2-x-2*a+b ≠ 0 := ne_of_gt (by linarith [hg.2.2.2.1,geometry.2.2.1])
  have he : (1/2 : ℝ)-(1/2-x) = x := by ring
  rw [outer_partial_fractions hg.2.1.ne' hg.2.2.1.ne' hplus hminus (by rw [he]; exact hg.1.ne')]
  have hi := hasDerivAt_id x
  have hz := ((hasDerivAt_const x (1/2)).sub hi).sub_const polez
  have nz := denom_z hx
  have hb := ((hasDerivAt_const x (1/2)).sub hi).sub_const poleb
  have nb := denom_b hx
  have hm := ((hasDerivAt_const x (1/2)).sub hi).sub_const polem
  have nm := denom_m hx
  have hp := ((hasDerivAt_const x (1/2)).sub hi).sub_const polep
  have np := denom_p hx
  have hh := ((((((((((((((hz.log nz).const_mul (-qz1)).add ((hasDerivAt_const x qz2).div hz nz)).add ((hasDerivAt_const x (qz3/2)).div (hz.pow 2) (pow_ne_zero 2 nz))).add ((hb.log nb).const_mul (-qb1))).add ((hasDerivAt_const x qb2).div hb nb)).add ((hasDerivAt_const x (qb3/2)).div (hb.pow 2) (pow_ne_zero 2 nb))).add ((hm.log nm).const_mul (-qm1))).add ((hasDerivAt_const x qm2).div hm nm)).add ((hasDerivAt_const x (qm3/2)).div (hm.pow 2) (pow_ne_zero 2 nm))).add ((hp.log np).const_mul (-qp1))).add ((hasDerivAt_const x qp2).div hp np)).add ((hasDerivAt_const x (qp3/2)).div (hp.pow 2) (pow_ne_zero 2 np))).add ((hasDerivAt_log hg.1.ne').const_mul kx))
  convert hh using 1 <;> first | rfl | (dsimp; rw [he]; field_simp; ring)

theorem outer_ftc : (∫ x in a..b, rationalInner (1/2-x)) = outerPrimitive b-outerPrimitive a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ rationalInner_integrable
  intro x hx
  exact outer_derivative (uIcc_of_le geometry.2.1 ▸ hx)

def endpointRational : ℝ := (33678387181268310556885537322035150708517049568461764641271526987249685214570003715110614375/4738584818907605306315465904230855025476857806725356199958508881763696755498190989580206 : ℝ)

theorem endpointRational_identity : endpointRational = qz2*(1/(1/2-b-polez)-1/(1/2-a-polez))+(qz3/2)*(1/(1/2-b-polez)^2-1/(1/2-a-polez)^2)+qb2*(1/(1/2-b-poleb)-1/(1/2-a-poleb))+(qb3/2)*(1/(1/2-b-poleb)^2-1/(1/2-a-poleb)^2)+qm2*(1/(1/2-b-polem)-1/(1/2-a-polem))+(qm3/2)*(1/(1/2-b-polem)^2-1/(1/2-a-polem)^2)+qp2*(1/(1/2-b-polep)-1/(1/2-a-polep))+(qp3/2)*(1/(1/2-b-polep)^2-1/(1/2-a-polep)^2) := by
  norm_num [endpointRational,qz1,qz2,qz3,qb1,qb2,qb3,qm1,qm2,qm3,qp1,qp2,qp3,kx,polez,poleb,polem,polep,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta]

def ratioz : ℝ := (1/2-a-polez)/(1/2-b-polez)

def ratiob : ℝ := (1/2-a-poleb)/(1/2-b-poleb)

def ratiom : ℝ := (1/2-a-polem)/(1/2-b-polem)

def ratiop : ℝ := (1/2-a-polep)/(1/2-b-polep)

theorem endpoint_exact : outerPrimitive b-outerPrimitive a = endpointRational+qz1*log ratioz+qb1*log ratiob+qm1*log ratiom+qp1*log ratiop+kx*log (b/a) := by
  rw [endpointRational_identity]
  have ha := left_mem_Icc.mpr geometry.2.1
  have hb := right_mem_Icc.mpr geometry.2.1
  simp only [ratioz,ratiob,ratiom,ratiop]
  rw [log_div (denom_z ha) (denom_z hb),log_div (denom_b ha) (denom_b hb),log_div (denom_m ha) (denom_m hb),log_div (denom_p ha) (denom_p hb),log_div geometry.2.2.1.ne' geometry.1.ne']
  unfold outerPrimitive
  ring

theorem residue_sum : qz1+qb1+qm1+qp1 = kx := by
  norm_num [qz1,qb1,qm1,qp1,kx]

def newSixth : ℝ := 4*(endpointRational+kx*lowerLog ratioz+
  qb1*lowerLog (ratiob/ratioz)-qm1*upperLog (ratioz/ratiom)+
  qp1*lowerLog (ratiop/ratioz)+kx*lowerLog (b/a))

theorem newSixth_lower : newSixth ≤ 4*(outerPrimitive b-outerPrimitive a) := by
  have h0 := log_lower (t := ratioz) (by norm_num [ratioz,ratiob,ratiom,ratiop,polez,poleb,polem,polep,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta])
  have h1 := log_lower (t := ratiob/ratioz) (by norm_num [ratioz,ratiob,ratiom,ratiop,polez,poleb,polem,polep,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta])
  have h2 := log_upper (t := ratioz/ratiom) (by norm_num [ratioz,ratiob,ratiom,ratiop,polez,poleb,polem,polep,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta])
  have h3 := log_lower (t := ratiop/ratioz) (by norm_num [ratioz,ratiob,ratiom,ratiop,polez,poleb,polem,polep,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta])
  have h4 := log_lower (t := b/a) (by norm_num [ratioz,ratiob,ratiom,ratiop,polez,poleb,polem,polep,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta])
  have nz : ratioz ≠ 0 := by norm_num [ratioz,ratiob,ratiom,ratiop,polez,poleb,polem,polep,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta]
  have nb : ratiob ≠ 0 := by norm_num [ratioz,ratiob,ratiom,ratiop,polez,poleb,polem,polep,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta]
  have nm : ratiom ≠ 0 := by norm_num [ratioz,ratiob,ratiom,ratiop,polez,poleb,polem,polep,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta]
  have np : ratiop ≠ 0 := by norm_num [ratioz,ratiob,ratiom,ratiop,polez,poleb,polem,polep,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta]
  rw [log_div nb nz] at h1
  rw [log_div nz nm] at h2
  rw [log_div np nz] at h3
  have p0 : 0 ≤ kx := by norm_num [kx]
  have p1 : 0 ≤ qb1 := by norm_num [qb1]
  have p2 : 0 ≤ qm1 := by norm_num [qm1]
  have p3 : 0 ≤ qp1 := by norm_num [qp1]
  have h0p := mul_le_mul_of_nonneg_left h0 p0
  have h1p := mul_le_mul_of_nonneg_left h1 p1
  have h2p := mul_le_mul_of_nonneg_left h2 p2
  have h3p := mul_le_mul_of_nonneg_left h3 p3
  have h4p := mul_le_mul_of_nonneg_left h4 p0
  rw [endpoint_exact]
  unfold newSixth
  have hs := residue_sum
  nlinarith only [h0p,h1p,h2p,h3p,h4p,congrArg (fun t => t*log ratioz) hs]

theorem actual_sixth_ge_new : newSixth ≤ truncatedSixthLowerF6lin := by
  have hh := actual_sixth_ge_rationalInner
  rw [outer_ftc] at hh
  exact newSixth_lower.trans hh

end

end Wu2008DoubleSieve.Phase25

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.RefinedRetainedFTC

namespace Wu2008DoubleSieve.RefinedRetainedFTC

open Real Set MeasureTheory

open FixedCoefficientUpperEnclosure RefinedRetainedDensity

open RetainedSixthDensity (lam)

open scoped Interval

noncomputable def c0 (x : ℝ) : ℝ :=
  (1614196250345012438624169600754474558258337/158978726599481145318558173880000000000 : ℝ)+(-51539957412544167136872285160049140927096097/241169184768630378213832181250000000000 : ℝ)*x^1+(113961681631740321600484911918174013230850321/58536209895298635488794218750000000000 : ℝ)*x^2+(-2113473195733679149047234424350736907/227325086972033535878812500000 : ℝ)*x^3+(661574615565323974763306196699173332879/28415635871504191984851562500000 : ℝ)*x^4+(-65408403260256179548677190977/2756095079464843750000 : ℝ)*x^5

noncomputable def c1 (x : ℝ) : ℝ :=
  (-9309025172913149890525326896245424982295552673/57788767118911396323295896205380000000000 : ℝ)+(276443640858403730093514574564462384166735154713/87664998663397142480727997884375000000000 : ℝ)*x^1+(-534843414911899547352858949632007553326911934009/21277912296941054000176698515625000000000 : ℝ)*x^2+(1016001014885693883552500485557990505231583/10329083639291773786493542968750000 : ℝ)*x^3+(-187569384944879243852594007362969349779459/1032908363929177378649354296875000 : ℝ)*x^4+(112428389292739626717320338822233/1001840561385470703125000 : ℝ)*x^5

noncomputable def c2 (x : ℝ) : ℝ :=
  (944723671616157977976913475384981552447347949/841583987168612567814988779690000000000 : ℝ)+(-24281925438897709589727501101692497569373047969/1276674737816463240010601910937500000000 : ℝ)*x^1+(39564457836948190209245611423969880153023747717/309872509178753213594806289062500000000 : ℝ)*x^2+(-1357041305979388949403810949766990163241527/3443027879763924595497847656250000 : ℝ)*x^3+(62854977869570685989642447032066/125230070173183837890625 : ℝ)*x^4+(-84000637798372909358686658415529/500920280692735351562500 : ℝ)*x^5

noncomputable def c3 (x : ℝ) : ℝ :=
  (-10643022111715883702635780165376084567/2644245411658694089342347000000 : ℝ)+(47553978316660001867599554468078824775637/826326691143341902919483437500000 : ℝ)*x^1+(-548225191533016390521143663799933556233079/1721513939881962297748923828125000 : ℝ)*x^2+(721831718445565547652510078958907/1001840561385470703125000 : ℝ)*x^3+(-252001913395118728076059975246587/500920280692735351562500 : ℝ)*x^4

noncomputable def c4 (x : ℝ) : ℝ :=
  (1215407215877098243631616249130204949/165265338228668380583896687500 : ℝ)+(-36239228628200760483240374561928514279937/413163345571670951459741718750000 : ℝ)*x^1+(192428762596196569211441392218581/500920280692735351562500 : ℝ)*x^2+(-252001913395118728076059975246587/500920280692735351562500 : ℝ)*x^3

noncomputable def c5 (x : ℝ) : ℝ :=
  (-710042219205073866182756657/128235591857340250000 : ℝ)+(1068744808213069039403838858251/20036811227709414062500 : ℝ)*x^1+(-84000637798372909358686658415529/500920280692735351562500 : ℝ)*x^2

noncomputable def inner (x y : ℝ) : ℝ := c0 x*y^1/1+c1 x*y^2/2+c2 x*y^3/3+c3 x*y^4/4+c4 x*y^5/5+c5 x*y^6/6

noncomputable def moving (x : ℝ) : ℝ := inner x (lam-x)-inner x b

noncomputable def outer (x : ℝ) : ℝ :=
  (721380414397306068589092640545442813393/5685394929829865289172704420000000000 : ℝ)*x^1+(-138443547722431792405658242244093622808889/137995022568686050708075350000000000000 : ℝ)*x^2+(8547474002471132966611570052184850277730562381/1565154953185294855961894919375000000000000 : ℝ)*x^3+(-169109819293187640462487647407701820365678967963/6311879903764594258612415847675000000000000 : ℝ)*x^4+(8454057583161104211607259362099739898507831449/76600484268987794400636114656250000000000 : ℝ)*x^5+(-1478544872346109492924150862610628692749028967/5577705165217557844706513203125000000000 : ℝ)*x^6+(13653332795961309420431043943120120840919/72303585475042416505454800781250000 : ℝ)*x^7+(19871032710726372197265279933197/160294489821675312500000000 : ℝ)*x^8+(84000637798372909358686658415529/270496951574077089843750000 : ℝ)*x^9

end Wu2008DoubleSieve.RefinedRetainedFTC

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.RetainedSixthCoefficient

namespace Wu2008DoubleSieve.RetainedSixthCoefficient

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open FixedCoefficientUpperEnclosure

open scoped Interval

noncomputable def rationalFifth : ℝ := 2*densityConstant*(upperLog (b/a))^2

end Wu2008DoubleSieve.RetainedSixthCoefficient

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NaturalSplitDensity

namespace Wu2008DoubleSieve.NaturalSplitDensity

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open FixedCoefficientUpperEnclosure RefinedRetainedDensity

open RetainedSixthDensity (lam m zmax error moving_geometry)

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

open scoped Interval

noncomputable def cut (x : ℝ) : ℝ := s-x

noncomputable def lowPrincipal (x y : ℝ) : ℝ :=
  (lam-x-y)/(2*a)*reciprocalUpper a (2*a) (1/2-x-y-a)

noncomputable def highPrincipal (x y : ℝ) : ℝ :=
  (lam-x-y)/(2*a)*reciprocalUpper (2*a) m (1/2-x-y-a)+error/(3*a)

noncomputable def lowCorrection (x y : ℝ) : ℝ :=
  (lam-x-y)^3/(3*a*(2*a)*(3*a)^2)

noncomputable def low (x y : ℝ) : ℝ :=
  lowPrincipal x y*reciprocalUpper a b x*reciprocalUpper (s-b) s y-
    lowCorrection x y*reciprocalLower b x*reciprocalLower s y

theorem cut_geometry {x : ℝ} (hx : x ∈ Icc a b) : b ≤ cut x ∧ cut x ≤ lam-x := by
  have hb : 2*b ≤ s := by norm_num [a,b,s,truncatedSixthLowerAlpha,truncatedSixthLowerBeta,truncatedSixthLowerSigma]
  have ha := truncatedSixthLower_parameters.1
  constructor
  · change b ≤ s-x
    linarith [hx.2]
  · dsimp [cut,lam,s,truncatedSixthLowerSigma]
    linarith

theorem low_geometry {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc (cut x) (lam-x)) :
    y ∈ Icc b (lam-x) ∧ y ∈ Icc (s-b) s ∧ 2*a ≤ 1/2-x-y ∧ 1/2-x-y ≤ 3*a := by
  have hc := cut_geometry hx
  have hm := moving_geometry hx
  have hyl : s-x ≤ y := hy.1
  have hyu : y ≤ 1/2-2*a-x := hy.2
  refine ⟨⟨hc.1.trans hy.1,hy.2⟩,⟨?_,hy.2.trans hm.2⟩,?_,?_⟩
  · linarith [hx.2]
  · linarith
  · dsimp [s,truncatedSixthLowerSigma] at hyl; linarith

theorem high_geometry {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc b (cut x)) :
    y ∈ Icc b (lam-x) ∧ y ≤ s-a ∧ 3*a ≤ 1/2-x-y ∧ 1/2-x-y ≤ zmax := by
  have hc := cut_geometry hx
  have hyu : y ≤ s-x := hy.2
  refine ⟨⟨hy.1,hy.2.trans hc.2⟩,?_,?_,?_⟩
  · linarith [hx.1]
  · dsimp [s,truncatedSixthLowerSigma] at hyu; linarith
  · dsimp [zmax]; linarith [hx.1,hy.1]

end Wu2008DoubleSieve.NaturalSplitDensity

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NaturalSplitLowFTC

namespace Wu2008DoubleSieve.NaturalSplitLowFTC

open Real Set MeasureTheory FixedCoefficientUpperEnclosure NaturalSplitDensity

open RefinedRetainedDensity

open RetainedSixthDensity (lam m zmax error)

open scoped Interval

noncomputable def c0 (x : ℝ) : ℝ :=
  (5197640254392384358547/154007680000000000 : ℝ)+(-83052670716238372616962613/121281048000000000000 : ℝ)*x^1+(4396309169202288475644954959/758006550000000000000 : ℝ)*x^2+(-28477865906893713100694815381/1137009825000000000000 : ℝ)*x^3+(62390038466581535062417154287/1137009825000000000000 : ℝ)*x^4+(-9169838704791446316363473893/189501637500000000000 : ℝ)*x^5

noncomputable def c1 (x : ℝ) : ℝ :=
  (-251970510126116144953150811/503836125120000000000 : ℝ)+(569960186695984231642146689/62979515640000000000 : ℝ)*x^1+(-18329033168780808009119656737547/275535380925000000000000 : ℝ)*x^2+(6106546858114777473064302809771/25831441961718750000000 : ℝ)*x^3+(-160446044181691299902396423653223/413303071387500000000000 : ℝ)*x^4+(3679655146706099558510272262309/17220961307812500000000 : ℝ)*x^5

noncomputable def c2 (x : ℝ) : ℝ :=
  (192340452760768926775739833/62979515640000000000 : ℝ)+(-1014296937633420841273979003/20993171880000000000 : ℝ)*x^1+(83618815653584039865495155627753/275535380925000000000000 : ℝ)*x^2+(-23665825528503197877884613567127/27553538092500000000000 : ℝ)*x^3+(9729827053580498615334231736117/9840549318750000000000 : ℝ)*x^4+(-10507007857332533765574247876087/34441922615625000000000 : ℝ)*x^5

noncomputable def c3 (x : ℝ) : ℝ :=
  (-179850930914132371167652321/18893854692000000000 : ℝ)+(430333264935723125885454348553/3306424571100000000000 : ℝ)*x^1+(-18913272230055529980760931123321/27553538092500000000000 : ℝ)*x^2+(1645762989864225571858408065343/1148064087187500000000 : ℝ)*x^3+(-10507007857332533765574247876087/11480640871875000000000 : ℝ)*x^4

noncomputable def c4 (x : ℝ) : ℝ :=
  (2873147421337951087164953269/188938546920000000000 : ℝ)+(-586571801788712299427973405109/3306424571100000000000 : ℝ)*x^1+(52039673005814190637154457579647/68883845231250000000000 : ℝ)*x^2+(-10507007857332533765574247876087/11480640871875000000000 : ℝ)*x^3

noncomputable def c5 (x : ℝ) : ℝ :=
  (-12687691379086934549163353/1259590312800000000 : ℝ)+(133681248043994967978970135253/1377676904625000000000 : ℝ)*x^1+(-10507007857332533765574247876087/34441922615625000000000 : ℝ)*x^2

noncomputable def inner (x y : ℝ) : ℝ := c0 x*y^1/1+c1 x*y^2/2+c2 x*y^3/3+c3 x*y^4/4+c4 x*y^5/5+c5 x*y^6/6

noncomputable def outer (x : ℝ) : ℝ :=
  (12952597244003/839726875200 : ℝ)*x^1+(-24678068972804987/440856609480000 : ℝ)*x^2+(560637509681552809/3306424571100000 : ℝ)*x^3+(-1127204258587018243/1653212285550000 : ℝ)*x^4+(3388405402976362807/1377676904625000 : ℝ)*x^5

noncomputable def rationalPart : ℝ := (10914500473995131197/7447730868905514768 : ℝ)

end Wu2008DoubleSieve.NaturalSplitLowFTC

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NaturalSplitHighFTC

namespace Wu2008DoubleSieve.NaturalSplitHighFTC

open Real Set MeasureTheory FixedCoefficientUpperEnclosure NaturalSplitDensity

open RefinedRetainedDensity

open RetainedSixthDensity (lam m zmax error)

open scoped Interval

noncomputable def c0 (x : ℝ) : ℝ :=
  (2855437597252408731870231123951205406857661/518594291789091521489629586460000000000 : ℝ)+(-42334963556345198620624867307718634990254283/393351252874007525401721470312500000000 : ℝ)*x^1+(184416272108656895442207106501247437476499663/190947210133013361845495859375000000000 : ℝ)*x^2+(-1549133963654252658646555316745561667/329574472721490160682625000000 : ℝ)*x^3+(30486174348105707784021930039717461887/2423341711187427652078125000000 : ℝ)*x^4+(-55867912099241407305311710777/3995769207367187500000 : ℝ)*x^5

noncomputable def c1 (x : ℝ) : ℝ :=
  (-11480029035141804142593849001390580135207636119/136649595886425615912517396032210000000000 : ℝ)+(175348076355345188967563949002908359786479669807/103648055132300982943353607427343750000000 : ℝ)*x^1+(-707137830328456903705996519473055581452588901827/50314589870049020846288158945312500000000 : ℝ)*x^2+(628628864966093936954198127357359248894183/10855359195264082167483960937500000 : ℝ)*x^3+(-439004124953006321313034125683703907831/3756179652340512860721093750000 : ℝ)*x^4+(87107925751406421183428354371433/1052885186141253906250000 : ℝ)*x^5

noncomputable def c2 (x : ℝ) : ℝ :=
  (420794201310824335910689266598180234384406699/663347552846726290837463087535000000000 : ℝ)+(-11568212401534605859890199015751011011890837969/1006291797400980416925763178906250000000 : ℝ)*x^1+(20067400681088645945372207687640673143172998967/244245581893441848768389121093750000000 : ℝ)*x^2+(-989734242326104365684076562361469536041127/3618453065088027389161320312500000 : ℝ)*x^3+(51777275070237408568564703834841/131610648267656738281250 : ℝ)*x^4+(-84000637798372909358686658415529/526442593070626953125000 : ℝ)*x^5

noncomputable def c3 (x : ℝ) : ℝ :=
  (-7299654742257498910933407127627329167/2778971953987605034875894000000 : ℝ)+(34889232583847577949148471544660751123237/868428735621126573398716875000000 : ℝ)*x^1+(-429086727019331843535120296772011376084779/1809226532544013694580660156250000 : ℝ)*x^2+(620549864280232725516942141155707/1052885186141253906250000 : ℝ)*x^3+(-252001913395118728076059975246587/526442593070626953125000 : ℝ)*x^4

noncomputable def c4 (x : ℝ) : ℝ :=
  (500437014868085495475960839324513687/86842873562112657339871687500 : ℝ)+(-1005748045675417740306627413670271330927/14006915090663331829011562500000 : ℝ)*x^1+(173438414940196665061022403880481/526442593070626953125000 : ℝ)*x^2+(-252001913395118728076059975246587/526442593070626953125000 : ℝ)*x^3

noncomputable def c5 (x : ℝ) : ℝ :=
  (-41767189365004345069573921/7927606107416500000 : ℝ)+(1068744808213069039403838858251/21057703722825078125000 : ℝ)*x^1+(-84000637798372909358686658415529/526442593070626953125000 : ℝ)*x^2

noncomputable def inner (x y : ℝ) : ℝ := c0 x*y^1/1+c1 x*y^2/2+c2 x*y^3/3+c3 x*y^4/4+c4 x*y^5/5+c5 x*y^6/6

noncomputable def outer (x : ℝ) : ℝ :=
  (15969364365265383955252091660179693327139954431/161079506973232151023988561611746210000000000 : ℝ)*x^1+(-28051784348403656898089343133623753911983288997267/35187270940754596097473229478294075000000000000 : ℝ)*x^2+(47720150300793701177989963006808046498215857039631/12810899614352401491798505878019687500000000000 : ℝ)*x^3+(-73232671044656722997838351203565747492925774823/4975106646350447181280973156512500000000000 : ℝ)*x^4+(103664380971907854043095657363693399853466111/1775809054237024265163111492187500000000 : ℝ)*x^5+(-1375289121390189252552866917443029792090169809/8792840948163906555662008359375000000000 : ℝ)*x^6+(9879189868904141131857436689619022916869/75987514366848575172387726562500000 : ℝ)*x^7+(8972171049512705524011870897991/505384889347801875000000000 : ℝ)*x^8+(84000637798372909358686658415529/284279000258138554687500000 : ℝ)*x^9

noncomputable def rationalPart : ℝ := (157117183992005529435453108165132508191012995710534861573/58899266977604804356966776546424148954526880320000000000 : ℝ)

end Wu2008DoubleSieve.NaturalSplitHighFTC

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.NaturalSplitActual

namespace Wu2008DoubleSieve.NaturalSplitActual

open Real Set MeasureTheory FixedCoefficientUpperEnclosure NaturalSplitDensity



open scoped Interval

noncomputable def newSixth : ℝ :=
  NaturalSplitHighFTC.rationalPart+NaturalSplitLowFTC.rationalPart

noncomputable def exactSixth : ℝ :=
  14195634170987930770085604909336115142970060629557233283705544909/
  3434673431296849357165490043023985995514180840660970560000000000

theorem sixth_exact : newSixth = exactSixth := by
  norm_num [newSixth,NaturalSplitHighFTC.rationalPart,NaturalSplitLowFTC.rationalPart,exactSixth]

end Wu2008DoubleSieve.NaturalSplitActual

end

section

-- Source: Wu04FullPsiClassical

namespace Wu04FullPsiClassical

open Wu2008DoubleSieve Set MeasureTheory Real

noncomputable section

def jPrimitive (A t : ℝ) : ℝ :=
  (2-4/A)*(log t-log (1-t)) + 4/(A*t)

def jDensity (A t : ℝ) : ℝ := 2*(A*t-2)/(A*t^2*(1-t))

def jLower (B A : ℝ) : ℝ :=
  jPrimitive A (1-1/A) - jPrimitive A (1-1/B)

theorem jPrimitive_deriv {A t : ℝ} (hA : 0 < A) (ht : 0 < t) (ht1 : t < 1) :
    HasDerivAt (jPrimitive A) (jDensity A t) t := by
  have h1 : 1-t ≠ 0 := by linarith
  have h := (((hasDerivAt_log ht.ne').sub
    (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).log h1)).const_mul (2-4/A)).add
    ((hasDerivAt_const t (4:ℝ)).div ((hasDerivAt_id t).const_mul A) (mul_ne_zero hA.ne' ht.ne'))
  convert h using 1 <;> first | rfl | (dsimp [jPrimitive, jDensity]; field_simp; ring)

theorem jDensity_continuous {A a b : ℝ} (hA : 0 < A) (ha : 0 < a) (hb : b < 1) :
    ContinuousOn (jDensity A) (Icc a b) := by
  have hn : ContinuousOn (fun t : ℝ => 2 * (A * t - 2)) (Icc a b) :=
    (continuousOn_const (c := (2 : ℝ))).mul
      (((continuousOn_const (c := A)).mul continuousOn_id).sub
        (continuousOn_const (c := (2 : ℝ))))
  have hd : ContinuousOn (fun t : ℝ => A * t ^ 2 * (1 - t)) (Icc a b) :=
    ((continuousOn_const (c := A)).mul (continuousOn_id.pow 2)).mul
      ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id)
  unfold jDensity
  apply hn.div hd
  intro t ht
  exact mul_ne_zero (mul_ne_zero hA.ne' (pow_ne_zero _ (ha.trans_le ht.1).ne'))
    (by linarith [ht.2])

theorem j_lower {A B : ℝ} (hB : 2 < B) (hBA : B ≤ A)
    (hg : 2 ≤ A*(1-1/B)) : jLower B A ≤ fourthRowClassicalJ B A := by
  have hA : 0 < A := (show (0:ℝ) < B by linarith).trans_le hBA
  have hab : 1-1/B ≤ 1-1/A := sub_le_sub_left
    (one_div_le_one_div_of_le (by linarith) hBA) 1
  have ha : 0 < 1-1/B := by
    have h := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) (by linarith : (1:ℝ)<B)
    exact sub_pos.mpr (by simpa only [one_div_one] using h)
  have hb : 1-1/A < 1 := sub_lt_self 1 (one_div_pos.mpr hA)
  have hc := jDensity_continuous hA ha hb
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) (by linarith)
  have he : (∫ t in (1-1/B)..(1-1/A), jDensity A t) = jLower B A := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [uIcc_of_le hab] at ht
      exact jPrimitive_deriv hA (ha.trans_le ht.1) (ht.2.trans_lt hb)
    · exact hi
  rw [← he]
  apply intervalIntegral.integral_mono_on hab hi (fourthRowClassical_J_integrable hBA hB)
  intro t ht
  have ht0 := ha.trans_le ht.1
  have ht1 : 0 < 1-t := by linarith [ht.2]
  have hz : 1 ≤ A*t-1 := by nlinarith [mul_le_mul_of_nonneg_left ht.1 hA.le]
  have hl := ClassicalLogBounds.log_tangent_lower (a:=1) (b:=A*t-1) (by norm_num) hz
  simp only [log_one, sub_zero] at hl
  have hd := div_le_div_of_nonneg_right hl (mul_nonneg ht0.le ht1.le)
  convert hd using 1; (dsimp [jDensity]; field_simp; ring)

def lUpper (A : ℝ) : ℝ := (A-3-log (A-2))/2

theorem l_upper {A : ℝ} (hA : 3 ≤ A) : fourthRowClassicalL A ≤ lUpper A := by
  have hp (t : ℝ) (ht : t ∈ Icc 2 (A-1)) : 0 < t ∧ 0 < t-1 := by
    constructor <;> linarith [ht.1]
  have hc : ContinuousOn (fun t : ℝ => (t-2)/(2*(t-1))) (Icc 2 (A-1)) := by
    have hn : ContinuousOn (fun t : ℝ => t - 2) (Icc 2 (A - 1)) :=
      continuousOn_id.sub (continuousOn_const (c := (2 : ℝ)))
    have hd : ContinuousOn (fun t : ℝ => 2 * (t - 1)) (Icc 2 (A - 1)) :=
      (continuousOn_const (c := (2 : ℝ))).mul
        (continuousOn_id.sub (continuousOn_const (c := (1 : ℝ))))
    apply hn.div hd
    intro t ht
    exact mul_ne_zero (by norm_num) (hp t ht).2.ne'
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) (by linarith)
  have he : (∫ t in (2:ℝ)..(A-1), (t-2)/(2*(t-1))) = lUpper A := by
    have h : (∫ t in (2:ℝ)..(A-1), (t-2)/(2*(t-1))) =
        ((A-1)-log ((A-1)-1))/2 - (2-log (2-1))/2 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => (t-log (t-1))/2)
      · intro t ht
        rw [uIcc_of_le (by linarith : (2:ℝ)≤A-1)] at ht
        convert ((hasDerivAt_id t).sub (((hasDerivAt_id t).sub_const 1).log (hp t ht).2.ne')).div_const 2 using 1 <;> first | rfl | (dsimp; field_simp [(hp t ht).2.ne']; ring)
      · exact hi
    rw [h]
    norm_num only [lUpper, show (2:ℝ)-1=1 by norm_num, log_one]
    rw [show A-1-1=A-2 by ring]
    ring
  rw [← he]
  apply intervalIntegral.integral_mono_on (by linarith) (fourthRowClassical_L_integrable (by linarith)) hi
  intro t ht
  have hl := SecondFunctionalFourSevenths.log_chord_bound (a:=1) (b:=t-1)
    (by norm_num) (by linarith [ht.1])
  simp only [div_one] at hl
  have hd := div_le_div_of_nonneg_right hl (hp t ht).1.le
  convert hd using 1; (field_simp [(hp t ht).1.ne', (hp t ht).2.ne']; ring)

def lSmallUpper (A : ℝ) : ℝ := 2*log ((A-1)/2)-log (A-2)

theorem l_small_upper {A : ℝ} (hA : 2 < A) (hA3 : A ≤ 3) :
    fourthRowClassicalL A ≤ lSmallUpper A := by
  have hab : A-1 ≤ 2 := by linarith
  have hp (t : ℝ) (ht : t ∈ Icc (A-1) 2) : 0 < t ∧ 0 < t-1 := by
    constructor <;> linarith [ht.1]
  have hc : ContinuousOn (fun t : ℝ => (1-1/(t-1))/t) (Icc (A-1) 2) := by
    apply ContinuousOn.div
    · exact continuousOn_const.sub (continuousOn_const.div
        (continuousOn_id.sub continuousOn_const) (fun t ht => (hp t ht).2.ne'))
    · exact continuousOn_id
    · exact fun t ht => (hp t ht).1.ne'
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) (by linarith)
  have he : (∫ t in (A-1)..(2:ℝ), (1-1/(t-1))/t) = -lSmallUpper A := by
    have h : (∫ t in (A-1)..(2:ℝ), (1-1/(t-1))/t) =
        (2*log 2-log (2-1)) - (2*log (A-1)-log ((A-1)-1)) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => 2*log t-log (t-1))
      · intro t ht
        rw [uIcc_of_le hab] at ht
        convert ((hasDerivAt_log (hp t ht).1.ne').const_mul 2).sub
          (((hasDerivAt_id t).sub_const 1).log (hp t ht).2.ne') using 1 <;> first | rfl | (dsimp; field_simp [(hp t ht).1.ne', (hp t ht).2.ne']; ring)
      · exact hi
    rw [h]
    rw [lSmallUpper, log_div (by linarith : A-1 ≠ 0) (by norm_num : (2:ℝ)≠0)]
    norm_num only [show (2:ℝ)-1=1 by norm_num, log_one]
    rw [show A-1-1=A-2 by ring]
    ring
  have hl : (∫ t in (A-1)..(2:ℝ), (1-1/(t-1))/t) ≤
      ∫ t in (A-1)..(2:ℝ), log (t-1)/t := by
    apply intervalIntegral.integral_mono_on hab hi (fourthRowClassical_L_integrable hA).symm
    intro t ht
    simpa only [one_div] using div_le_div_of_nonneg_right (Real.one_sub_inv_le_log_of_pos (hp t ht).2) (hp t ht).1.le
  rw [he, intervalIntegral.integral_symm] at hl
  change -lSmallUpper A ≤ -fourthRowClassicalL A at hl
  linarith only [hl]

end

end Wu04FullPsiClassical

end

section

-- Source: Wu04FullPsiSharp

namespace Wu04FullPsiSharp

open Wu2008DoubleSieve Set MeasureTheory Real SharpLogRecurrence

noncomputable section

def c (A : ℝ) : ℝ := 8/3-8/A+8/A^2-16/(3*A^3)

def d (A : ℝ) : ℝ := 8/A-8/A^2+16/(3*A^3)

def e (A : ℝ) : ℝ := -4/A^2+8/(3*A^3)

def f (A : ℝ) : ℝ := 16/(9*A^3)

def primitive (A t : ℝ) : ℝ :=
  c A*(log t-log (1-t)) + d A/t + e A/t^2 + f A/t^3

def lowerJ (B A : ℝ) : ℝ := primitive A (1-1/A)-primitive A (1-1/B)

theorem primitive_deriv {A t : ℝ} (hA : 0 < A) (ht : 0 < t) (ht1 : t < 1) :
    HasDerivAt (primitive A) (lowerLog (A*t-1)/(t*(1-t))) t := by
  have h1 : 1-t ≠ 0 := by linarith
  have h := (((((hasDerivAt_log ht.ne').sub
    (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).log h1)).const_mul (c A)).add
    ((hasDerivAt_const t (d A)).div (hasDerivAt_id t) ht.ne')).add
    ((hasDerivAt_const t (e A)).div ((hasDerivAt_id t).pow 2) (pow_ne_zero _ ht.ne'))).add
    ((hasDerivAt_const t (f A)).div ((hasDerivAt_id t).pow 3) (pow_ne_zero _ ht.ne'))
  convert h using 1 <;> first | rfl | (dsimp [lowerLog, c, d, e, f]; field_simp; ring)

theorem lower_j {A B : ℝ} (hB : 2 < B) (hBA : B ≤ A)
    (hg : 2 ≤ A*(1-1/B)) : lowerJ B A ≤ fourthRowClassicalJ B A := by
  have hA : 0 < A := (show (0:ℝ) < B by linarith).trans_le hBA
  have hab : 1-1/B ≤ 1-1/A := sub_le_sub_left
    (one_div_le_one_div_of_le (by linarith) hBA) 1
  have ha : 0 < 1-1/B := by
    apply sub_pos.mpr
    simpa only [one_div_one] using one_div_lt_one_div_of_lt
      (by norm_num : (0:ℝ)<1) (by linarith : (1:ℝ)<B)
  have hb : 1-1/A < 1 := sub_lt_self 1 (one_div_pos.mpr hA)
  have hp (t : ℝ) (ht : t ∈ Icc (1-1/B) (1-1/A)) :
      0 < t ∧ t < 1 ∧ 1 ≤ A*t-1 := by
    refine ⟨ha.trans_le ht.1, ht.2.trans_lt hb, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left ht.1 hA.le]
  have hc : ContinuousOn (fun t => lowerLog (A*t-1)/(t*(1-t)))
      (Icc (1-1/B) (1-1/A)) := by
    have ht : ContinuousOn (fun t : ℝ => t) (Icc (1 - 1/B) (1 - 1/A)) :=
      continuousOn_id
    have h₁ : ContinuousOn (fun t : ℝ => A*t-1) (Icc (1 - 1/B) (1 - 1/A)) :=
      ((continuousOn_const (c := A)).mul ht).sub (continuousOn_const (c := (1 : ℝ)))
    have hq : ContinuousOn (fun t : ℝ => ((A*t-1)-1)/((A*t-1)+1))
        (Icc (1 - 1/B) (1 - 1/A)) :=
      (h₁.sub (continuousOn_const (c := (1 : ℝ)))).div
        (h₁.add (continuousOn_const (c := (1 : ℝ)))) (fun t h => by
          change (A*t-1)+1 ≠ 0
          linarith [(hp t h).2.2])
    have hn : ContinuousOn (fun t : ℝ => lowerLog (A*t-1)) (Icc (1 - 1/B) (1 - 1/A)) :=
      ((continuousOn_const (c := (2 : ℝ))).mul hq).add
        (((continuousOn_const (c := (2 : ℝ))).mul (hq.pow 3)).div_const 3)
    have hd : ContinuousOn (fun t : ℝ => t * (1-t)) (Icc (1 - 1/B) (1 - 1/A)) :=
      ht.mul ((continuousOn_const (c := (1 : ℝ))).sub ht)
    exact hn.div hd (fun t h => mul_ne_zero (hp t h).1.ne' (sub_pos.mpr (hp t h).2.1).ne')
  have hi := hc.intervalIntegrable_of_Icc (μ:=volume) hab
  have he : (∫ t in (1-1/B)..(1-1/A), lowerLog (A*t-1)/(t*(1-t))) = lowerJ B A := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=primitive A)
    · intro t ht
      rw [uIcc_of_le hab] at ht
      exact primitive_deriv hA (hp t ht).1 (hp t ht).2.1
    · exact hi
  rw [← he]
  apply intervalIntegral.integral_mono_on hab hi (fourthRowClassical_J_integrable hBA hB)
  intro t ht
  exact div_le_div_of_nonneg_right (log_lower (hp t ht).2.2)
    (mul_nonneg (hp t ht).1.le (by linarith [(hp t ht).2.1]))

def upperL (A : ℝ) : ℝ := upperPrimitive (A-1)-upperPrimitive 2

theorem upper_l {A : ℝ} (hA : 3 ≤ A) : fourthRowClassicalL A ≤ upperL A := by
  have hab : 2 ≤ A-1 := by linarith
  have hi := upperLog_div_intervalIntegrable hab
  have he : (∫ t in (2:ℝ)..(A-1), upperLog (t-1)/t) = upperL A := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=upperPrimitive)
    · intro t ht
      rw [uIcc_of_le hab] at ht
      exact upperPrimitive_derivative ht.1
    · exact hi
  rw [← he]
  apply intervalIntegral.integral_mono_on hab (fourthRowClassical_L_integrable (by linarith)) hi
  intro t ht
  exact div_le_div_of_nonneg_right (log_upper (by linarith [ht.1])) (by linarith [ht.1])

end

end Wu04FullPsiSharp

end

section

-- Source: CompleteReciprocalKernel

namespace Wu2008DoubleSieve.Phase16

open Real Set MeasureTheory HighSixPhase9 SingleUpperHSource SingleUpperHIntegral Phase11 Phase12

open Phase13 (κh κH κh_pos κH_pos)

open Phase14 (w0 q1 q2 poly q1_pos q2_pos poly_nonneg)

noncomputable section

def L0 : ℝ := 407/2654

def r0 : ℝ := 1/4

def movingRight (δ : ℝ) : ℝ := (1/2-δ)/2

def U : ℝ := 53429911/125193600

def V : ℝ := 2343083/1017198

def f0 (t : ℝ) : ℝ := poly (t-L0)/(t*(1/2-t))

def logPrimitive (t : ℝ) : ℝ := -q2*t+U*log t-V*log (1/2-t)

def Gamma : ℝ := 2*(-q2*w0+U*log (r0/L0)+V*log ((1/2-L0)/(1/2-r0)))

def M : ℝ := poly w0/(L0*(1/2-r0))

def C16 : ℝ := Ctail+Cmid+Gamma

def movingC (δ : ℝ) : ℝ := Ctail+Cmid+2*∫ t in L0..movingRight δ, f0 t

theorem fixed_geometry : 0 < L0 ∧ L0 < r0 ∧ r0 < (1/2 : ℝ) ∧ r0-L0 = w0 := by
  norm_num [L0,r0,w0]

theorem moving_geometry {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    shapeLeft δ = L0-δ ∧ shapeLeft δ ≤ L0 ∧ L0 < movingRight δ ∧
      movingRight δ ≤ r0 ∧ r0-movingRight δ = δ/2 := by
  dsimp [shapeLeft,L0,movingRight,r0,truncatedSixthLowerAlpha]
  constructor
  · ring
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem poly_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : poly x ≤ poly y := by
  have h1 := mul_le_mul_of_nonneg_left hxy q1_pos.le
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) q2_pos.le
  unfold poly
  linarith only [h1,h2]

theorem poly_pos {x : ℝ} (hx : 0 ≤ x) : 0 < poly x := by
  have h1 := mul_nonneg q1_pos.le hx
  have h2 := mul_nonneg q2_pos.le (sq_nonneg x)
  unfold poly
  linarith only [κH_pos,h1,h2]

theorem f0_partial_fraction {t : ℝ} (ht : 0 < t) (htc : t < 1/2) :
    f0 t = -q2+U/t+V/(1/2-t) := by
  have ht' : t ≠ 0 := ne_of_gt ht
  have hc : 1/2-t ≠ 0 := ne_of_gt (sub_pos.mpr htc)
  unfold f0
  field_simp [ht',hc]
  norm_num [poly,L0,q1,q2,U,V,κH,κh,truncatedSixthLowerAlpha]
  field_simp [show 1-t*2 ≠ 0 by linarith]
  ring

theorem f0_continuous : ContinuousOn f0 (Icc L0 r0) := by
  have hsub : Continuous (fun t : ℝ => t - L0) := continuous_id.sub continuous_const
  have hnum : Continuous (fun t : ℝ => poly (t - L0)) := by
    unfold poly
    exact (continuous_const.add (continuous_const.mul hsub)).add
      (continuous_const.mul (hsub.pow 2))
  have hden : Continuous (fun t : ℝ => t * (1 / 2 - t)) :=
    continuous_id.mul (continuous_const.sub continuous_id)
  exact hnum.continuousOn.div hden.continuousOn (fun t ht =>
    (mul_pos (fixed_geometry.1.trans_le ht.1)
      (sub_pos.mpr (ht.2.trans_lt fixed_geometry.2.2.1))).ne')

theorem f0_integrable {a b : ℝ} (ha : L0 ≤ a) (hab : a ≤ b) (hb : b ≤ r0) :
    IntervalIntegrable f0 volume a b :=
  (f0_continuous.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab

theorem logPrimitive_deriv {t : ℝ} (ht : 0 < t) (htc : t < 1/2) :
    HasDerivAt logPrimitive (f0 t) t := by
  have h := (hasDerivAt_const t (1/2 : ℝ)).sub (hasDerivAt_id t)
  have hd := (((hasDerivAt_id t).const_mul (-q2)).add
    ((hasDerivAt_log (ne_of_gt ht)).const_mul U)).sub
      ((h.log (ne_of_gt (sub_pos.mpr htc))).const_mul V)
  rw [f0_partial_fraction ht htc]
  convert hd using 1 <;> first | rfl | (dsimp; ring)

theorem fixed_integral_closed : Gamma = 2*∫ t in L0..r0, f0 t := by
  have hi := f0_integrable le_rfl fixed_geometry.2.1.le le_rfl
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => logPrimitive_deriv
      (lt_of_lt_of_le fixed_geometry.1 (uIcc_of_le fixed_geometry.2.1.le ▸ ht).1)
      (lt_of_le_of_lt (uIcc_of_le fixed_geometry.2.1.le ▸ ht).2 fixed_geometry.2.2.1)) hi
  rw [hf]
  unfold Gamma logPrimitive
  rw [Real.log_div (ne_of_gt (by norm_num [r0])) (ne_of_gt fixed_geometry.1),
    Real.log_div (ne_of_gt (by norm_num [L0])) (ne_of_gt (by norm_num [r0]))]
  rw [← fixed_geometry.2.2.2]
  ring

theorem f0_bounds {t : ℝ} (ht : t ∈ Icc L0 r0) : 0 < f0 t ∧ f0 t ≤ M := by
  have ht0 := lt_of_lt_of_le fixed_geometry.1 ht.1
  have hc := sub_pos.mpr (lt_of_le_of_lt ht.2 fixed_geometry.2.2.1)
  have hp := poly_pos (sub_nonneg.mpr ht.1)
  have hpoly := poly_mono (sub_nonneg.mpr ht.1)
    (show t-L0 ≤ w0 by rw [← fixed_geometry.2.2.2]; linarith only [ht.2])
  have hden : L0*(1/2-r0) ≤ t*(1/2-t) :=
    mul_le_mul ht.1 (by linarith only [ht.2]) (by norm_num [r0]) ht0.le
  constructor
  · exact div_pos hp (mul_pos ht0 hc)
  · exact div_le_div₀ (hp.le.trans hpoly) hpoly (by norm_num [L0,r0]) hden

theorem strip_bounds {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    0 ≤ 2*∫ t in movingRight δ..r0, f0 t ∧
      2*∫ t in movingRight δ..r0, f0 t ≤ M*δ := by
  have hg := moving_geometry hδ hδhi
  have hi := f0_integrable hg.2.2.1.le hg.2.2.2.1 le_rfl
  have hn := intervalIntegral.integral_nonneg (μ := volume) (a := movingRight δ) (b := r0)
    hg.2.2.2.1 (fun t ht => (f0_bounds ⟨hg.2.2.1.le.trans ht.1,ht.2⟩).1.le)
  have hm := intervalIntegral.integral_mono_on hg.2.2.2.1 hi
    (intervalIntegrable_const (c := M))
    (fun t ht => (f0_bounds ⟨hg.2.2.1.le.trans ht.1,ht.2⟩).2)
  rw [intervalIntegral.integral_const] at hm
  simp only [smul_eq_mul] at hm
  rw [hg.2.2.2.2] at hm
  constructor <;> linarith only [hn,hm]

theorem movingC_bounds {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    0 ≤ movingC δ ∧ movingC δ ≤ C16 ∧ C16-M*δ ≤ movingC δ := by
  have hg := moving_geometry hδ hδhi
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (f0_integrable le_rfl hg.2.2.1.le hg.2.2.2.1)
    (f0_integrable hg.2.2.1.le hg.2.2.2.1 le_rfl)
  have hs := strip_bounds hδ hδhi
  have hn := intervalIntegral.integral_nonneg (μ := volume) hg.2.2.1.le
    (fun t ht => (f0_bounds ⟨ht.1,ht.2.trans hg.2.2.2.1⟩).1.le)
  unfold movingC C16
  rw [fixed_integral_closed]
  constructor
  · linarith only [Ctail_pos,Cmid_pos,hn]
  constructor <;> linarith only [hi,hs.1,hs.2]

theorem quartic_comparison {t : ℝ} (ht : t ∈ Icc L0 r0) :
    poly (t-L0)*(16+256*(r0-t)^2) ≤ f0 t := by
  have ht0 := lt_of_lt_of_le fixed_geometry.1 ht.1
  have hc := sub_pos.mpr (lt_of_le_of_lt ht.2 fixed_geometry.2.2.1)
  have he : (16+256*(r0-t)^2)*(t*(1/2-t)) = 1-256*(r0-t)^4 := by
    unfold r0
    ring
  have hh : (16+256*(r0-t)^2)*(t*(1/2-t)) ≤ 1 := by
    rw [he]
    nlinarith only [sq_nonneg ((r0-t)^2)]
  have hp := mul_le_mul_of_nonneg_left hh (poly_nonneg (sub_nonneg.mpr ht.1))
  apply (le_div_iff₀ (mul_pos ht0 hc)).2
  calc
    _ = poly (t-L0)*((16+256*(r0-t)^2)*(t*(1/2-t))) := by ring
    _ ≤ poly (t-L0) := by simpa only [mul_one] using hp

theorem quartic_strict_midpoint :
    poly ((L0+r0)/2-L0)*(16+256*(r0-(L0+r0)/2)^2) < f0 ((L0+r0)/2) := by
  norm_num [poly,f0,L0,r0,q1,q2,κH,κh,truncatedSixthLowerAlpha]

theorem Gamma_strict : 2*Phase15.fullMass w0 < Gamma := by
  have hp : Continuous (fun t : ℝ => poly (t-L0)*(16+256*(r0-t)^2)) := by
    unfold poly
    fun_prop
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    fixed_geometry.2.1 hp.continuousOn f0_continuous
    (fun t ht => quartic_comparison ⟨ht.1.le,ht.2⟩)
    ⟨(L0+r0)/2, by constructor <;> linarith only [fixed_geometry.2.1], quartic_strict_midpoint⟩
  have he := Phase15.curvature_polynomial_integral L0 r0 1
  simp only [one_mul] at he
  rw [fixed_geometry.2.2.2] at he
  rw [he] at hi
  rw [fixed_integral_closed]
  linarith only [hi]

theorem C15_identity : Phase15.C15 = Ctail+Cmid+2*Phase15.fullMass w0 := by
  have he := Phase15.curvature_coefficient_identity
  have hp := Phase14.polynomial_coefficient_identity
  unfold Phase15.C15 Phase14.C14 Cfull Phase15.fullMass Phase15.deltaKernel
  have hc : Cgeo = 32*q2/3*w0^3 := by
    norm_num [Cgeo,q2,w0,truncatedSixthLowerAlpha]
  rw [hc]
  unfold Phase14.deltaC Phase14.primitive
  ring

theorem C16_strict : Phase15.C15 < C16 := by
  rw [C15_identity]
  unfold C16
  linarith only [Gamma_strict]

theorem C16_pos : 0 < C16 := Phase15.C15_pos.trans C16_strict

end

end Wu2008DoubleSieve.Phase16

end

section

-- Source: CompleteReciprocalGain

namespace Wu2008DoubleSieve.Phase16

open Real Set MeasureTheory HighSixPhase9 SingleUpperHSource SingleUpperHIntegral Phase11 Phase12

open Phase13 (κh κH H_retained_quadratic)

open Phase14 (q1 q2 poly poly_nonneg)

noncomputable section

theorem actual_reciprocal_lower {δ t : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (ht : t ∈ Icc L0 (movingRight δ)) : amplitude δ*f0 t ≤ kernel δ t := by
  have hg := moving_geometry hδ hδhi
  have hts : t ∈ Icc (shapeLeft δ) ((1/2-δ)/2) := ⟨hg.2.1.trans ht.1,ht.2⟩
  have ht0 := lt_of_lt_of_le fixed_geometry.1 ht.1
  have hct : 0 < (1/2-δ)-t := by dsimp [movingRight] at ht; linarith [ht.2]
  have hc0 : 0 < 1/2-t := by linarith
  have hH := H_retained_quadratic hδ hδhi (shape_argument hδ hδhi hts)
  have he : amplitude δ*(κH+(25/468)*(23/5-argument δ t)^2+
      κh*(5/18)*(23/5-argument δ t)) = amplitude δ*poly (t-shapeLeft δ) := by
    unfold poly q1 q2 argument shapeLeft truncatedSixthLowerAlpha
    ring
  rw [he] at hH
  have hpoly := poly_mono (sub_nonneg.mpr ht.1)
    (show t-L0 ≤ t-shapeLeft δ by linarith only [hg.2.1])
  have hnum := mul_le_mul_of_nonneg_left hpoly (amplitude_nonneg hδ hδhi)
  have hp := mul_nonneg (amplitude_nonneg hδ hδhi) (poly_nonneg (sub_nonneg.mpr ht.1))
  have hd : t*((1/2-δ)-t) ≤ t*(1/2-t) :=
    mul_le_mul_of_nonneg_left (by linarith) ht0.le
  unfold f0 kernel
  rw [← mul_div_assoc]
  exact (div_le_div₀ hp le_rfl (mul_pos ht0 hct) hd).trans
    ((div_le_div_iff_of_pos_right (mul_pos ht0 hct)).2 (hnum.trans hH))

theorem actual_quad_lower {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    amplitude δ*(∫ t in L0..movingRight δ, f0 t) ≤
      ∫ t in shapeLeft δ..movingRight δ, kernel δ t := by
  have hg := moving_geometry hδ hδhi
  have hs := shape_geometry hδ hδhi
  have ha : truncatedSixthLowerAlpha/2 ≤ shapeLeft δ :=
    (by norm_num [truncatedSixthLowerAlpha] : truncatedSixthLowerAlpha/2 ≤ truncatedSixthLowerAlpha).trans hs.1
  have hi1 := kernel_integrable hδ hδhi ha hg.2.1 hg.2.2.1.le
  have hi2 := kernel_integrable hδ hδhi (ha.trans hg.2.1) hg.2.2.1.le le_rfl
  have hn := intervalIntegral.integral_nonneg (μ := volume) hg.2.1
    (fun t ht => kernel_nonneg hδ hδhi (ha.trans ht.1) (ht.2.trans hg.2.2.1.le))
  have hm := intervalIntegral.integral_mono_on hg.2.2.1.le
    ((f0_integrable le_rfl hg.2.2.1.le hg.2.2.2.1).const_mul (amplitude δ)) hi2
    (fun t ht => actual_reciprocal_lower hδ hδhi ht)
  rw [intervalIntegral.integral_const_mul] at hm
  have he := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  linarith only [hn,hm,he]

theorem three_piece_reciprocal_lower {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    tailCoefficient δ/5*((b0-a0)^5-(truncatedSixthLowerAlpha-a0)^5)+
      amplitude δ*(∫ t in L0..movingRight δ, f0 t)+
      (16*amplitude δ*middleMass)*((2/5)*truncatedSixthLowerAlpha) ≤
      ∫ t in truncatedSixthLowerAlpha..((1/2-δ)/2), kernel δ t := by
  have hg := tail_geometry hδ hδhi
  have hs := shape_geometry hδ hδhi
  have ha : truncatedSixthLowerAlpha/2 ≤ truncatedSixthLowerAlpha := by
    norm_num [truncatedSixthLowerAlpha]
  have hi1 := kernel_integrable hδ hδhi ha hg.2.1.le (hg.2.2.1.le.trans hg.2.2.2)
  have hi2 := kernel_integrable hδ hδhi (ha.trans hg.2.1.le) hg.2.2.1.le hg.2.2.2
  have hi3 := kernel_integrable hδ hδhi (ha.trans hs.1) hg.2.2.2 le_rfl
  have htail : tailCoefficient δ/5*((b0-a0)^5-(truncatedSixthLowerAlpha-a0)^5) ≤
      ∫ t in truncatedSixthLowerAlpha..b0, kernel δ t := by
    have hi : IntervalIntegrable (fun t : ℝ => tailCoefficient δ*(t-a0)^4)
        volume truncatedSixthLowerAlpha b0 :=
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 4)).intervalIntegrable _ _
    have hm := intervalIntegral.integral_mono_on hg.2.1.le hi hi1
      (fun t ht => kernel_tail_lower hδ hδhi ht)
    rwa [quartic_integral] at hm
  have hmiddle := middle_integral_lower hδ hδhi
  have hlast := actual_quad_lower hδ hδhi
  change amplitude δ*(∫ t in L0..movingRight δ, f0 t) ≤ ∫ t in shapeLeft δ..((1/2-δ)/2), kernel δ t at hlast
  have hadd12 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hadd123 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
  linarith only [htail,hmiddle,hlast,hadd12,hadd123]

theorem actual_low_H_reciprocal_lower {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    movingC δ*amplitude δ ≤ gainH34 δ/4 := by
  have hi := three_piece_reciprocal_lower hδ hδhi
  have he : movingC δ*amplitude δ = Ctail*amplitude δ+Cmid*amplitude δ+
      2*(amplitude δ*(∫ t in L0..movingRight δ, f0 t)) := by unfold movingC; ring
  rw [he,Ctail_identity,Cmid_identity]
  dsimp [gainH34,windowGain]
  linarith only [hi]

end

end Wu2008DoubleSieve.Phase16

end

section

-- Source: CoupledEndpointShapes

namespace Wu2008DoubleSieve.Phase17

open Real Set MeasureTheory HighSixPhase9

noncomputable section

def X (δ : ℝ) : ℝ := wuImprovementLimit false δ (18/5)

def Y (δ : ℝ) : ℝ := wuImprovementLimit true δ (23/5)

def κX : ℝ := 20096/1136369

def κY : ℝ := 3136/2360151

theorem κX_pos : 0 < κX := by norm_num [κX]

theorem κY_pos : 0 < κY := by norm_num [κY]

theorem X_nonneg {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) : 0 ≤ X δ :=
  wuImprovementLimit_nonneg false hδ (by linarith) (by norm_num) (by norm_num)

theorem Y_nonneg {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) : 0 ≤ Y δ :=
  wuImprovementLimit_nonneg true hδ (by linarith) (by norm_num) (by norm_num)

theorem full_reverse_integral (a b c0 c1 c2 c3 : ℝ) :
    (∫ u in a..b, c0+c1*(b-u)+c2*(b-u)^2+c3*(b-u)^3) =
      c0*(b-a)+(c1/2)*(b-a)^2+(c2/3)*(b-a)^3+(c3/4)*(b-a)^4 := by
  have hd : ∀ u : ℝ, HasDerivAt
      (fun x : ℝ => -c0*(b-x)-(c1/2)*(b-x)^2-(c2/3)*(b-x)^3-(c3/4)*(b-x)^4)
      (c0+c1*(b-u)+c2*(b-u)^2+c3*(b-u)^3) u := by
    intro u
    have h := (hasDerivAt_const u b).sub (hasDerivAt_id u)
    convert (((h.const_mul (-c0)).sub ((h.pow 2).const_mul (c1/2))).sub
      ((h.pow 3).const_mul (c2/3))).sub ((h.pow 4).const_mul (c3/4)) using 1 <;>
      first | rfl | (norm_num; ring)
  have hi : IntervalIntegrable
      (fun u : ℝ => c0+c1*(b-u)+c2*(b-u)^2+c3*(b-u)^3) volume a b := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hi
  calc
    _ = (-c0*(b-b)-(c1/2)*(b-b)^2-(c2/3)*(b-b)^3-(c3/4)*(b-b)^4)-
        (-c0*(b-a)-(c1/2)*(b-a)^2-(c2/3)*(b-a)^3-(c3/4)*(b-a)^4) := hf
    _ = _ := by ring

theorem h_raw_affine {δ u : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hu : u ∈ Icc (2 : ℝ) (18/5)) :
    X δ+amplitude δ*(5/13)*(18/5-u) ≤ wuImprovementLimit false δ u := by
  have hc := wuImprovementLimit_lower_cross (s := u) (t := (18/5 : ℝ))
    hδ (by linarith) hu.1 hu.2 (by norm_num)
  norm_num only at hc
  have hm : (∫ v in (u-1)..(13/5 : ℝ), (amplitude δ)*(5/13)) ≤
      ∫ v in (u-1)..(13/5 : ℝ), wuImprovementLimit true δ v/v := by
    apply intervalIntegral.integral_mono_on (by linarith [hu.2]) intervalIntegrable_const
      (wuImprovementLimit_div_intervalIntegrable true hδ (by linarith)
        (by linarith [hu.1]) (by linarith [hu.2]) (by norm_num))
    intro v hv
    have hs : amplitude δ ≤ wuImprovementLimit true δ v :=
      wuImprovementLimit_upper_antitone hδ (by linarith)
        ⟨by linarith [hu.1,hv.1],by linarith [hv.2]⟩
        ⟨by norm_num,by norm_num⟩ hv.2
    apply (le_div_iff₀ (by linarith [hu.1,hv.1])).2
    have hh := mul_le_mul_of_nonneg_left hv.2 (amplitude_nonneg hδ hδhi)
    nlinarith only [hs,hh]
  rw [intervalIntegral.integral_const,smul_eq_mul] at hm
  change X δ + _ ≤ _ at hc
  linarith only [hc,hm]

theorem H_raw_quadratic {δ s : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hs : s ∈ Icc (3 : ℝ) (23/5)) :
    Y δ+X δ*(5/18)*(23/5-s)+amplitude δ*(25/468)*(23/5-s)^2 ≤ wuImprovementLimit true δ s := by
  have hc := wuImprovementLimit_upper_cross (s := s) (t := (23/5 : ℝ))
    hδ (by linarith) (by linarith [hs.1]) hs.2 (by norm_num)
  norm_num only at hc
  have hm : (∫ u in (s-1)..(18/5 : ℝ), (X δ*(5/18))+(amplitude δ*(5/13)*(5/18))*(18/5-u)^1+(0)*(18/5-u)^2+(0)*(18/5-u)^3) ≤
      ∫ u in (s-1)..(18/5 : ℝ), wuImprovementLimit false δ u/u := by
    apply intervalIntegral.integral_mono_on (by linarith [hs.2])
      (show IntervalIntegrable (fun u : ℝ => (X δ*(5/18))+(amplitude δ*(5/13)*(5/18))*(18/5-u)^1+(0)*(18/5-u)^2+(0)*(18/5-u)^3) volume (s-1) (18/5) from
        (by apply Continuous.intervalIntegrable; fun_prop))
      (wuImprovementLimit_div_intervalIntegrable false hδ (by linarith)
        (by linarith [hs.1]) (by linarith [hs.2]) (by norm_num))
    intro u hu
    have hl := h_raw_affine hδ hδhi ⟨by linarith [hs.1,hu.1],hu.2⟩
    have hA := amplitude_nonneg hδ hδhi
    have hX := X_nonneg hδ hδhi
    have hY := Y_nonneg hδ hδhi
    have hz : 0 ≤ 18/5-u := by linarith [hu.2]
    have hp : 0 ≤ X δ+amplitude δ*(5/13)*(18/5-u) := by positivity
    have hh := mul_le_mul_of_nonneg_left hu.2 hp
    apply (le_div_iff₀ (by linarith [hs.1,hu.1])).2
    nlinarith only [hl,hh]
  simp only [pow_one] at hm
  rw [full_reverse_integral] at hm
  change Y δ + _ ≤ _ at hc
  nlinarith only [hc,hm]

theorem h_raw_cubic {δ s : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hs : s ∈ Icc (4 : ℝ) (28/5)) :
    (5/23)*(Y δ*(28/5-s)+((5/18)/2)*X δ*(28/5-s)^2+((25/468)/3)*amplitude δ*(28/5-s)^3) ≤ wuImprovementLimit false δ s := by
  have hc := wuImprovementLimit_lower_cross (s := s) (t := (28/5 : ℝ))
    hδ (by linarith) (by linarith [hs.1]) hs.2 (by norm_num)
  norm_num only at hc
  have hn := wuImprovementLimit_nonneg false hδ (by linarith : δ < 1/2)
    (s := (28/5 : ℝ)) (by norm_num) (by norm_num)
  have hm : (∫ u in (s-1)..(23/5 : ℝ), (Y δ*(5/23))+(X δ*(5/18)*(5/23))*(23/5-u)^1+(amplitude δ*(25/468)*(5/23))*(23/5-u)^2+(0)*(23/5-u)^3) ≤
      ∫ u in (s-1)..(23/5 : ℝ), wuImprovementLimit true δ u/u := by
    apply intervalIntegral.integral_mono_on (by linarith [hs.2])
      (show IntervalIntegrable (fun u : ℝ => (Y δ*(5/23))+(X δ*(5/18)*(5/23))*(23/5-u)^1+(amplitude δ*(25/468)*(5/23))*(23/5-u)^2+(0)*(23/5-u)^3) volume (s-1) (23/5) from
        (by apply Continuous.intervalIntegrable; fun_prop))
      (wuImprovementLimit_div_intervalIntegrable true hδ (by linarith)
        (by linarith [hs.1]) (by linarith [hs.2]) (by norm_num))
    intro u hu
    have hl := H_raw_quadratic hδ hδhi ⟨by linarith [hs.1,hu.1],hu.2⟩
    have hA := amplitude_nonneg hδ hδhi
    have hX := X_nonneg hδ hδhi
    have hY := Y_nonneg hδ hδhi
    have hz : 0 ≤ 23/5-u := by linarith [hu.2]
    have hp : 0 ≤ Y δ+X δ*(5/18)*(23/5-u)+amplitude δ*(25/468)*(23/5-u)^2 := by positivity
    have hh := mul_le_mul_of_nonneg_left hu.2 hp
    apply (le_div_iff₀ (by linarith [hs.1,hu.1])).2
    nlinarith only [hl,hh]
  simp only [pow_one] at hm
  rw [full_reverse_integral] at hm
  nlinarith only [hc,hn,hm]

theorem H_raw_quartic {δ s : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hs : s ∈ Icc (5 : ℝ) (33/5)) :
    (5/28)*(5/23)*(Y δ*(33/5-s)^2/2+((5/18)/6)*X δ*(33/5-s)^3+((25/468)/12)*amplitude δ*(33/5-s)^4) ≤ wuImprovementLimit true δ s := by
  have hc := wuImprovementLimit_upper_cross (s := s) (t := (33/5 : ℝ))
    hδ (by linarith) (by linarith [hs.1]) hs.2 (by norm_num)
  norm_num only at hc
  have hn := wuImprovementLimit_nonneg true hδ (by linarith : δ < 1/2)
    (s := (33/5 : ℝ)) (by norm_num) (by norm_num)
  have hm : (∫ u in (s-1)..(28/5 : ℝ), (0)+((5/28)*(5/23)*Y δ)*(28/5-u)^1+((5/28)*(5/23)*((5/18)/2)*X δ)*(28/5-u)^2+((5/28)*(5/23)*((25/468)/3)*amplitude δ)*(28/5-u)^3) ≤
      ∫ u in (s-1)..(28/5 : ℝ), wuImprovementLimit false δ u/u := by
    apply intervalIntegral.integral_mono_on (by linarith [hs.2])
      (show IntervalIntegrable (fun u : ℝ => (0)+((5/28)*(5/23)*Y δ)*(28/5-u)^1+((5/28)*(5/23)*((5/18)/2)*X δ)*(28/5-u)^2+((5/28)*(5/23)*((25/468)/3)*amplitude δ)*(28/5-u)^3) volume (s-1) (28/5) from
        (by apply Continuous.intervalIntegrable; fun_prop))
      (wuImprovementLimit_div_intervalIntegrable false hδ (by linarith)
        (by linarith [hs.1]) (by linarith [hs.2]) (by norm_num))
    intro u hu
    have hl := h_raw_cubic hδ hδhi ⟨by linarith [hs.1,hu.1],hu.2⟩
    have hA := amplitude_nonneg hδ hδhi
    have hX := X_nonneg hδ hδhi
    have hY := Y_nonneg hδ hδhi
    have hz : 0 ≤ 28/5-u := by linarith [hu.2]
    have hp : 0 ≤ (5/23)*(Y δ*(28/5-u)+((5/18)/2)*X δ*(28/5-u)^2+((25/468)/3)*amplitude δ*(28/5-u)^3) := by positivity
    have hh := mul_le_mul_of_nonneg_left hu.2 hp
    apply (le_div_iff₀ (by linarith [hs.1,hu.1])).2
    nlinarith only [hl,hh]
  simp only [pow_one] at hm
  rw [full_reverse_integral] at hm
  nlinarith only [hc,hn,hm]

theorem X_ge_four {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    wuImprovementLimit false δ 4 ≤ X δ := by
  have hc := wuImprovementLimit_lower_cross (s := (18/5 : ℝ)) (t := 4)
    hδ (by linarith) (by norm_num) (by norm_num) (by norm_num)
  norm_num only at hc
  have hi : 0 ≤ ∫ v in (13/5 : ℝ)..3, wuImprovementLimit true δ v/v := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro v hv
    exact div_nonneg (wuImprovementLimit_nonneg true hδ (by linarith)
      (by linarith [hv.1]) (by linarith [hv.2])) (by linarith [hv.1])
  change _ ≤ X δ at hc
  linarith only [hc,hi]

theorem Y_ge_five {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    wuImprovementLimit true δ 5 ≤ Y δ :=
  wuImprovementLimit_upper_antitone hδ (by linarith)
    ⟨by norm_num,by norm_num⟩ ⟨by norm_num,by norm_num⟩ (by norm_num)

theorem actual_coupled_system {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    (128/8073)*amplitude δ+(16/207)*X δ+(8/23)*Y δ ≤ X δ ∧
    (64/56511)*amplitude δ+(32/4347)*X δ+(8/161)*Y δ ≤ Y δ := by
  have hx := (h_raw_cubic hδ hδhi (s := 4) ⟨by norm_num,by norm_num⟩).trans
    (X_ge_four hδ hδhi)
  have hy := (H_raw_quartic hδ hδhi (s := 5) ⟨by norm_num,by norm_num⟩).trans
    (Y_ge_five hδ hδhi)
  constructor <;> nlinarith only [hx,hy]

theorem coupled_elimination (A x y : ℝ)
    (hx : (128/8073)*A+(16/207)*x+(8/23)*y ≤ x)
    (hy : (64/56511)*A+(32/4347)*x+(8/161)*y ≤ y) :
    κX*A ≤ x ∧ κY*A ≤ y := by
  norm_num [κX,κY]
  constructor <;> linarith only [hx,hy]

theorem actual_endpoints_closed {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    κX*amplitude δ ≤ X δ ∧ κY*amplitude δ ≤ Y δ :=
  coupled_elimination _ _ _ (actual_coupled_system hδ hδhi).1
    (actual_coupled_system hδ hδhi).2

theorem hCoupled {δ u : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hu : u ∈ Icc (2 : ℝ) (18/5)) :
    amplitude δ*(κX+(5/13)*(18/5-u)) ≤ wuImprovementLimit false δ u := by
  have hr := h_raw_affine hδ hδhi hu
  have he := (actual_endpoints_closed hδ hδhi).1
  nlinarith only [hr,he]

theorem HCoupled {δ s : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hs : s ∈ Icc (3 : ℝ) (23/5)) :
    amplitude δ*(κY+(25/468)*(23/5-s)^2+κX*(5/18)*(23/5-s)) ≤
      wuImprovementLimit true δ s := by
  have hr := H_raw_quadratic hδ hδhi hs
  have he := actual_endpoints_closed hδ hδhi
  have hm := mul_le_mul_of_nonneg_right he.1
    (show 0 ≤ (5/18 : ℝ)*(23/5-s) by nlinarith only [hs.2])
  nlinarith only [hr,he.2,hm]

end

end Wu2008DoubleSieve.Phase17

end

section

-- Source: CoupledEndpointFeedback

namespace Wu2008DoubleSieve.Phase17

open Real Set MeasureTheory HighSixPhase9

noncomputable section

def L0 : ℝ := log (1677/1432)+log (179/130)

def Lend : ℝ := Phase10.L+κX*L0

def rhoCoupled : ℝ := Phase10.rhoLog+κY+(17/60)*κX+κX*L0/2

theorem L0_pos : 0 < L0 := by
  exact add_pos (log_pos (by norm_num)) (log_pos (by norm_num))

theorem rhoCoupled_strict : Phase10.rhoLog < rhoCoupled := by
  have hp := mul_pos κX_pos L0_pos
  unfold rhoCoupled
  linarith only [hp,κX_pos,κY_pos]

theorem rhoCoupled_upper : rhoCoupled ≤ (1066145005621/5711754232080 : ℝ) := by
  have h1 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1677/1432)
  have h2 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 179/130)
  unfold rhoCoupled Phase10.rhoLog Phase10.L L0 κX κY
  linarith only [h1,h2]

theorem rhoCoupled_bounds : 0 < rhoCoupled ∧ rhoCoupled < 1 := by
  exact ⟨Phase10.rhoLog_bounds.1.trans rhoCoupled_strict,
    lt_of_le_of_lt rhoCoupled_upper (by norm_num)⟩

theorem endpoint_affine_identity (A u : ℝ) :
    A*(κX+(5/13)*(18/5-(179/50)*u)) =
      A*(κX+18/13)-(A*(179/130))*u := by ring

theorem endpoint_affine_integrable (A : ℝ) :
    IntervalIntegrable
      (fun u : ℝ => A*(κX+(5/13)*(18/5-(179/50)*u))/(u*(1-u)))
      volume (8/13) (129/179) := by
  simp_rw [endpoint_affine_identity]
  exact Phase10.weighted_affine_integrable (by norm_num) (by norm_num) (by norm_num) _ _

theorem endpoint_affine_integral (A : ℝ) :
    (∫ u in (8/13 : ℝ)..(129/179),
      A*(κX+(5/13)*(18/5-(179/50)*u))/(u*(1-u))) = A*Lend := by
  simp_rw [endpoint_affine_identity]
  rw [Phase10.weighted_affine_integral (by norm_num) (by norm_num) (by norm_num)]
  norm_num
  unfold Lend Phase10.L L0
  ring

theorem weighted_h_endpoint_lower {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    amplitude δ*Lend ≤
      ∫ u in (8/13 : ℝ)..(129/179),
        wuImprovementLimit false δ ((179/50)*u)/(u*(1-u)) := by
  rw [← endpoint_affine_integral]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (endpoint_affine_integrable _) (weighted_h_integrable hδ hδhi)
  intro u hu
  apply div_le_div_of_nonneg_right _ (le_of_lt (mul_pos (by linarith [hu.1])
    (by linarith [hu.2])))
  exact hCoupled hδ hδhi ⟨by linarith [hu.1],by linarith [hu.2]⟩

theorem retained_endpoint_first_functional {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    sourceP-penalty δ*envelopeE + amplitude δ*((289/5200)+κY+(17/60)*κX) +
      (1/2)*(amplitude δ*Lend) ≤ amplitude δ := by
  have hf := wuImprovementLimit_firstFunctionalGain
    (s := (13/5 : ℝ)) (t := (179/50 : ℝ)) hδ (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hH := HCoupled hδ hδhi (s := (179/50 : ℝ)) ⟨by norm_num,by norm_num⟩
  have hi := weighted_h_endpoint_lower hδ hδhi
  have hp := psi_delta_raw hδ hδhi
  norm_num only at hf hH
  dsimp [amplitude] at *
  nlinarith only [hf,hH,hi,hp]

theorem amplitudeClosedCoupled {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    (sourceP-penalty δ*envelopeE)/(1-rhoCoupled) ≤ amplitude δ := by
  apply (div_le_iff₀ (sub_pos.mpr rhoCoupled_bounds.2)).2
  have hr := retained_endpoint_first_functional hδ hδhi
  unfold rhoCoupled Phase10.rhoLog Lend at *
  nlinarith only [hr]

open SingleUpperHIntegral



end

end Wu2008DoubleSieve.Phase17

end

section

-- Source: CoupledKernel

namespace Wu2008DoubleSieve.Phase18

open Real Set MeasureTheory HighSixPhase9 SingleUpperHSource SingleUpperHIntegral Phase11 Phase12

open Phase16 (L0 r0 movingRight fixed_geometry moving_geometry)

noncomputable section

structure Coeff where
  k0 : ℝ
  k1 : ℝ
  k2 : ℝ

def Coeff.Nonneg (k : Coeff) : Prop := 0 ≤ k.k0 ∧ 0 ≤ k.k1 ∧ 0 ≤ k.k2

def poly (k : Coeff) (v : ℝ) : ℝ := k.k0+k.k1*v+k.k2*v^2

def U (k : Coeff) : ℝ := (k.k0-k.k1*L0+k.k2*L0^2)/(1/2)

def V (k : Coeff) : ℝ := (k.k0+k.k1*(1/2-L0)+k.k2*(1/2-L0)^2)/(1/2)

def f (k : Coeff) (t : ℝ) : ℝ := poly k (t-L0)/(t*(1/2-t))

def logPrimitive (k : Coeff) (t : ℝ) : ℝ := -k.k2*t+U k*log t-V k*log (1/2-t)

def Gamma (k : Coeff) : ℝ := 2*(-k.k2*Phase14.w0+U k*log (r0/L0)+V k*log ((1/2-L0)/(1/2-r0)))

def M (k : Coeff) : ℝ := poly k Phase14.w0/(L0*(1/2-r0))

def C (k : Coeff) : ℝ := Ctail+Cmid+Gamma k

def movingC (k : Coeff) (δ : ℝ) : ℝ := Ctail+Cmid+2*∫ t in L0..movingRight δ, f k t

theorem poly_nonneg {k : Coeff} (hk : k.Nonneg) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ poly k x := by
  exact add_nonneg (add_nonneg hk.1 (mul_nonneg hk.2.1 hx)) (mul_nonneg hk.2.2 (sq_nonneg x))

theorem poly_mono {k : Coeff} (hk : k.Nonneg) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : poly k x ≤ poly k y := by
  have h1 := mul_le_mul_of_nonneg_left hxy hk.2.1
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy 2) hk.2.2
  unfold poly
  linarith only [h1,h2]

theorem partial_fraction (k : Coeff) {t : ℝ} (ht : 0 < t) (htc : t < 1/2) :
    f k t = -k.k2+U k/t+V k/(1/2-t) := by
  have ht' : t ≠ 0 := ne_of_gt ht
  have hc : 1/2-t ≠ 0 := ne_of_gt (sub_pos.mpr htc)
  unfold f poly U V
  field_simp [ht',hc,show 1-t*2 ≠ 0 by linarith]
  ring

theorem f_continuous (k : Coeff) : ContinuousOn (f k) (Icc L0 r0) := by
  have hsub : Continuous (fun t : ℝ => t - L0) := continuous_id.sub continuous_const
  have hnum : Continuous (fun t : ℝ => poly k (t - L0)) := by
    unfold poly
    exact (continuous_const.add (continuous_const.mul hsub)).add
      (continuous_const.mul (hsub.pow 2))
  have hden : Continuous (fun t : ℝ => t * (1 / 2 - t)) :=
    continuous_id.mul (continuous_const.sub continuous_id)
  exact hnum.continuousOn.div hden.continuousOn (fun t ht =>
    (mul_pos (fixed_geometry.1.trans_le ht.1)
      (sub_pos.mpr (ht.2.trans_lt fixed_geometry.2.2.1))).ne')

theorem f_integrable (k : Coeff) {a b : ℝ} (ha : L0 ≤ a) (hab : a ≤ b) (hb : b ≤ r0) :
    IntervalIntegrable (f k) volume a b :=
  ((f_continuous k).mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab

theorem logPrimitive_deriv (k : Coeff) {t : ℝ} (ht : 0 < t) (htc : t < 1/2) :
    HasDerivAt (logPrimitive k) (f k t) t := by
  have h := (hasDerivAt_const t (1/2 : ℝ)).sub (hasDerivAt_id t)
  have hd := (((hasDerivAt_id t).const_mul (-k.k2)).add
    ((hasDerivAt_log (ne_of_gt ht)).const_mul (U k))).sub
      ((h.log (ne_of_gt (sub_pos.mpr htc))).const_mul (V k))
  rw [partial_fraction k ht htc]
  convert hd using 1 <;> first | rfl | (dsimp; ring)

theorem fixed_integral_closed (k : Coeff) : Gamma k = 2*∫ t in L0..r0, f k t := by
  have hi := f_integrable k le_rfl fixed_geometry.2.1.le le_rfl
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => logPrimitive_deriv k
      (lt_of_lt_of_le fixed_geometry.1 (uIcc_of_le fixed_geometry.2.1.le ▸ ht).1)
      (lt_of_le_of_lt (uIcc_of_le fixed_geometry.2.1.le ▸ ht).2 fixed_geometry.2.2.1)) hi
  rw [hf]
  unfold Gamma logPrimitive
  rw [Real.log_div (ne_of_gt (by norm_num [Phase16.r0])) (ne_of_gt fixed_geometry.1),
    Real.log_div (ne_of_gt (by norm_num [Phase16.L0])) (ne_of_gt (by norm_num [Phase16.r0]))]
  rw [← fixed_geometry.2.2.2]
  ring

theorem f_bounds {k : Coeff} (hk : k.Nonneg) {t : ℝ} (ht : t ∈ Icc L0 r0) :
    0 ≤ f k t ∧ f k t ≤ M k := by
  have ht0 := lt_of_lt_of_le fixed_geometry.1 ht.1
  have hc := sub_pos.mpr (lt_of_le_of_lt ht.2 fixed_geometry.2.2.1)
  have hp := poly_nonneg hk (sub_nonneg.mpr ht.1)
  have hpoly := poly_mono hk (sub_nonneg.mpr ht.1)
    (show t-L0 ≤ Phase14.w0 by rw [← fixed_geometry.2.2.2]; linarith only [ht.2])
  have hden : L0*(1/2-r0) ≤ t*(1/2-t) :=
    mul_le_mul ht.1 (by linarith only [ht.2]) (by norm_num [Phase16.r0]) ht0.le
  constructor
  · exact div_nonneg hp (mul_pos ht0 hc).le
  · exact div_le_div₀ (hp.trans hpoly) hpoly (by norm_num [Phase16.L0,Phase16.r0]) hden

theorem strip_bounds {k : Coeff} (hk : k.Nonneg) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    0 ≤ 2*∫ t in movingRight δ..r0, f k t ∧
      2*∫ t in movingRight δ..r0, f k t ≤ M k*δ := by
  have hg := moving_geometry hδ hδhi
  have hi := f_integrable k hg.2.2.1.le hg.2.2.2.1 le_rfl
  have hn := intervalIntegral.integral_nonneg (μ := volume) (a := movingRight δ) (b := r0)
    hg.2.2.2.1 (fun t ht => (f_bounds hk ⟨hg.2.2.1.le.trans ht.1,ht.2⟩).1)
  have hm := intervalIntegral.integral_mono_on hg.2.2.2.1 hi
    (intervalIntegrable_const (c := M k))
    (fun t ht => (f_bounds hk ⟨hg.2.2.1.le.trans ht.1,ht.2⟩).2)
  rw [intervalIntegral.integral_const] at hm
  simp only [smul_eq_mul] at hm
  rw [hg.2.2.2.2] at hm
  constructor <;> linarith only [hn,hm]

theorem movingC_bounds {k : Coeff} (hk : k.Nonneg) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    0 ≤ movingC k δ ∧ movingC k δ ≤ C k ∧ C k-M k*δ ≤ movingC k δ := by
  have hg := moving_geometry hδ hδhi
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (f_integrable k le_rfl hg.2.2.1.le hg.2.2.2.1)
    (f_integrable k hg.2.2.1.le hg.2.2.2.1 le_rfl)
  have hs := strip_bounds hk hδ hδhi
  have hn := intervalIntegral.integral_nonneg (μ := volume) hg.2.2.1.le
    (fun t ht => (f_bounds hk ⟨ht.1,ht.2.trans hg.2.2.2.1⟩).1)
  unfold movingC C
  rw [fixed_integral_closed k]
  constructor
  · linarith only [Ctail_pos,Cmid_pos,hn]
  constructor <;> linarith only [hi,hs.1,hs.2]

def old : Coeff := ⟨64/56511,21232/363285,1760929/187200⟩

def coupled : Coeff := ⟨3136/2360151,3333424/51136605,1760929/187200⟩

def Gamma18 : ℝ := Gamma coupled

def C18 : ℝ := C coupled

def M18 : ℝ := M coupled

theorem coupled_nonneg : coupled.Nonneg := by norm_num [Coeff.Nonneg,coupled]

theorem coupled_exact : U coupled = (41737566031/98182281600 : ℝ) ∧
    V coupled = (141660751/61363926 : ℝ) ∧
    M18 = (99532000231537/39960188611200 : ℝ) := by
  norm_num [U,V,M18,M,poly,coupled,Phase16.L0,Phase16.r0,Phase14.w0]

theorem old_poly (v : ℝ) : poly old v = Phase14.poly v := by
  norm_num [poly,old,Phase14.poly,Phase14.q1,Phase14.q2,Phase13.κH,Phase13.κh,truncatedSixthLowerAlpha]

theorem old_f (t : ℝ) : f old t = Phase16.f0 t := by rw [f,Phase16.f0,old_poly]

theorem old_Gamma : Gamma old = Phase16.Gamma := by
  rw [fixed_integral_closed,Phase16.fixed_integral_closed]
  simp_rw [old_f]

theorem coupled_poly_strict {v : ℝ} (hv : 0 ≤ v) : poly old v < poly coupled v := by
  have hp : 0 ≤ (214103488/31755831705 : ℝ)*v := mul_nonneg (by norm_num) hv
  norm_num [poly,old,coupled] at *
  linarith only [hp]

theorem coupled_f_strict {t : ℝ} (ht : t ∈ Icc L0 r0) : f old t < f coupled t := by
  apply (div_lt_div_iff_of_pos_right (mul_pos (fixed_geometry.1.trans_le ht.1)
    (sub_pos.mpr (ht.2.trans_lt fixed_geometry.2.2.1)))).2
  exact coupled_poly_strict (sub_nonneg.mpr ht.1)

theorem Gamma18_strict : Phase16.Gamma < Gamma18 := by
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    fixed_geometry.2.1 (f_continuous old) (f_continuous coupled)
    (fun t ht => (coupled_f_strict ⟨ht.1.le,ht.2⟩).le)
    ⟨(L0+r0)/2, by constructor <;> linarith only [fixed_geometry.2.1],
      coupled_f_strict (by constructor <;> linarith only [fixed_geometry.2.1])⟩
  rw [← old_Gamma,fixed_integral_closed]
  unfold Gamma18
  rw [fixed_integral_closed]
  linarith only [hi]

theorem C18_strict : Phase16.C16 < C18 := by
  unfold Phase16.C16 C18 C
  have h := Gamma18_strict
  change Phase16.Gamma < Gamma coupled at h
  linarith only [h]

theorem C18_pos : 0 < C18 := Phase16.C16_pos.trans C18_strict

theorem M18_pos : 0 < M18 := by rw [coupled_exact.2.2]; norm_num

end

end Wu2008DoubleSieve.Phase18

end

section

-- Source: CoupledKernelGain

namespace Wu2008DoubleSieve.Phase18

open Real Set MeasureTheory HighSixPhase9 SingleUpperHSource SingleUpperHIntegral Phase11 Phase12

open Phase16 (L0 r0 movingRight fixed_geometry moving_geometry)

open Phase17 (κX κY HCoupled rhoCoupled rhoCoupled_bounds amplitudeClosedCoupled)

noncomputable section

theorem actual_reciprocal_lower {δ t : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (ht : t ∈ Icc L0 (movingRight δ)) : amplitude δ*f coupled t ≤ kernel δ t := by
  have hg := moving_geometry hδ hδhi
  have hts : t ∈ Icc (shapeLeft δ) ((1/2-δ)/2) := ⟨hg.2.1.trans ht.1,ht.2⟩
  have ht0 := lt_of_lt_of_le fixed_geometry.1 ht.1
  have hct : 0 < (1/2-δ)-t := by dsimp [movingRight] at ht; linarith [ht.2]
  have hc0 : 0 < 1/2-t := by linarith
  have hH := HCoupled hδ hδhi (shape_argument hδ hδhi hts)
  have he : amplitude δ*(κY+(25/468)*(23/5-argument δ t)^2+
      κX*(5/18)*(23/5-argument δ t)) = amplitude δ*poly coupled (t-shapeLeft δ) := by
    congr 1
    dsimp [poly, coupled, Phase17.κX, Phase17.κY, argument, shapeLeft, truncatedSixthLowerAlpha]
    ring
  rw [he] at hH
  have hpoly := poly_mono coupled_nonneg (sub_nonneg.mpr ht.1)
    (show t-L0 ≤ t-shapeLeft δ by linarith only [hg.2.1])
  have hnum := mul_le_mul_of_nonneg_left hpoly (amplitude_nonneg hδ hδhi)
  have hp := mul_nonneg (amplitude_nonneg hδ hδhi) (poly_nonneg coupled_nonneg (sub_nonneg.mpr ht.1))
  have hd : t*((1/2-δ)-t) ≤ t*(1/2-t) :=
    mul_le_mul_of_nonneg_left (by linarith) ht0.le
  unfold f kernel
  rw [← mul_div_assoc]
  exact (div_le_div₀ hp le_rfl (mul_pos ht0 hct) hd).trans
    ((div_le_div_iff_of_pos_right (mul_pos ht0 hct)).2 (hnum.trans hH))

theorem actual_quad_lower {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    amplitude δ*(∫ t in L0..movingRight δ, f coupled t) ≤
      ∫ t in shapeLeft δ..movingRight δ, kernel δ t := by
  have hg := moving_geometry hδ hδhi
  have hs := shape_geometry hδ hδhi
  have ha : truncatedSixthLowerAlpha/2 ≤ shapeLeft δ :=
    (by norm_num [truncatedSixthLowerAlpha] : truncatedSixthLowerAlpha/2 ≤ truncatedSixthLowerAlpha).trans hs.1
  have hi1 := kernel_integrable hδ hδhi ha hg.2.1 hg.2.2.1.le
  have hi2 := kernel_integrable hδ hδhi (ha.trans hg.2.1) hg.2.2.1.le le_rfl
  have hn := intervalIntegral.integral_nonneg (μ := volume) hg.2.1
    (fun t ht => kernel_nonneg hδ hδhi (ha.trans ht.1) (ht.2.trans hg.2.2.1.le))
  have hm := intervalIntegral.integral_mono_on hg.2.2.1.le
    ((f_integrable coupled le_rfl hg.2.2.1.le hg.2.2.2.1).const_mul (amplitude δ)) hi2
    (fun t ht => actual_reciprocal_lower hδ hδhi ht)
  rw [intervalIntegral.integral_const_mul] at hm
  have he := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  linarith only [hn,hm,he]

theorem three_piece_reciprocal_lower {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    tailCoefficient δ/5*((b0-a0)^5-(truncatedSixthLowerAlpha-a0)^5)+
      amplitude δ*(∫ t in L0..movingRight δ, f coupled t)+
      (16*amplitude δ*middleMass)*((2/5)*truncatedSixthLowerAlpha) ≤
      ∫ t in truncatedSixthLowerAlpha..((1/2-δ)/2), kernel δ t := by
  have hg := tail_geometry hδ hδhi
  have hs := shape_geometry hδ hδhi
  have ha : truncatedSixthLowerAlpha/2 ≤ truncatedSixthLowerAlpha := by
    norm_num [truncatedSixthLowerAlpha]
  have hi1 := kernel_integrable hδ hδhi ha hg.2.1.le (hg.2.2.1.le.trans hg.2.2.2)
  have hi2 := kernel_integrable hδ hδhi (ha.trans hg.2.1.le) hg.2.2.1.le hg.2.2.2
  have hi3 := kernel_integrable hδ hδhi (ha.trans hs.1) hg.2.2.2 le_rfl
  have htail : tailCoefficient δ/5*((b0-a0)^5-(truncatedSixthLowerAlpha-a0)^5) ≤
      ∫ t in truncatedSixthLowerAlpha..b0, kernel δ t := by
    have hi : IntervalIntegrable (fun t : ℝ => tailCoefficient δ*(t-a0)^4)
        volume truncatedSixthLowerAlpha b0 :=
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 4)).intervalIntegrable _ _
    have hm := intervalIntegral.integral_mono_on hg.2.1.le hi hi1
      (fun t ht => kernel_tail_lower hδ hδhi ht)
    rwa [quartic_integral] at hm
  have hmiddle := middle_integral_lower hδ hδhi
  have hlast := actual_quad_lower hδ hδhi
  change amplitude δ*(∫ t in L0..movingRight δ, f coupled t) ≤ ∫ t in shapeLeft δ..((1/2-δ)/2), kernel δ t at hlast
  have hadd12 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hadd123 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
  linarith only [htail,hmiddle,hlast,hadd12,hadd123]

theorem actual_low_H_reciprocal_lower {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    movingC coupled δ*amplitude δ ≤ gainH34 δ/4 := by
  have hi := three_piece_reciprocal_lower hδ hδhi
  have he : movingC coupled δ*amplitude δ = Ctail*amplitude δ+Cmid*amplitude δ+
      2*(amplitude δ*(∫ t in L0..movingRight δ, f coupled t)) := by unfold movingC; ring
  rw [he,Ctail_identity,Cmid_identity]
  dsimp [gainH34,windowGain]
  linarith only [hi]

def g18 : ℝ := C18*sourceP/(1-rhoCoupled)

def B18 : ℝ := M18*sourceP/(1-rhoCoupled)+(100/49)*C18*envelopeE/(1-rhoCoupled)

theorem B18_pos : 0 < B18 := by
  unfold B18
  exact add_pos (div_pos (mul_pos M18_pos (by norm_num [sourceP])) (sub_pos.mpr rhoCoupled_bounds.2))
    (div_pos (mul_pos (mul_pos (by norm_num) C18_pos) (by norm_num [envelopeE]))
      (sub_pos.mpr rhoCoupled_bounds.2))

theorem gain18_linear_error {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    g18-B18*δ ≤ gainH34 δ/4 := by
  have hc := movingC_bounds coupled_nonneg hδ hδhi
  change 0 ≤ movingC coupled δ ∧ movingC coupled δ ≤ C18 ∧ C18-M18*δ ≤ movingC coupled δ at hc
  have hd := sub_pos.mpr rhoCoupled_bounds.2
  have hp : 0 < sourceP := by norm_num [sourceP]
  have he : 0 < envelopeE := by norm_num [envelopeE]
  have hpen : 0 ≤ penalty δ := by
    unfold penalty
    exact div_nonneg (by positivity) (by linarith)
  have hA := (mul_le_mul_of_nonneg_left (amplitudeClosedCoupled hδ hδhi) hc.1).trans
    (actual_low_H_reciprocal_lower hδ hδhi)
  have hP := mul_le_mul_of_nonneg_right hc.2.2 (div_pos hp hd).le
  have hE := mul_le_mul_of_nonneg_right hc.2.1 (mul_nonneg hpen (div_pos he hd).le)
  have hpenhi := mul_le_mul_of_nonneg_right (ParentPhase9HalfWeight.penalty_le hδ hδhi)
    (div_pos (mul_pos C18_pos he) hd).le
  have hrewrite : movingC coupled δ*((sourceP-penalty δ*envelopeE)/(1-rhoCoupled)) =
      movingC coupled δ*(sourceP/(1-rhoCoupled))-movingC coupled δ*(penalty δ*(envelopeE/(1-rhoCoupled))) := by ring
  rw [hrewrite] at hA
  unfold g18 B18
  simp only [div_eq_mul_inv] at hP hE hpenhi hA ⊢
  nlinarith only [hP,hE,hpenhi,hA]

end

end Wu2008DoubleSieve.Phase18

end

section

-- Source: UnroundedSameMother

namespace Wu2008DoubleSieve.Phase20

open Real

noncomputable section

def unroundedCoefficient : ℝ := HighSixDeltaLimit.limitCoefficient/4 + Phase18.g18

def rawPsi : ℝ :=
  firstFunctionalGainPsiOne HighSix.s HighSix.S * HighSix.primeIntegral 0

def fixedPsi : ℝ := 3629895479136046171/11308652260919376406875

def paidCoefficient : ℝ := GCurvatureChord.exactQuarter + fixedPsi + Phase18.g18

def psiPaymentLoss : ℝ := rawPsi-fixedPsi

theorem unrounded_coefficient_identity :
    unroundedCoefficient =
      TruncatedElevenClassicalCountLower.classicalCoefficient/4 + rawPsi + Phase18.g18 := by
  unfold unroundedCoefficient HighSixDeltaLimit.limitCoefficient
    HighSixDeltaLimit.localGainOne rawPsi
  ring

theorem unrounded_ordinary_P2_same_threshold (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧
      ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
        ((unroundedCoefficient-η)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
          ((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ)) ∧
        ((unroundedCoefficient-η)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
          ((Finset.filter (fun p => Nat.Prime p ∧ 0 < N-p ∧
            ArithmeticFunction.cardFactors (N-p) ≤ 2) (Finset.range (N+1))).card : ℝ)) := by
  obtain ⟨δ,hδ,hδhi,T,hT,h⟩ :=
    Phase10.same_mother_delta_payment Phase18.g18 Phase18.B18 Phase18.B18_pos
      (fun _ ha hb => Phase18.gain18_linear_error ha hb)
      (show 0 < 4*η by positivity)
  refine ⟨δ,hδ,hδhi,T,hT,?_⟩
  intro N hN he
  have hn := h N hN he
  have hp : (unroundedCoefficient-η)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
      ((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ) := by
    have hid : (unroundedCoefficient-η)*wuSingularSeries N*N/log N^(2 : ℕ) =
        ((HighSixDeltaLimit.limitCoefficient+4*Phase18.g18-4*η)*
          wuSingularSeries N*N/log N^(2 : ℕ))/4 := by
      unfold unroundedCoefficient
      ring
    rw [hid]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2 (by linarith only [hn])
  exact ⟨hp,hp⟩

end

end Wu2008DoubleSieve.Phase20

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GVariableCoefficient

namespace Wu2008DoubleSieve.GVariableCoefficient

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open FixedCoefficientScalarEnclosure FixedCoefficientUpperEnclosure FixedCoefficientHLowerEnclosure

open GVariableIntegral GVariableQuadratic

open scoped Interval

noncomputable def exactGain : ℝ :=
  8*((2776/10125)*(affinePrimitive 5 (c 5)-affinePrimitive 5 a)+
    (56/243)*(affinePrimitive 4 (c 4)-affinePrimitive 4 (c 5))+
    (quadraticPrimitive s-quadraticPrimitive (c 4)))

noncomputable def rationalGain : ℝ :=
  8*((2776/10125)*affinePayment 5 a (c 5)+
    (56/243)*affinePayment 4 (c 5) (c 4)+quadraticPayment)

end Wu2008DoubleSieve.GVariableCoefficient

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.JCubicPrimitive

namespace Wu2008DoubleSieve.JCubicPrimitive

open Real Set MeasureTheory SharpLogRecurrence SharpJBalance

open scoped Interval

noncomputable def density (v w t : ℝ) : ℝ := (v-w*t)^3/(t*(1-t)^4)

noncomputable def rationalPart (v w t : ℝ) : ℝ :=
  (v^3-w^3)/(1-t)+(v-w)^2*(v+2*w)/(2*(1-t)^2)+(v-w)^3/(3*(1-t)^3)

noncomputable def primitive (v w t : ℝ) : ℝ :=
  v^3*(log t-log (1-t))+rationalPart v w t

theorem derivative (v w : ℝ) {t : ℝ} (ht : t ≠ 0) (hu : 1-t ≠ 0) :
    HasDerivAt (primitive v w) (density v w t) t := by
  have hd := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
  have h := (((((hasDerivAt_log ht).sub (hd.log hu)).const_mul (v^3)).add
    ((hasDerivAt_const t (v^3-w^3)).div hd hu)).add
    ((hasDerivAt_const t ((v-w)^2*(v+2*w))).div ((hd.pow 2).const_mul 2)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)))).add
    ((hasDerivAt_const t ((v-w)^3)).div ((hd.pow 3).const_mul 3)
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 hu)))
  convert! h using 1
  · ext x; dsimp [primitive,rationalPart]; ring
  · dsimp [density]; field_simp [ht,hu]; ring

theorem integrable (v w : ℝ) {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hr : r < 1) :
    IntervalIntegrable (density v w) volume l r := by
  apply ContinuousOn.intervalIntegrable
  have hnum : Continuous (fun t : ℝ => (v - w * t) ^ 3) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).pow 3
  have hden : Continuous (fun t : ℝ => t * (1 - t) ^ 4) :=
    continuous_id.mul ((continuous_const.sub continuous_id).pow 4)
  refine hnum.continuousOn.div hden.continuousOn ?_
  intro t ht
  rw [uIcc_of_le hlr] at ht
  have ht₁ : 1 - t ≠ 0 := sub_ne_zero.mpr ((ht.2.trans_lt hr).ne')
  exact mul_ne_zero (hl.trans_le ht.1).ne' (pow_ne_zero 4 ht₁)

theorem integral (v w : ℝ) {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hr : r < 1) :
    (∫ t in l..r, density v w t) = primitive v w r-primitive v w l := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (integrable v w hl hlr hr)
  intro t ht
  rw [uIcc_of_le hlr] at ht
  exact derivative v w (hl.trans_le ht.1).ne' (by linarith [ht.2])

noncomputable def crossRatio (l r : ℝ) : ℝ := r*(1-l)/(l*(1-r))

noncomputable def mass (v w l r : ℝ) : ℝ :=
  v^3*log (crossRatio l r)+rationalPart v w r-rationalPart v w l

theorem integral_mass (v w : ℝ) {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hr : r < 1) :
    (∫ t in l..r, density v w t) = mass v w l r := by
  rw [integral v w hl hlr hr]
  have hr0 := hl.trans_le hlr
  have hl1 : 1-l ≠ 0 := by linarith
  have hr1 : 1-r ≠ 0 := by linarith
  dsimp [primitive,mass,crossRatio]
  rw [log_div (mul_ne_zero hr0.ne' hl1) (mul_ne_zero hl.ne' hr1),
    log_mul hr0.ne' hl1,log_mul hl.ne' hr1]
  ring

noncomputable def splitLowerLog (q : ℝ) : ℝ := 2*(56/81)+lowerLog (q/4)

end Wu2008DoubleSieve.JCubicPrimitive

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.JCubicActualMass

namespace Wu2008DoubleSieve.JCubicActualMass

open Real Set MeasureTheory SharpLogRecurrence SharpJBalance JCubicPrimitive

open scoped Interval

noncomputable def fullDensity (v w t : ℝ) : ℝ :=
  packet (2*v) 0 (2*v) (2*(v-w)) 0 1 1 t+(2/3)*density v w t

noncomputable def fullMass (v w l r : ℝ) : ℝ :=
  (2*v+(2/3)*v^3)*log (crossRatio l r)+
  2*(v-w)*(1/(1-r)-1/(1-l))+
  (2/3)*(rationalPart v w r-rationalPart v w l)

theorem full_integrable (v w : ℝ) {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hr : r < 1) :
    IntervalIntegrable (fullDensity v w) volume l r :=
  (packet_integrable hl hlr hr (by norm_num) (by linarith)).add
    ((integrable v w hl hlr hr).const_mul (2/3))

theorem full_integral (v w : ℝ) {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hr : r < 1) :
    (∫ t in l..r, fullDensity v w t) = fullMass v w l r := by
  have hi := packet_integrable (A := 2*v) (E := 0) (B := 2*v) (C := 2*(v-w))
    (D := 0) (d := 1) (e := 1) hl hlr hr (by norm_num) (by linarith)
  unfold fullDensity
  rw [intervalIntegral.integral_add hi ((integrable v w hl hlr hr).const_mul (2/3)),
    intervalIntegral.integral_const_mul, integral_mass v w hl hlr hr,
    packet_integral hl hlr hr (by norm_num) (by linarith)]
  have hr0 := hl.trans_le hlr
  have hl1 : 1-l ≠ 0 := by linarith
  have hr1 : 1-r ≠ 0 := by linarith
  dsimp [fullMass,mass,crossRatio]
  rw [log_div hr0.ne' hl.ne',log_div hl1 hr1,
    log_div (mul_ne_zero hr0.ne' hl1) (mul_ne_zero hl.ne' hr1),
    log_mul hr0.ne' hl1,log_mul hl.ne' hr1]
  ring

theorem fullDensity_eq (v w : ℝ) {t : ℝ} (ht : t ≠ 0) (hu : 1-t ≠ 0) :
    fullDensity v w t =
      (2*((v-w*t)/(1-t))+(2/3)*((v-w*t)/(1-t))^3)/(t*(1-t)) := by
  dsimp [fullDensity,packet,density]
  field_simp [ht,hu]
  ring

end Wu2008DoubleSieve.JCubicActualMass

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.JCubicRationalLower

namespace Wu2008DoubleSieve.JCubicRationalLower

open Real Set MeasureTheory SharpLogRecurrence SharpJBalance JCubicPrimitive JCubicActualMass

noncomputable def pairedLowerLog (l r : ℝ) : ℝ :=
  lowerLog (r/l)+lowerLog ((1-l)/(1-r))

noncomputable def paidMass (v w l r p : ℝ) : ℝ :=
  (2*v+(2/3)*v^3)*p+2*(v-w)*(1/(1-r)-1/(1-l))+
  (2/3)*(rationalPart v w r-rationalPart v w l)

noncomputable def seventhRational : ℝ := paidMass 1 3 s (1/3) (pairedLowerLog s (1/3))

noncomputable def eighthRational : ℝ := paidMass (1/3) 1 a (1/3) (splitLowerLog (crossRatio a (1/3)))

noncomputable def ninthRational : ℝ := paidMass (1-2*s) 1 b s (pairedLowerLog b s)

noncomputable def weightedRational : ℝ := 16*seventhRational+8*eighthRational+8*ninthRational

end Wu2008DoubleSieve.JCubicRationalLower

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourPositiveLogLower

namespace Wu2008DoubleSieve.FourPositiveLogLower

open Real Set MeasureTheory FourRoughClosedMass

open scoped Interval

noncomputable def tailLog : ℝ := log beta-log alpha

end Wu2008DoubleSieve.FourPositiveLogLower

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourPositiveRationalLower

namespace Wu2008DoubleSieve.FourPositiveRationalLower

open Real FourRoughClosedMass FourPositiveLogLower SharpLogRecurrence

noncomputable def rationalTail : ℝ := lowerLog (beta/alpha)

noncomputable def rationalCross : ℝ := lowerLog ((lam-beta)/beta)

noncomputable def rationalTen : ℝ := rationalTail^4/(48*beta)

noncomputable def rationalEleven : ℝ := rationalCross*rationalTail^3/(12*beta)

noncomputable def weightedRational : ℝ := 8*rationalTen+8*rationalEleven

end Wu2008DoubleSieve.FourPositiveRationalLower

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.BaseUpperSplitCoefficient

namespace Wu2008DoubleSieve.BaseUpperSplitCoefficient

open Real ClassicalAnalyticLeaves FixedCoefficientUpperEnclosure

noncomputable def newUpper : ℝ :=
  BaseUpperSplitRecurrence.newBase+RetainedSixthCoefficient.rationalFifth+
  NaturalSplitActual.newSixth+47/481250-
  FixedCoefficientHLowerEnclosure.rationalH-GVariableCoefficient.rationalGain-
  JCubicRationalLower.weightedRational-FourPositiveRationalLower.weightedRational

end Wu2008DoubleSieve.BaseUpperSplitCoefficient

end

section

-- Source: ClassicalSignedBounds

namespace Wu2008DoubleSieve.Phase22

open Real Set MeasureTheory ClassicalAnalyticLeaves

open FixedCoefficientUpperEnclosure (a b s reciprocalPrimitive)

open FixedCoefficientHLowerEnclosure (c)

open scoped Interval

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

noncomputable section

def u (t : ℝ) : ℝ := (1/2-t)/a

def pull (t : ℝ) : ℝ := -wuLowerCoefficient (u t+1)

theorem pull_derivative {t : ℝ} (ht : t ∈ Icc a s) :
    HasDerivAt pull (t*ClassicalSingleBounds.g t) t := by
  have ha := truncatedSixthLower_parameters.1
  have ht0 := ha.trans_le ht.1
  have hu : 3 ≤ u t := by
    apply (le_div_iff₀ ha).2
    have hs : t ≤ 1/2-3*a := ht.2
    linarith
  have hz : u t ≠ 0 := by linarith
  have hd : 1/2-t ≠ 0 := by
    have hs : t ≤ 1/2-3*a := ht.2
    linarith
  have hf := (hasDerivAt_mul_jr1965f (show 2 < u t+1 by linarith)).div_const
    (2*exp eulerMascheroniConstant)
  have hf' : HasDerivAt wuLowerCoefficient (wuUpperCoefficient (u t)/(u t)) (u t+1) := by
    convert! hf using 1
    rw [show u t+1-1=u t by ring,wuUpperCoefficient_div hz]
  have hc := hf'.comp t (((hasDerivAt_const t (1/2 : ℝ)).sub (hasDerivAt_id t)).div_const a |>.add_const 1)
  apply hc.neg.congr_deriv
  dsimp [ClassicalSingleBounds.g,u]
  field_simp [ha.ne',ht0.ne',hd]
  ring

def AP (j C d t : ℝ) : ℝ := C*reciprocalPrimitive t+d*GVariableIntegral.affinePrimitive j t

def alphaModel : ℝ := log 3+(BaseRecurrenceLower.Q 4-BaseRecurrenceLower.Q 3)+
  (BaseRecurrenceLower.P 4 (34832/30375) (56/243) 5-BaseRecurrenceLower.P 4 (34832/30375) (56/243) 4)+
  (BaseRecurrenceLower.P 5 (340/243) (2776/10125) (1127/200)-BaseRecurrenceLower.P 5 (340/243) (2776/10125) 5)

def sharedBaseCap : ℝ := 58604765335652/1092191900625

def newUpper : ℝ := BaseUpperSplitCoefficient.newUpper-
  (BaseUpperSplitRecurrence.newBase-sharedBaseCap)

theorem gain_exact : BaseUpperSplitCoefficient.newUpper-newUpper =
    (27501906098537/54609595031250 : ℝ) := by
  norm_num [newUpper,sharedBaseCap,BaseUpperSplitRecurrence.newBase,a,b,
    truncatedSixthLowerAlpha,truncatedSixthLowerBeta]

end

end Wu2008DoubleSieve.Phase22

end

section

-- Source: SharedClassicalLower

namespace Wu2008DoubleSieve.Phase23

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open FixedCoefficientUpperEnclosure (a b s reciprocalPrimitive)

open FixedCoefficientHLowerEnclosure (c)

open Phase22 (u pull AP)

open scoped Interval

noncomputable section

def CP (v : ℝ) : ℝ := (11/2)*log v-(15/4)*v+v^2/2-v^3/36

theorem CP_derivative {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt CP (VariableUpperEnvelope.cubic v/v) v := by
  convert ((((hasDerivAt_log hv).const_mul (11/2)).sub
    ((hasDerivAt_id v).const_mul (15/4))).add
    (((hasDerivAt_id v).pow 2).div_const 2)).sub
    (((hasDerivAt_id v).pow 3).div_const 36) using 1 <;>
    first | rfl | (dsimp [VariableUpperEnvelope.cubic]; field_simp; ring)

theorem CP_difference {l r : ℝ} (hl : l ≠ 0) (hr : r ≠ 0) :
    CP r-CP l = (11/2)*log (r/l)-(15/4)*(r-l)+(r^2-l^2)/2-(r^3-l^3)/36 := by
  rw [log_div hr hl]
  unfold CP
  ring

def alphaModel : ℝ := log 3+(CP 4-CP 3)+
  (BaseRecurrenceLower.P 0 GConvexChord.C GConvexChord.m 5-BaseRecurrenceLower.P 0 GConvexChord.C GConvexChord.m 4)+
  (42823/151875)*(1127/200-5)

def gModel : ℝ := (8/a)*(42823/151875)*log (c 5/a)+8*GConvexChord.endpoint+
  8*(VariableGIntegral.primitive s-VariableGIntegral.primitive (c 4))+8*log (6*a/s)

def modelBase : ℝ :=
  24*(11104/10125+((11/2)*SharpLogRecurrence.lowerLog (4/3)-(15/4)*(4-3)+
      (4^2-3^2)/2-(4^3-3^3)/36)+GConvexChord.m+GConvexChord.C*SharpLogRecurrence.lowerLog (5/4)+
      (42823/151875)*(1127/200-5))+
  8*(11104/10125+((78/25)^2-3^2)/18-(2/3)*(78/25-3)+2*SharpLogRecurrence.lowerLog ((78/25)/3))

end

end Wu2008DoubleSieve.Phase23

end

section

-- Source: JointFourUpper

namespace Wu2008DoubleSieve.Phase24

open Real Set MeasureTheory FourRoughClosedMass ClassicalLogFourBounds

open FourLogAffine (ell)

open scoped Interval

noncomputable section

def c : ℝ := lam-alpha

def A : ℝ := FourLogAffine.w+alpha/c

theorem c_pos : 0 < c := by
  norm_num [c,lam,alpha,truncatedSixthLowerLambda,truncatedSixthLowerAlpha]

def Z (z : ℝ) : ℝ := -A*ell z-ell z^2/2-z/c

def F (y : ℝ) : ℝ :=
  (-ell y^2/2+(1-A)*ell y+(A-1+beta/c))/y+log y/c

def H (x : ℝ) : ℝ := F beta*log x-
  (ell x^2/2+(A-2)*ell x+(3-2*A-beta/c))/x-log x^2/(2*c)

def exactMass (L : ℝ) : ℝ :=
  (1/(2*alpha)+1/(2*c))*L^2+
    ((A-2)/alpha+(A-1+beta/c)/beta)*L+
    (3-2*A-beta/c)*(1/alpha-1/beta)

def newFour : ℝ := (32/7)*((1/(2*alpha)+1/(2*c))*FourLogAffine.u^2+
    ((A-2)/alpha+(A-1+beta/c)/beta)*FourLogAffine.l+
    (3-2*A-beta/c)*(1/alpha-1/beta))

end

end Wu2008DoubleSieve.Phase24

end

section

-- Source: JointHMotherPayment

namespace Wu2008DoubleSieve.JointHMotherPayment

open Real SingleUpperHIntegral HighSixDeltaLimit

noncomputable section

theorem fixed_coefficient_identity (δ : ℝ) :
    JointHMother.psiCoefficient δ = HighSixLowHMother.psiCoefficient δ +
      (8*BaseHGain.originalGain+fifthHGain) := by
  unfold JointHMother.psiCoefficient HighSixLowHMother.psiCoefficient
  ring

theorem fixed_same_mother_identity (δ : ℝ) :
    JointHMother.psiCoefficient δ = HighSixPsiMother.psiCoefficient δ + gainH34 δ +
      (8*BaseHGain.originalGain+fifthHGain) := by
  rw [fixed_coefficient_identity, ParentPhase9HalfWeightCount.same_mother_identity]

theorem same_mother_delta_payment {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧
      ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
        (limitCoefficient+4*Phase18.g18+(8*BaseHGain.originalGain+fifthHGain)-ε)*
          wuSingularSeries N*N/log N^(2 : ℕ) ≤
          4*((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ) := by
  have herror := Phase18.B18_pos
  have he : 0 < ε/3 := by positivity
  obtain ⟨a,ha,ha1,hclose⟩ := coefficient_close he
  let δ : ℝ := min (a/2) (ε/(12*(Phase18.B18+1)))
  have hδ : 0 < δ := lt_min (half_pos ha) (div_pos hε (by positivity))
  have hδa : δ < a := (min_le_left _ _).trans_lt (half_lt_self ha)
  have hδhi : δ ≤ 1/100 := hδa.le.trans ha1
  have hδb : δ ≤ ε/(12*(Phase18.B18+1)) := min_le_right _ _
  have hpay : 12*(Phase18.B18+1)*δ ≤ ε := by
    have hh := (le_div_iff₀ (by positivity : 0 < 12*(Phase18.B18+1))).mp hδb
    nlinarith only [hh]
  have hbudget : 4*Phase18.B18*δ ≤ ε/3 := by nlinarith only [hpay,hδ]
  have hcoef := (abs_lt.mp (hclose δ hδ hδa)).1
  have hh := Phase18.gain18_linear_error hδ hδhi
  obtain ⟨T,hT,hcount⟩ := JointHMother.actual_count_lower hδ hδhi he
  refine ⟨δ,hδ,hδhi,T,hT,?_⟩
  intro N hN heven
  have hm := hcount N hN heven
  rw [fixed_same_mother_identity] at hm
  have hc : limitCoefficient+4*Phase18.g18+(8*BaseHGain.originalGain+fifthHGain)-ε ≤
      HighSixPsiMother.psiCoefficient δ+gainH34 δ+(8*BaseHGain.originalGain+fifthHGain)-ε/3 := by
    linarith only [hcoef,hh,hbudget]
  have hs := (HighSixPhase6.original_scale_positive (show 512 ≤ N by omega)).le
  have hp := mul_le_mul_of_nonneg_right hc hs
  calc
    _ = (limitCoefficient+4*Phase18.g18+(8*BaseHGain.originalGain+fifthHGain)-ε)*
        (wuSingularSeries N*N/log N^(2 : ℕ)) := by ring
    _ ≤ (HighSixPsiMother.psiCoefficient δ+gainH34 δ+(8*BaseHGain.originalGain+fifthHGain)-ε/3)*
        (wuSingularSeries N*N/log N^(2 : ℕ)) := hp
    _ = (HighSixPsiMother.psiCoefficient δ+gainH34 δ+(8*BaseHGain.originalGain+fifthHGain)-ε/3)*
        wuSingularSeries N*N/log N^(2 : ℕ) := by ring
    _ ≤ _ := hm

def unroundedCoefficient : ℝ := Phase20.unroundedCoefficient+(2*BaseHGain.originalGain+fifthHGain/4)

theorem unrounded_coefficient_identity : unroundedCoefficient =
    TruncatedElevenClassicalCountLower.classicalCoefficient/4 + Phase20.rawPsi +
      Phase18.g18 + (2*BaseHGain.originalGain+fifthHGain/4) := by
  rw [unroundedCoefficient,Phase20.unrounded_coefficient_identity]

theorem unrounded_ordinary_P2_same_threshold (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧
      ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
        ((unroundedCoefficient-η)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
          ((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ)) ∧
        ((unroundedCoefficient-η)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
          ((Finset.filter (fun p => Nat.Prime p ∧ 0 < N-p ∧
            ArithmeticFunction.cardFactors (N-p) ≤ 2) (Finset.range (N+1))).card : ℝ)) := by
  obtain ⟨δ,hδ,hδhi,T,hT,h⟩ := same_mother_delta_payment (show 0 < 4*η by positivity)
  refine ⟨δ,hδ,hδhi,T,hT,?_⟩
  intro N hN he
  have hn := h N hN he
  have hp : (unroundedCoefficient-η)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
      ((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ) := by
    have hid : (unroundedCoefficient-η)*wuSingularSeries N*N/log N^(2 : ℕ) =
        ((limitCoefficient+4*Phase18.g18+(8*BaseHGain.originalGain+fifthHGain)-4*η)*
          wuSingularSeries N*N/log N^(2 : ℕ))/4 := by
      unfold unroundedCoefficient Phase20.unroundedCoefficient
      ring
    rw [hid]
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2 (by linarith only [hn])
  exact ⟨hp,hp⟩

end

end Wu2008DoubleSieve.JointHMotherPayment

end

section

-- Source: SignedTotalCorrelation

namespace Wu2008DoubleSieve.SignedTotalCorrelation

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open FixedCoefficientUpperEnclosure (a b s)

open FixedCoefficientHLowerEnclosure (c)

open Phase23 (alphaModel gModel modelBase CP)

open UnroundedPayments (j7Upper j8Upper j9Upper weightedJUpper)

noncomputable section

def e2 : ℝ := log 2-lowerLog 2

def e43 : ℝ := log (4/3)-lowerLog (4/3)

def e54 : ℝ := log (5/4)-lowerLog (5/4)

def d2 : ℝ := upperLog 2-lowerLog 2

def d43 : ℝ := upperLog (4/3)-lowerLog (4/3)

def d54 : ℝ := upperLog (5/4)-lowerLog (5/4)

def jTwo : ℝ := 100/9+8*SharpJBalance.ninthA

def correlationGain : ℝ := 88*d43+16*GConvexChord.C*d54+jTwo*d2

def retainedResidual : ℝ := (32-jTwo)*e2+44*e43+8*GConvexChord.C*e54

end

end Wu2008DoubleSieve.SignedTotalCorrelation

end

section

-- Source: FifthClassicalShape

namespace Wu2008DoubleSieve.FifthClassicalShape

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open SharpMassBalance

open scoped Interval

noncomputable def q : ℝ := (1/2-2*a)/a

noncomputable def f (s : ℝ) : ℝ := lowerLog (s-1)/s

noncomputable def c : ℝ := (f q-f s0)/(q-s0)

noncomputable def g (r : ℝ) : ℝ := 8*r/3-8*r^2+8*r^3-16*r^4/3

theorem parameters : 3 < s0 ∧ s0 < q ∧ q < 5 := by
  norm_num [s0,q,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta]

noncomputable def k : ℝ := c/a^2

noncomputable def ell : ℝ := lowerLog (b/a)

noncomputable def gain : ℝ := 4*k*(b*ell^2-(b-a)*ell)

noncomputable def payment : ℝ := UnroundedPayments.fifthRational+gain

end Wu2008DoubleSieve.FifthClassicalShape

end
