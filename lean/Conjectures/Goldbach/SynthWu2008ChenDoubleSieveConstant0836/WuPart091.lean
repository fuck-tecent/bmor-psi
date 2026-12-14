import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart090

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixPhase9LowH

namespace Wu2008DoubleSieve.HighSixPhase9

open Real Set MeasureTheory SingleUpperHSource SingleUpperHIntegral

noncomputable section

def shapeLeft (δ : ℝ) : ℝ := (1/2-δ)-(23/5)*truncatedSixthLowerAlpha

def shapeCoefficient (δ : ℝ) : ℝ := 16*(amplitude δ)*(25/468)/truncatedSixthLowerAlpha^2

def Cgeo : ℝ := 5000211/55203200

theorem Cgeo_pos : 0 < Cgeo := by norm_num [Cgeo]

theorem shape_geometry {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    truncatedSixthLowerAlpha ≤ shapeLeft δ ∧
    shapeLeft δ ≤ (1/2-δ)/2 ∧
    (513/5308 : ℝ) ≤ (1/2-δ)/2-shapeLeft δ := by
  dsimp [shapeLeft,truncatedSixthLowerAlpha]
  constructor
  · linarith
  constructor <;> linarith

theorem shape_argument {δ t : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (ht : t ∈ Icc (shapeLeft δ) ((1/2-δ)/2)) :
    argument δ t ∈ Icc (3 : ℝ) (23/5) := by
  constructor
  · apply (le_div_iff₀ (by norm_num [truncatedSixthLowerAlpha])).2
    dsimp [truncatedSixthLowerAlpha]
    linarith [ht.2]
  · apply (div_le_iff₀ (by norm_num [truncatedSixthLowerAlpha])).2
    dsimp [shapeLeft] at ht
    linarith [ht.1]

theorem Cgeo_identity (δ : ℝ) :
    Cgeo*amplitude δ = 2*(shapeCoefficient δ/3*(513/5308)^3) := by
  unfold Cgeo shapeCoefficient truncatedSixthLowerAlpha
  ring

end

end Wu2008DoubleSieve.HighSixPhase9

end

section

-- Source: ParentPhase9HalfWeight

namespace Wu2008DoubleSieve.ParentPhase9HalfWeight

open HighSixPhase9

noncomputable section

theorem penalty_le {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    penalty δ ≤ (100/49 : ℝ)*δ := by
  unfold penalty
  apply (div_le_iff₀ (by linarith)).2
  nlinarith only [hδ,hδhi]

end

end Wu2008DoubleSieve.ParentPhase9HalfWeight

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ClassicalLogBounds

namespace Wu2008DoubleSieve.ClassicalLogBounds

open Real Set MeasureTheory ClassicalAnalyticLeaves

open scoped Interval

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem log_tangent_lower {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    2*(b-a)/(a+b) ≤ log b-log a := by
  have hab0 : 0 < a+b := by linarith
  have hi : (∫ x in a..b, 4/(a+b)-4*x/(a+b)^2) ≤ ∫ x in a..b, 1/x := by
    apply intervalIntegral.integral_mono_on hab
    · exact (by fun_prop : Continuous (fun x : ℝ => 4/(a+b)-4*x/(a+b)^2)).intervalIntegrable a b
    · exact (continuousOn_const.div continuousOn_id (fun x hx => by
        rw [uIcc_of_le hab] at hx
        exact (ha.trans_le hx.1).ne')).intervalIntegrable
    · intro x hx
      have hx0 := ha.trans_le hx.1
      apply (le_div_iff₀ hx0).2
      have hs : 0 ≤ (2*x-(a+b))^2 := sq_nonneg _
      field_simp
      nlinarith
  have he : (∫ x in a..b, 4/(a+b)-4*x/(a+b)^2) = 2*(b-a)/(a+b) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous (fun x : ℝ => 4*x/(a+b)^2)).intervalIntegrable a b),
      intervalIntegral.integral_const, intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [he, integral_reciprocal ha hab] at hi
  exact hi

theorem lower_linear_four {s : ℝ} (hs : 4 ≤ s) :
    s/4*log 3 ≤ wuLowerCoefficient s := by
  have hf := monotoneOn_jr1965f (by norm_num : (4 : ℝ) ∈ Ioi 0)
    (show s ∈ Ioi 0 by change 0 < s; linarith) hs
  rw [jr1965f_eq_log_firstInterval (by norm_num) le_rfl] at hf
  norm_num only [show (4 : ℝ)-1=3 by norm_num] at hf
  have he : 0 < 2 * exp eulerMascheroniConstant := by positivity
  have hm := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf (by linarith : 0 ≤ s)) he.le
  change _ ≤ wuLowerCoefficient s at hm
  convert hm using 1
  field_simp

theorem upper_div_le_third {s : ℝ} (hs : 3 ≤ s) : wuUpperCoefficient s / s ≤ 1/3 := by
  have hs0 : 0 < s := by linarith
  rw [wuUpperCoefficient_div hs0.ne']
  have hf := antitoneOn_jr1965F (by norm_num : (3 : ℝ) ∈ Ioi 0) hs0 hs
  rw [jr1965F_eq_of_le_three (le_rfl : (3 : ℝ) ≤ 3)] at hf
  have hd : 0 < 2*exp eulerMascheroniConstant := by positivity
  exact (div_le_iff₀ hd).2 (by linarith)

end Wu2008DoubleSieve.ClassicalLogBounds

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ClassicalSingleBounds

namespace Wu2008DoubleSieve.ClassicalSingleBounds

open Real Set MeasureTheory ClassicalAnalyticLeaves ClassicalLogBounds SingleUpperClassicalLimit

open scoped Interval

noncomputable abbrev a : ℝ := truncatedSixthLowerAlpha

noncomputable abbrev s : ℝ := truncatedSixthLowerSigma

noncomputable def g (t : ℝ) : ℝ := wuUpperCoefficient ((1/2-t)/a)/(t*(1/2-t))

theorem g_integrable {l r : ℝ} (hl : a ≤ l) (hr : r ≤ 1/3) (hlr : l ≤ r) :
    IntervalIntegrable g volume l r := by
  have hc : Continuous (fun t : ℝ => regularKernel 0 t) :=
    regular_continuous.comp (f := fun t : ℝ => (0,t)) (by fun_prop)
  apply (hc.intervalIntegrable l r).congr
  intro t ht
  rw [uIoc_of_le hlr] at ht
  simpa [g] using regular_eq (δ := 0) (by norm_num : (0 : ℝ) ≤ 1/100)
    ⟨hl.trans ht.1.le, ht.2.trans hr⟩

theorem g_high {t : ℝ} (ht : t ∈ Icc s (1/3 : ℝ)) : g t = 1/(t*(1/2-t)) := by
  have ha := truncatedSixthLower_parameters.1
  have hd : 0 < 1/2-t := by linarith [ht.2]
  have hu : (1/2-t)/a ≤ 3 := by
    apply (div_le_iff₀ ha).2
    have ht1 : 1/2-3*a ≤ t := ht.1
    linarith
  have he : wuUpperCoefficient ((1/2-t)/a) = 1 :=
    jr1965F_normalized_initial (div_pos hd ha) hu
  simp only [g, he]

theorem high_integral_eq : (∫ t in s..(1/3 : ℝ), g t) = 2*log (6*a/s) := by
  have hp := truncatedSixthLower_parameters
  have hs0 : 0 < s := hp.1.trans (hp.2.1.trans hp.2.2.1)
  have hs3 : s ≤ 1/3 := hp.2.2.2.1.le
  have hd (t : ℝ) (ht : t ∈ uIcc s (1/3 : ℝ)) :
      HasDerivAt (fun t => 2*(log t-log (1/2-t))) (g t) t := by
    rw [uIcc_of_le hs3] at ht
    have ht0 := hs0.trans_le ht.1
    have hc : 0 < 1/2-t := by linarith [ht.2]
    rw [g_high ht]
    have h := ((hasDerivAt_log ht0.ne').sub
      (((hasDerivAt_const t (1/2 : ℝ)).sub (hasDerivAt_id t)).log hc.ne')).const_mul 2
    have hc2 : 1-t*2 ≠ 0 := by linarith
    convert h using 1 <;> first | rfl | (dsimp; field_simp [hc2]; ring)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (g_integrable (hp.2.1.le.trans hp.2.2.1.le) le_rfl hs3)
  have hid : (6*a/s) = ((1/3 : ℝ)/(1/2-1/3))*((1/2-s)/s) := by
    unfold s truncatedSixthLowerSigma
    field_simp
    ring
  have hc : (1/2-s) ≠ 0 := by norm_num [s,a,truncatedSixthLowerSigma,truncatedSixthLowerAlpha]
  have hl1 := log_div (by norm_num : (1/3 : ℝ) ≠ 0)
    (by norm_num : (1/2-1/3 : ℝ) ≠ 0)
  have hl2 := log_div hc hs0.ne'
  have hl3 := log_mul (by norm_num : (1/3 : ℝ)/(1/2-1/3) ≠ 0)
    (div_ne_zero hc hs0.ne')
  rw [← hid] at hl3
  linarith

end Wu2008DoubleSieve.ClassicalSingleBounds

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ClassicalLogFourBounds

namespace Wu2008DoubleSieve.ClassicalLogFourBounds

open Real Set MeasureTheory FourRoughClosedMass

open scoped Interval

theorem integral_log_tail {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    (∫ x in a..b, C*(log b-log x)^n/x) =
      C*(log b-log a)^(n+1)/(n+1) := by
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  have hd (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivAt (fun x => -C*(log b-log x)^(n+1)/(n+1))
        (C*(log b-log x)^n/x) x := by
    rw [uIcc_of_le hab] at hx
    have hx0 := ha.trans_le hx.1
    have h := ((((hasDerivAt_const x (log b)).sub
      (hasDerivAt_log hx0.ne')).pow (n+1)).const_mul (-C)).div_const (n+1)
    convert h using 1; (simp; field_simp)
  have hi : IntervalIntegrable (fun x => C*(log b-log x)^n/x) volume a b := by
    apply ContinuousOn.intervalIntegrable
    have hx : ∀ x ∈ uIcc a b, x ≠ 0 := by
      intro x hx; rw [uIcc_of_le hab] at hx; exact (ha.trans_le hx.1).ne'
    exact (continuousOn_const.mul ((continuousOn_const.sub
      (continuousOn_id.log hx)).pow n)).div continuousOn_id hx
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp only [sub_self, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div, zero_sub]
  ring

theorem integral_le_log_tail {f : ℝ → ℝ} {a b C : ℝ} (hf : Continuous f)
    (ha : 0 < a) (hab : a ≤ b) (n : ℕ)
    (hb : ∀ x ∈ Icc a b, f x ≤ C*(log b-log x)^n/x) :
    (∫ x in a..b, f x) ≤ C*(log b-log a)^(n+1)/(n+1) := by
  rw [← integral_log_tail ha hab n]
  apply intervalIntegral.integral_mono_on hab (hf.intervalIntegrable a b) _ hb
  apply ContinuousOn.intervalIntegrable
  have hx : ∀ x ∈ uIcc a b, x ≠ 0 := by
    intro x hx; rw [uIcc_of_le hab] at hx; exact (ha.trans_le hx.1).ne'
  exact (continuousOn_const.mul ((continuousOn_const.sub
    (continuousOn_id.log hx)).pow n)).div continuousOn_id hx

noncomputable def densityCap : ℝ := 4/(7*alpha)

noncomputable def tailLog : ℝ := log beta-log alpha

noncomputable def crossLog : ℝ := log (lam-alpha)-log beta

theorem regular_le_density {x y z t : ℝ}
    (hx : alpha ≤ x) (hy : alpha ≤ y) (hz : alpha ≤ z) (ht : alpha ≤ t) :
    regularKernel x y z t ≤ densityCap/(x*y*z*t) := by
  have ha := fixed_geometry.2.1
  have hx0 := ha.trans_le hx
  have hy0 := ha.trans_le hy
  have hz0 := ha.trans_le hz
  have ht0 := ha.trans_le ht
  have h := SecondFunctionalFourSevenths.buchstab_le_four_sevenths
    (show (7/4 : ℝ) ≤ max 2 (parameter x y z t) from
      le_trans (by norm_num) (le_max_left _ _))
  have he : regularKernel x y z t =
      LiLiuPrereqBuchstab.buchstab (max 2 (parameter x y z t))/(x*y^2*z*t) := by
    simp only [regularKernel, clip, max_eq_right hx, max_eq_right hy,
      max_eq_right hz, max_eq_right ht]
  rw [he]
  have hd : 0 < x*y^2*z*t := by positivity
  calc
    _ ≤ (4/7)/(x*y^2*z*t) := div_le_div_of_nonneg_right h hd.le
    _ = ((4/7)/y)/(x*y*z*t) := by field_simp
    _ ≤ ((4/7)/alpha)/(x*y*z*t) := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) ha hy) (by positivity)
    _ = _ := by unfold densityCap; ring

theorem inner10_upper {x y z : ℝ} (hx : alpha ≤ x) (hy : alpha ≤ y)
    (hz : alpha ≤ z) (hzb : z ≤ beta) :
    regularInner10 x y z ≤ densityCap/(x*y*z)*(log beta-log z) := by
  have h := integral_le_log_tail
    (C := densityCap/(x*y*z)) (f := fun t => regularKernel x y z t)
    (regularKernel_continuous.comp (f := fun t : ℝ => (x,y,z,t)) (by fun_prop))
    (fixed_geometry.2.1.trans_le hz) hzb 0 (fun t ht => by
      simpa only [pow_zero, mul_one, div_div] using
        regular_le_density hx hy hz (hz.trans ht.1))
  simpa [regularInner10] using h

theorem middle10_upper {x y : ℝ} (hx : alpha ≤ x) (hy : alpha ≤ y) (hyb : y ≤ beta) :
    regularMiddle10 x y ≤ densityCap/(2*x*y)*(log beta-log y)^2 := by
  have h := integral_le_log_tail
    (C := densityCap/(x*y)) (f := fun z => regularInner10 x y z)
    (regularInner10_continuous.comp (f := fun z : ℝ => (x,y,z)) (by fun_prop))
    (fixed_geometry.2.1.trans_le hy) hyb 1 (fun z hz => by
      have hh := inner10_upper hx hy (hy.trans hz.1) hz.2
      convert hh using 1
      ring)
  change regularMiddle10 x y ≤ _ at h
  convert h using 1
  ring

theorem outer10_upper {x : ℝ} (hx : alpha ≤ x) (hxb : x ≤ beta) :
    regularOuter10 x ≤ densityCap/(6*x)*(log beta-log x)^3 := by
  have h := integral_le_log_tail
    (C := densityCap/(2*x)) (f := fun y => regularMiddle10 x y)
    (regularMiddle10_continuous.comp (f := fun y : ℝ => (x,y)) (by fun_prop))
    (fixed_geometry.2.1.trans_le hx) hxb 2 (fun y hy => by
      have hh := middle10_upper hx (hx.trans hy.1) hy.2
      convert hh using 1
      ring)
  change regularOuter10 x ≤ _ at h
  convert h using 1
  ring

theorem I10_log_upper : I10 ≤ densityCap/24*tailLog^4 := by
  rw [I10_eq_regular]
  have h := integral_le_log_tail (C := densityCap/6) regularOuter10_continuous fixed_geometry.2.1
    fixed_geometry.2.2.1 3 (fun x hx => by
      have hh := outer10_upper hx.1 hx.2
      convert hh using 1
      ring)
  convert h using 1
  unfold tailLog
  ring

theorem inner11_upper {x y z : ℝ} (hx : alpha ≤ x) (hy : alpha ≤ y)
    (hz : alpha ≤ z) (hzb : z ≤ beta) :
    regularInner11 x y z ≤ densityCap*crossLog/(x*y*z) := by
  have ha := fixed_geometry.2.1
  have hb : 0 < beta := ha.trans_le fixed_geometry.2.2.1
  have horder : beta ≤ lam-z := by linarith [fixed_geometry.2.2.2.2.2.2.1]
  have h := integral_le_log_tail
    (C := densityCap/(x*y*z)) (f := fun t => regularKernel x y z t)
    (regularKernel_continuous.comp (f := fun t : ℝ => (x,y,z,t)) (by fun_prop))
    hb horder 0 (fun t ht => by
      simpa only [pow_zero, mul_one, div_div] using
        regular_le_density hx hy hz (fixed_geometry.2.2.1.trans ht.1))
  change regularInner11 x y z ≤ _ at h
  norm_num only [Nat.cast_zero, zero_add, pow_one, div_one] at h
  have hl : log (lam-z) ≤ log (lam-alpha) :=
    log_le_log (hb.trans_le horder) (by linarith)
  have hd : 0 ≤ densityCap/(x*y*z) := by
    have hx0 := ha.trans_le hx
    have hy0 := ha.trans_le hy
    have hz0 := ha.trans_le hz
    unfold densityCap
    positivity
  unfold crossLog
  calc
    _ ≤ densityCap/(x*y*z)*(log (lam-z)-log beta) := h
    _ ≤ densityCap/(x*y*z)*(log (lam-alpha)-log beta) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hl _) hd
    _ = _ := by ring

theorem middle11_upper {x y : ℝ} (hx : alpha ≤ x) (hy : alpha ≤ y) (hyb : y ≤ beta) :
    regularMiddle11 x y ≤ densityCap*crossLog/(x*y)*(log beta-log y) := by
  have h := integral_le_log_tail
    (C := densityCap*crossLog/(x*y)) (f := fun z => regularInner11 x y z)
    (regularInner11_continuous.comp (f := fun z : ℝ => (x,y,z)) (by fun_prop))
    (fixed_geometry.2.1.trans_le hy) hyb 0 (fun z hz => by
      have hh := inner11_upper hx hy (hy.trans hz.1) hz.2
      convert hh using 1
      ring)
  simpa [regularMiddle11] using h

theorem outer11_upper {x : ℝ} (hx : alpha ≤ x) (hxb : x ≤ beta) :
    regularOuter11 x ≤ densityCap*crossLog/(2*x)*(log beta-log x)^2 := by
  have h := integral_le_log_tail
    (C := densityCap*crossLog/x) (f := fun y => regularMiddle11 x y)
    (regularMiddle11_continuous.comp (f := fun y : ℝ => (x,y)) (by fun_prop))
    (fixed_geometry.2.1.trans_le hx) hxb 1 (fun y hy => by
      have hh := middle11_upper hx (hx.trans hy.1) hy.2
      convert hh using 1
      ring)
  change regularOuter11 x ≤ _ at h
  convert h using 1
  ring

theorem I11_log_upper : I11 ≤ densityCap*crossLog/6*tailLog^3 := by
  rw [I11_eq_regular]
  have h := integral_le_log_tail (C := densityCap*crossLog/2) regularOuter11_continuous fixed_geometry.2.1
    fixed_geometry.2.2.1 2 (fun x hx => by
      have hh := outer11_upper hx.1 hx.2
      convert hh using 1
      ring)
  convert h using 1
  unfold tailLog
  ring

theorem log_caps : 0 ≤ tailLog ∧ tailLog ≤ 1/2 ∧ 0 ≤ crossLog ∧ crossLog ≤ 1 := by
  have ha := fixed_geometry.2.1
  have hab := fixed_geometry.2.2.1
  have hb := ha.trans_le hab
  have hbc : beta ≤ lam-alpha := by
    norm_num [alpha,beta,lam,truncatedSixthLowerAlpha,truncatedSixthLowerBeta,truncatedSixthLowerLambda]
  have hl := SecondFunctionalFourSevenths.log_chord_bound ha hab
  have hu := SecondFunctionalFourSevenths.log_chord_bound hb hbc
  rw [log_div hb.ne' ha.ne'] at hl
  rw [log_div (hb.trans_le hbc).ne' hb.ne'] at hu
  have hl0 := log_le_log ha hab
  have hu0 := log_le_log hb hbc
  change log beta-log alpha ≤ _ at hl
  change log (lam-alpha)-log beta ≤ _ at hu
  change 0 ≤ log beta-log alpha ∧ log beta-log alpha ≤ 1/2 ∧
    0 ≤ log (lam-alpha)-log beta ∧ log (lam-alpha)-log beta ≤ 1
  norm_num [alpha,beta,lam,truncatedSixthLowerAlpha,truncatedSixthLowerBeta,truncatedSixthLowerLambda] at hl hu
  refine ⟨sub_nonneg.mpr hl0, ?_, sub_nonneg.mpr hu0, ?_⟩ <;>
    norm_num [alpha,beta,lam,truncatedSixthLowerAlpha,truncatedSixthLowerBeta,truncatedSixthLowerLambda] <;>
    linarith

end Wu2008DoubleSieve.ClassicalLogFourBounds

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ClassicalPositiveBounds

namespace Wu2008DoubleSieve.ClassicalPositiveBounds

open Real Set MeasureTheory ClassicalAnalyticLeaves ClassicalLogBounds

open scoped Interval

noncomputable abbrev a : ℝ := truncatedSixthLowerAlpha

noncomputable abbrev b : ℝ := truncatedSixthLowerBeta

noncomputable abbrev s : ℝ := truncatedSixthLowerSigma

theorem denominator_box {x y X Y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ X) (hy : y ≤ Y) (hgate : X+2*Y ≤ 1/2) (hxy : X ≤ Y) :
    x*y*(1/2-x-y) ≤ X*Y*(1/2-X-Y) := by
  have h1 : 0 ≤ (X-x)*y*(1/2-X-x-y) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) hy0) (by linarith)
  have h2 : 0 ≤ X*(Y-y)*(1/2-X-Y-y) :=
    mul_nonneg (mul_nonneg (hx0.trans hx) (sub_nonneg.mpr hy)) (by linarith)
  nlinarith

theorem fifth_regular_eq {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
    fifthPairRegular 0 (x,y) =
      wuLowerCoefficient (truncatedSixthLowerS 0 x y)/(x*y*(1/2-x-y)) := by
  have hv : (x,y) ∈ fifthPairRegion := ⟨hx,hxy,hy⟩
  have h := fifthPair_kernel_original (by norm_num : (0 : ℝ) ≤ 0) (by norm_num) hv
  rw [fifthPair_kernel_regular (by norm_num) (by norm_num), indicator_of_mem hv] at h
  simpa [truncatedSixthLowerC] using h

theorem sixth_regular_nonneg {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc b s) :
    0 ≤ truncatedSixthZeroDeltaRegular 0 (x,y) := by
  rw [truncatedSixthZeroDelta_regular_eq (by norm_num) hx hy]
  split_ifs with hr
  · have hb := truncatedSixthLower_region_bounds (by norm_num : (0 : ℝ) ≤ 0) hr
    apply div_nonneg (lower_nonneg (by linarith [hb.2.2.2.1]))
    exact (mul_pos (mul_pos hb.1 hb.2.1)
      ((mul_pos (by norm_num : (0 : ℝ) < 2) truncatedSixthLower_parameters.1).trans_le hb.2.2.1)).le
  · exact le_rfl

end Wu2008DoubleSieve.ClassicalPositiveBounds

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SharpLogRecurrence

namespace Wu2008DoubleSieve.SharpLogRecurrence

open Real Set MeasureTheory ClassicalAnalyticLeaves

open scoped Interval

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

noncomputable def lowerLog (t : ℝ) : ℝ :=
  2*((t-1)/(t+1)) + 2*((t-1)/(t+1))^3/3

noncomputable def upperLog (t : ℝ) : ℝ :=
  (t-1)*(t^2+10*t+1)/(6*t*(t+1))

theorem lower_gap_derivative {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (fun t => log t-lowerLog t) ((t-1)^4/(t*(t+1)^4)) t := by
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t+1 ≠ 0 := by linarith
  have hq := ((hasDerivAt_id t).sub_const 1).div ((hasDerivAt_id t).add_const 1) ht1
  have h := (hasDerivAt_log ht0).sub ((hq.const_mul 2).add ((hq.pow 3).const_mul 2 |>.div_const 3))
  convert h using 1 <;> first | rfl | (dsimp; field_simp; ring)

theorem upper_gap_derivative {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (fun t => upperLog t-log t) ((t-1)^4/(6*t^2*(t+1)^2)) t := by
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t+1 ≠ 0 := by linarith
  have hd : 6*t*(t+1) ≠ 0 := by positivity
  have hn := ((hasDerivAt_id t).sub_const 1).mul
    ((((hasDerivAt_id t).pow 2).add ((hasDerivAt_id t).const_mul 10)).add_const 1)
  have hh := ((hasDerivAt_id t).const_mul 6).mul ((hasDerivAt_id t).add_const 1)
  have h := (hn.div hh hd).sub (hasDerivAt_log ht0)
  convert h using 1 <;> first | rfl | (dsimp; field_simp; ring)

theorem anchored_nonnegative {f d : ℝ → ℝ} (hd : ∀ t, 1 ≤ t → HasDerivAt f (d t) t)
    (hn : ∀ t, 1 ≤ t → 0 ≤ d t) {t : ℝ} (ht : 1 ≤ t) : f 1 ≤ f t := by
  have hm : MonotoneOn f (Ici 1) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hn x (interior_subset hx))
  exact hm (by simp) ht ht

theorem log_lower {t : ℝ} (ht : 1 ≤ t) : lowerLog t ≤ log t := by
  have h := anchored_nonnegative (fun x hx => lower_gap_derivative hx)
    (fun x hx => div_nonneg (pow_nonneg (by linarith) _) (by positivity)) ht
  norm_num [lowerLog] at h
  exact h

theorem log_upper {t : ℝ} (ht : 1 ≤ t) : log t ≤ upperLog t := by
  have h := anchored_nonnegative (fun x hx => upper_gap_derivative hx)
    (fun x hx => div_nonneg (pow_nonneg (by linarith) _) (by positivity)) ht
  norm_num [upperLog] at h
  exact h

theorem log_two_bounds : (56/81 : ℝ) ≤ log 2 ∧ log 2 ≤ 25/36 := by
  have hl := log_lower (by norm_num : (1 : ℝ) ≤ 2)
  have hu := log_upper (by norm_num : (1 : ℝ) ≤ 2)
  norm_num [lowerLog,upperLog] at hl hu
  exact ⟨hl,hu⟩

theorem log_three_bounds : (11104/10125 : ℝ) ≤ log 3 ∧ log 3 ≤ 11/10 := by
  have hl := log_lower (by norm_num : (1 : ℝ) ≤ 3/2)
  have hu := log_upper (by norm_num : (1 : ℝ) ≤ 3/2)
  have he : log (3 : ℝ) = log 2+log (3/2 : ℝ) := by
    rw [← log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3/2 : ℝ) ≠ 0)]
    norm_num
  obtain ⟨h2l,h2u⟩ := log_two_bounds
  norm_num [lowerLog,upperLog] at hl hu
  constructor <;> linarith

noncomputable def upperPrimitive (v : ℝ) : ℝ :=
  (v-1)/6-log (v-1)/6+4*log v/3+8/(3*v)

theorem upperPrimitive_derivative {v : ℝ} (hv : 2 ≤ v) :
    HasDerivAt upperPrimitive (upperLog (v-1)/v) v := by
  have hv0 : v ≠ 0 := by linarith
  have hv1 : v-1 ≠ 0 := by linarith
  have hh := ((((hasDerivAt_id v).sub_const 1).div_const 6).sub
    ((((hasDerivAt_id v).sub_const 1).log hv1).div_const 6)).add
    ((hasDerivAt_log hv0).const_mul 4 |>.div_const 3)
  have h := hh.add ((hasDerivAt_const v (8 : ℝ)).div ((hasDerivAt_id v).const_mul 3)
    (mul_ne_zero (by norm_num) hv0))
  convert h using 1 <;> first | rfl | (dsimp [upperLog]; field_simp [hv0,hv1]; ring)

theorem upperLog_div_intervalIntegrable {b : ℝ} (hb : 2 ≤ b) :
    IntervalIntegrable (fun v : ℝ => upperLog (v - 1) / v) volume 2 b := by
  have hv : ContinuousOn (fun v : ℝ => v - 1) (uIcc 2 (b)) :=
    continuousOn_id.sub (continuousOn_const (c := (1 : ℝ)))
  have hadd : ContinuousOn (fun v : ℝ => (v - 1) + 1) (uIcc 2 (b)) :=
    hv.add (continuousOn_const (c := (1 : ℝ)))
  have hsub : ContinuousOn (fun v : ℝ => (v - 1) - 1) (uIcc 2 (b)) :=
    hv.sub (continuousOn_const (c := (1 : ℝ)))
  have hpoly : ContinuousOn (fun v : ℝ => (v - 1)^2 + 10*(v - 1) + 1) (uIcc 2 (b)) :=
    ((hv.pow 2).add ((continuousOn_const (c := (10 : ℝ))).mul hv)).add
      (continuousOn_const (c := (1 : ℝ)))
  have hden : ContinuousOn (fun v : ℝ => 6*(v - 1)*((v - 1) + 1)) (uIcc 2 (b)) :=
    ((continuousOn_const (c := (6 : ℝ))).mul hv).mul hadd
  have hv₂ (v : ℝ) (h : v ∈ uIcc (2 : ℝ) (b)) : 2 ≤ v :=
    (uIcc_of_le hb ▸ h).1
  have hne (v : ℝ) (h : v ∈ uIcc (2 : ℝ) (b)) :
      6*(v - 1)*((v - 1) + 1) ≠ 0 := by
    have h₂ := hv₂ v h
    have h₀ : 0 < v - 1 := by linarith
    positivity
  have hc : ContinuousOn (fun v : ℝ => upperLog (v - 1)) (uIcc 2 (b)) :=
    (hsub.mul hpoly).div hden hne
  exact (hc.div continuousOn_id (fun v h => ((by norm_num : (0 : ℝ) < 2).trans_le (hv₂ v h)).ne')).intervalIntegrable

theorem upper_recurrence_bound {j : ℝ} (hj : 3 ≤ j) (hj5 : j ≤ 5) :
    wuUpperCoefficient j ≤ 1+upperPrimitive (j-1)-upperPrimitive 2 := by
  have hrec := wuUpperCoefficient_sub_eq_integral (by norm_num : (2 : ℝ) ≤ 3) hj
  have hinit : wuUpperCoefficient 3 = 1 := jr1965F_normalized_initial (by norm_num) le_rfl
  have horder : 2 ≤ j-1 := by linarith
  have hi := upperLog_div_intervalIntegrable horder
  have hle := intervalIntegral.integral_mono_on horder
    (wuLowerCoefficient_div_intervalIntegrable (by norm_num) horder) hi (fun v hv => by
      have he : wuLowerCoefficient v = log (v-1) :=
        jr1965f_normalized_firstInterval hv.1 (by linarith [hv.2])
      rw [he]
      exact div_le_div_of_nonneg_right (log_upper (by linarith [hv.1])) (by linarith [hv.1]))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v hv => upperPrimitive_derivative (by rw [uIcc_of_le horder] at hv; exact hv.1)) hi
  rw [he] at hle
  norm_num only [show (3 : ℝ)-1=2 by norm_num, hinit] at hrec
  linarith

theorem upper_four : wuUpperCoefficient 4 ≤ 13/18+4*log 3/3-3*log 2/2 := by
  have h := upper_recurrence_bound (by norm_num : (3 : ℝ) ≤ 4) (by norm_num)
  norm_num [upperPrimitive] at h
  linarith

theorem upper_five : wuUpperCoefficient 5 ≤ 2/3+4*log 2/3-log 3/6 := by
  have h := upper_recurrence_bound (by norm_num : (3 : ℝ) ≤ 5) le_rfl
  have he : log (4 : ℝ) = 2*log 2 := by
    have hh := log_pow (2 : ℝ) 2
    norm_num at hh
    exact hh
  norm_num [upperPrimitive,he] at h
  linarith

theorem upper_four_div : wuUpperCoefficient 4/4 ≤ 311/1080 := by
  have h := upper_four
  obtain ⟨h2l,_⟩ := log_two_bounds
  obtain ⟨_,h3u⟩ := log_three_bounds
  linarith

theorem upper_five_div : wuUpperCoefficient 5/5 ≤ 42823/151875 := by
  have h := upper_five
  obtain ⟨_,h2u⟩ := log_two_bounds
  obtain ⟨h3l,_⟩ := log_three_bounds
  linarith

end Wu2008DoubleSieve.SharpLogRecurrence

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SharpSingleBalance

namespace Wu2008DoubleSieve.SharpSingleBalance

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open scoped Interval

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

noncomputable abbrev a : ℝ := truncatedSixthLowerAlpha

noncomputable abbrev s : ℝ := truncatedSixthLowerSigma

noncomputable def c (j : ℝ) : ℝ := 1/2-j*a

theorem upper_ratio_antitone {j u : ℝ} (hj : 0 < j) (hju : j ≤ u) :
    wuUpperCoefficient u/u ≤ wuUpperCoefficient j/j := by
  have hu := hj.trans_le hju
  rw [wuUpperCoefficient_div hu.ne',wuUpperCoefficient_div hj.ne']
  exact div_le_div_of_nonneg_right (antitoneOn_jr1965F hj hu hju) (by positivity)

theorem g_endpoint {j t : ℝ} (hj : 0 < j) (ht : a ≤ t) (htj : t ≤ c j) :
    ClassicalSingleBounds.g t ≤ (wuUpperCoefficient j/j)/a*(1/t) := by
  have ha := truncatedSixthLower_parameters.1
  have ht0 := ha.trans_le ht
  have hju : j ≤ (1/2-t)/a := (le_div_iff₀ ha).2 (by dsimp [c] at htj; linarith)
  have h := div_le_div_of_nonneg_right (upper_ratio_antitone hj hju) (mul_pos ha ht0).le
  calc
    ClassicalSingleBounds.g t = (wuUpperCoefficient ((1/2-t)/a)/((1/2-t)/a))/(a*t) := by
      unfold ClassicalSingleBounds.g
      field_simp
    _ ≤ (wuUpperCoefficient j/j)/(a*t) := h
    _ = _ := by ring

theorem g_segment {j l r : ℝ} (hj : 0 < j) (hl : a ≤ l) (hr : r ≤ c j)
    (hr3 : r ≤ 1/3) (hlr : l ≤ r) :
    (∫ t in l..r, ClassicalSingleBounds.g t) ≤
      (wuUpperCoefficient j/j)/a*(log r-log l) := by
  have hl0 := truncatedSixthLower_parameters.1.trans_le hl
  have hi : IntervalIntegrable (fun t => (wuUpperCoefficient j/j)/a*(1/t)) volume l r := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.mul (continuousOn_const.div continuousOn_id (fun t ht => by
      rw [uIcc_of_le hlr] at ht; exact (hl0.trans_le ht.1).ne'))
  have h := intervalIntegral.integral_mono_on hlr
    (ClassicalSingleBounds.g_integrable hl hr3 hlr) hi
    (fun t ht => g_endpoint hj (hl.trans ht.1) (ht.2.trans hr))
  rw [intervalIntegral.integral_const_mul,integral_reciprocal hl0 hlr] at h
  exact h

theorem upper_quadratic {u : ℝ} (hu : 3 ≤ u) (hu4 : u ≤ 4) :
    1+(u-3)^2/9 ≤ wuUpperCoefficient u := by
  have hr := wuUpperCoefficient_sub_eq_integral (by norm_num : (2 : ℝ) ≤ 3) hu
  have he : wuUpperCoefficient 3 = 1 := jr1965F_normalized_initial (by norm_num) le_rfl
  have hab : 2 ≤ u-1 := by linarith
  have hpoint (v : ℝ) (hv : v ∈ Icc 2 (u-1)) :
      2*(v-2)/9 ≤ wuLowerCoefficient v/v := by
    have hv0 : 0 < v := by linarith [hv.1]
    have hv3 : v ≤ 3 := by linarith [hv.2]
    have hlog := ClassicalLogBounds.log_tangent_lower (a := (1 : ℝ))
      (b := v-1) (by norm_num) (by linarith [hv.1])
    have heq : wuLowerCoefficient v = log (v-1) :=
      jr1965f_normalized_firstInterval hv.1 (by linarith)
    rw [heq]
    norm_num only [log_one,sub_zero] at hlog
    have hh : 2*(v-2)/v ≤ log (v-1) := by convert hlog using 1; ring
    apply (le_div_iff₀ hv0).2
    apply le_trans _ hh
    apply (le_div_iff₀ hv0).2
    have hm := mul_nonneg (by linarith [hv.1] : 0 ≤ v-2)
      (show 0 ≤ 9-v^2 by nlinarith)
    nlinarith
  have hi := intervalIntegral.integral_mono_on hab
    ((by fun_prop : Continuous (fun v : ℝ => 2*(v-2)/9)).intervalIntegrable 2 (u-1))
    (wuLowerCoefficient_div_intervalIntegrable (by norm_num) hab) hpoint
  have hd (v : ℝ) (_hv : v ∈ uIcc 2 (u-1)) :
      HasDerivAt (fun v : ℝ => (v-2)^2/9) (2*(v-2)/9) v := by
    convert (((hasDerivAt_id v).sub_const 2).pow 2).div_const 9 using 1 <;> first | rfl | (dsimp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun v : ℝ => 2*(v-2)/9)).intervalIntegrable 2 (u-1))] at hi
  norm_num only [show (3 : ℝ)-1=2 by norm_num,he] at hr
  norm_num at hi
  nlinarith

theorem lower_five_surplus : 2*log 2+1/108 ≤ wuLowerCoefficient 5 := by
  have hr := wuLowerCoefficient_sub_eq_integral (by norm_num : (2 : ℝ) ≤ 4)
    (by norm_num : (4 : ℝ) ≤ 5)
  have he : wuLowerCoefficient 4 = log 3 := by
    simpa only [wuLowerCoefficient,show (4 : ℝ)-1=3 by norm_num] using
      (jr1965f_normalized_firstInterval (s := 4) (by norm_num) le_rfl)
  have hi1 : IntervalIntegrable (fun v : ℝ => 1/v+(v-3)^2/36) volume 3 4 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.add
    · exact continuousOn_const.div continuousOn_id (fun v hv => by
        rw [uIcc_of_le (by norm_num : (3 : ℝ) ≤ 4)] at hv; linarith [hv.1])
    · exact ((continuousOn_id.sub (continuousOn_const (c := (3 : ℝ)))).pow 2).div_const 36
  have hpoint (v : ℝ) (hv : v ∈ Icc (3 : ℝ) 4) :
      1/v+(v-3)^2/36 ≤ wuUpperCoefficient v/v := by
    have hv0 : 0 < v := by linarith [hv.1]
    apply (le_div_iff₀ hv0).2
    have hh := upper_quadratic hv.1 hv.2
    have hm := mul_nonneg (sq_nonneg (v-3)) (show 0 ≤ 4-v by linarith [hv.2])
    have hcancel : (1/v)*v = 1 := by field_simp
    nlinarith
  have hi := intervalIntegral.integral_mono_on (by norm_num : (3 : ℝ) ≤ 4) hi1
    (wuUpperCoefficient_div_intervalIntegrable (by norm_num) (by norm_num)) hpoint
  have hd (v : ℝ) (hv : v ∈ uIcc (3 : ℝ) 4) :
      HasDerivAt (fun v : ℝ => log v+(v-3)^3/108) (1/v+(v-3)^2/36) v := by
    rw [uIcc_of_le (by norm_num : (3 : ℝ) ≤ 4)] at hv
    have h := (hasDerivAt_log (by linarith [hv.1] : v ≠ 0)).add
      ((((hasDerivAt_id v).sub_const 3).pow 3).div_const 108)
    convert h using 1 <;> first | rfl | (simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi1] at hi
  have h4 : log (4 : ℝ) = 2*log 2 := by
    have hh := log_pow (2 : ℝ) 2; norm_num at hh; exact hh
  norm_num [h4] at hi
  norm_num only [show (4 : ℝ)-1=3 by norm_num,show (5 : ℝ)-1=4 by norm_num,he] at hr
  linarith

theorem lower_ratio_transport {j u : ℝ} (hj : 0 < j) (hju : j ≤ u) :
    (u/j)*wuLowerCoefficient j ≤ wuLowerCoefficient u := by
  have hu := hj.trans_le hju
  have hf := monotoneOn_jr1965f hj hu hju
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hf hu.le)
    (by positivity : (0 : ℝ) ≤ 2*exp eulerMascheroniConstant)
  change _ ≤ wuLowerCoefficient u at hh
  convert hh using 1
  dsimp [wuLowerCoefficient]
  field_simp

theorem base_sharp_lower :
    (54035471/1012500 : ℝ) ≤
      24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha))+
      8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) := by
  have h1 := lower_ratio_transport (j := 5) (u := 1/(2*truncatedSixthLowerAlpha))
    (by norm_num) (by norm_num [truncatedSixthLowerAlpha])
  have h2 := ClassicalLogBounds.lower_linear_four (s := 1/(2*truncatedSixthLowerBeta))
    (by norm_num [truncatedSixthLowerBeta])
  have h5 := lower_five_surplus
  obtain ⟨hl2,_⟩ := log_two_bounds
  obtain ⟨hl3,_⟩ := log_three_bounds
  norm_num [truncatedSixthLowerAlpha,truncatedSixthLowerBeta] at h1 h2 ⊢
  linarith

end Wu2008DoubleSieve.SharpSingleBalance

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SharpJBalance

namespace Wu2008DoubleSieve.SharpJBalance

open Real Set MeasureTheory SharpLogRecurrence

open scoped Interval

noncomputable def packet (A E B C D d e t : ℝ) : ℝ :=
  A/t+E/t^2+B/(1-t)+C/(1-t)^2+D/(d-e*t)

theorem packet_integrable {A E B C D d e l r : ℝ} (hl : 0 < l) (hlr : l ≤ r)
    (hr : r < 1) (he : 0 ≤ e) (hd : 0 < d-e*r) :
    IntervalIntegrable (packet A E B C D d e) volume l r := by
  have hn (t : ℝ) (ht : t ∈ uIcc l r) : t ≠ 0 ∧ 1-t ≠ 0 ∧ d-e*t ≠ 0 := by
    rw [uIcc_of_le hlr] at ht
    have hm := mul_le_mul_of_nonneg_left ht.2 he
    exact ⟨(hl.trans_le ht.1).ne', by linarith [ht.2], by linarith⟩
  apply ContinuousOn.intervalIntegrable
  unfold packet
  exact ((((continuousOn_const.div continuousOn_id (fun t ht => (hn t ht).1)).add
    (continuousOn_const.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero _ (hn t ht).1))).add
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun t ht => (hn t ht).2.1))).add
    (continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
      (fun t ht => pow_ne_zero _ (hn t ht).2.1))).add
    (continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      (fun t ht => (hn t ht).2.2))

theorem packet_integral {A E B C D d e l r : ℝ} (hl : 0 < l) (hlr : l ≤ r)
    (hr : r < 1) (he : 0 < e) (hd : 0 < d-e*r) :
    (∫ t in l..r, packet A E B C D d e t) =
      A*log (r/l)+E*(1/l-1/r)+B*log ((1-l)/(1-r))+
      C*(1/(1-r)-1/(1-l))+(D/e)*log ((d-e*l)/(d-e*r)) := by
  have hd0 (t : ℝ) (ht : t ∈ uIcc l r) : t ≠ 0 ∧ 1-t ≠ 0 ∧ d-e*t ≠ 0 := by
    rw [uIcc_of_le hlr] at ht
    have hm := mul_le_mul_of_nonneg_left ht.2 he.le
    exact ⟨(hl.trans_le ht.1).ne', by linarith [ht.2], by linarith⟩
  have hder (t : ℝ) (ht : t ∈ uIcc l r) :
      HasDerivAt (fun t => A*log t-E/t-B*log (1-t)+C/(1-t)-(D/e)*log (d-e*t))
        (packet A E B C D d e t) t := by
    obtain ⟨ht0,ht1,htd⟩ := hd0 t ht
    have h := (((((hasDerivAt_log ht0).const_mul A).sub
      ((hasDerivAt_const t E).div (hasDerivAt_id t) ht0)).sub
      ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log ht1).const_mul B)).add
      ((hasDerivAt_const t C).div ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)) ht1)).sub
      ((((hasDerivAt_const t d).sub ((hasDerivAt_id t).const_mul e)).log htd).const_mul (D/e))
    convert h using 1 <;> first | rfl | (dsimp [packet]; field_simp [ht0,ht1,htd,he.ne']; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (packet_integrable hl hlr hr he.le hd)]
  have hl1 : 1-l ≠ 0 := by linarith
  have hr1 : 1-r ≠ 0 := by linarith
  have hld : d-e*l ≠ 0 := by
    have hm := mul_le_mul_of_nonneg_left hlr he.le; linarith
  rw [log_div (hl.trans_le hlr).ne' hl.ne',log_div hl1 hr1,log_div hld hd.ne']
  ring

noncomputable abbrev a : ℝ := SeventhEighth.alpha

noncomputable abbrev s : ℝ := SeventhEighth.sigma

noncomputable abbrev b : ℝ := ninthProfileK2

noncomputable def ninthA : ℝ := (1-2*s)*((1-s)^2+10*s*(1-s)+s^2)/(6*s*(1-s))

noncomputable def ninthD : ℝ := -1/(6*(1-s))

noncomputable def ninthB : ℝ := ninthA-ninthD-1/(6*s)

noncomputable def ninthC : ℝ := -8*s/3

theorem log_split_two {x : ℝ} (hx : 0 < x) :
    log x = log 2+log (x/2) := by
  rw [← log_mul (by norm_num : (2 : ℝ) ≠ 0) (div_pos hx (by norm_num)).ne']
  congr 1; ring

theorem log_split_four {x : ℝ} (hx : 0 < x) :
    log x = 2*log 2+log (x/4) := by
  rw [log_split_two hx,log_split_two (div_pos hx (by norm_num))]
  have he : x/2/2=x/4 := by ring
  rw [he]; ring

end Wu2008DoubleSieve.SharpJBalance

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SharpMassBalance

namespace Wu2008DoubleSieve.SharpMassBalance

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence SharpSingleBalance

open scoped Interval

noncomputable abbrev a : ℝ := truncatedSixthLowerAlpha

noncomputable abbrev b : ℝ := truncatedSixthLowerBeta

noncomputable abbrev s : ℝ := truncatedSixthLowerSigma

noncomputable def lam : ℝ := 1/2-2*a

noncomputable def m : ℝ := lam-b

noncomputable def s0 : ℝ := (1/2-2*b)/a

noncomputable def fifthDensity : ℝ := lowerLog (s0-1)/(a*s0)

theorem reciprocal_square_tangent {z : ℝ} (hz : 0 < z) : 64*(3/4-2*z) ≤ 1/z^2 := by
  apply (le_div_iff₀ (pow_pos hz 2)).2
  have h := mul_nonneg (sq_nonneg (4*z-1)) (show 0 ≤ 8*z+1 by linarith)
  nlinarith

noncomputable def polynomialKernel (x y : ℝ) : ℝ :=
  128*(lam-x-y)*(2*x+2*y-1/4)/(x*y)

end Wu2008DoubleSieve.SharpMassBalance

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.PositiveSixthFTC

namespace Wu2008DoubleSieve.PositiveSixthFTC

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence SharpMassBalance

open scoped Interval

noncomputable def innerPrimitive (x y : ℝ) : ℝ :=
  128*(-2*x*log y-y^2/x-4*y+(2*lam+1/4)*(y/x+log y)-lam*log y/(4*x))

noncomputable def logY : ℝ := log m-log b

noncomputable def outerPrimitive (x : ℝ) : ℝ :=
  128*(-x^2*logY-(m^2-b^2)*log x-4*(m-b)*x+
    (2*lam+1/4)*(logY*x+(m-b)*log x)-lam*logY*log x/4)

theorem geometry : 0 < a ∧ a ≤ b ∧ 0 < b ∧ b ≤ m ∧ m ≤ s := by
  norm_num [a,b,m,lam,s,truncatedSixthLowerAlpha,truncatedSixthLowerBeta,truncatedSixthLowerSigma]

end Wu2008DoubleSieve.PositiveSixthFTC

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.VariableUpperEnvelope

namespace Wu2008DoubleSieve.VariableUpperEnvelope

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open scoped Interval

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

noncomputable def cubic (u : ℝ) : ℝ := 1+(u-3)^2/4-(u-3)^3/12

theorem log_chord_upper {z : ℝ} (hz : 0 ≤ z) :
    log (1+z) ≤ z*(2+z)/(2*(1+z)) := by
  have h := SecondFunctionalFourSevenths.log_chord_bound
    (a := (1 : ℝ)) (b := 1+z) (by norm_num) (by linarith)
  norm_num only [log_one, sub_zero] at h
  calc
    log (1+z) = log ((1+z)/1) := by rw [div_one]
    _ ≤ (1+z-1)*(1+1/(1+z))/2 := h
    _ = z*(2+z)/(2*(1+z)) := by field_simp; ring

theorem recurrence_density_upper {v : ℝ} (hv : 2 ≤ v) (hv3 : v ≤ 3) :
    wuLowerCoefficient v/v ≤ (v-2)/2-(v-2)^2/4 := by
  have hv0 : 0 < v := by linarith
  have hv1 : 0 < v-1 := by linarith
  have hl := log_chord_upper (z := v-2) (by linarith)
  have he : wuLowerCoefficient v = log (v-1) :=
    jr1965f_normalized_firstInterval hv (by linarith)
  rw [he]
  have hr : 1+(v-2) = v-1 := by ring
  rw [hr] at hl
  apply (div_le_iff₀ hv0).2
  apply hl.trans
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hv1)).2
  have hp := mul_nonneg (sq_nonneg (v-2)) (show 0 ≤ 3-v by linarith)
  nlinarith [mul_nonneg hv0.le hp]

theorem upper_cubic {u : ℝ} (hu : 3 ≤ u) (hu4 : u ≤ 4) :
    wuUpperCoefficient u ≤ cubic u := by
  have hr := wuUpperCoefficient_sub_eq_integral (by norm_num : (2 : ℝ) ≤ 3) hu
  have he : wuUpperCoefficient 3 = 1 := jr1965F_normalized_initial (by norm_num) le_rfl
  have hab : 2 ≤ u-1 := by linarith
  have hc : Continuous (fun v : ℝ => (v-2)/2-(v-2)^2/4) := by fun_prop
  have hi := intervalIntegral.integral_mono_on hab
    (wuLowerCoefficient_div_intervalIntegrable (by norm_num) hab)
    (hc.intervalIntegrable 2 (u-1))
    (fun v hv => recurrence_density_upper hv.1 (by linarith [hv.2]))
  have hd (v : ℝ) (_hv : v ∈ uIcc 2 (u-1)) :
      HasDerivAt (fun v : ℝ => (v-2)^2/4-(v-2)^3/12)
        ((v-2)/2-(v-2)^2/4) v := by
    convert ((((hasDerivAt_id v).sub_const 2).pow 2).div_const 4).sub
      ((((hasDerivAt_id v).sub_const 2).pow 3).div_const 12) using 1 <;>
      first | rfl | (dsimp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable 2 (u-1))] at hi
  norm_num only [show (3 : ℝ)-1=2 by norm_num, he] at hr
  norm_num at hi
  dsimp [cubic]
  nlinarith

end Wu2008DoubleSieve.VariableUpperEnvelope

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.VariableGIntegral

namespace Wu2008DoubleSieve.VariableGIntegral

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence VariableUpperEnvelope

open scoped Interval

noncomputable abbrev a : ℝ := truncatedSixthLowerAlpha

noncomputable abbrev s : ℝ := truncatedSixthLowerSigma

noncomputable abbrev c (j : ℝ) : ℝ := SharpSingleBalance.c j

noncomputable def logCoefficient : ℝ := -1/(48*a^3)+1/(2*a^2)-15/(4*a)+11

noncomputable def linearCoefficient : ℝ := 1/(12*a^3)-1/a^2

noncomputable def majorant (t : ℝ) : ℝ := cubic ((1/2-t)/a)/(t*(1/2-t))

noncomputable def primitive (t : ℝ) : ℝ :=
  logCoefficient*log t+linearCoefficient*t-t^2/(24*a^3)-11*log (1/2-t)

theorem geometry : 0 < a ∧ a ≤ c 4 ∧ c 4 ≤ s ∧ s ≤ 1/3 := by
  norm_num [a,s,c,SharpSingleBalance.c,SharpSingleBalance.a,
    truncatedSixthLowerAlpha,truncatedSixthLowerSigma]

theorem pointwise_upper {t : ℝ} (ht : t ∈ Icc (c 4) s) :
    ClassicalSingleBounds.g t ≤ majorant t := by
  have ht0 : 0 < t := geometry.1.trans_le (geometry.2.1.trans ht.1)
  have hd : 0 < 1/2-t := by linarith [ht.2, geometry.2.2.2]
  have hu : 3 ≤ (1/2-t)/a := (le_div_iff₀ geometry.1).2 (by
    have hh : t ≤ 1/2-3*a := ht.2
    linarith)
  have hu4 : (1/2-t)/a ≤ 4 := (div_le_iff₀ geometry.1).2 (by
    have hh : 1/2-4*a ≤ t := ht.1
    linarith)
  exact div_le_div_of_nonneg_right (upper_cubic hu hu4) (mul_pos ht0 hd).le

theorem derivative {t : ℝ} (ht : t ≠ 0) (hd : 1/2-t ≠ 0) :
    HasDerivAt primitive (majorant t) t := by
  have ha : a ≠ 0 := geometry.1.ne'
  have hd2 : 1-t*2 ≠ 0 := by intro h; apply hd; linarith
  have h := ((((hasDerivAt_log ht).const_mul logCoefficient).add
    ((hasDerivAt_id t).const_mul linearCoefficient)).sub
    (((hasDerivAt_id t).pow 2).div_const (24*a^3))).sub
    ((((hasDerivAt_const t (1/2 : ℝ)).sub (hasDerivAt_id t)).log hd).const_mul 11)
  convert h using 1 <;> first | rfl | (dsimp [majorant,cubic,logCoefficient,linearCoefficient]; field_simp [ha,hd2]; ring_nf; field_simp [hd2]; ring)

theorem integrable : IntervalIntegrable majorant volume (c 4) s := by
  apply ContinuousOn.intervalIntegrable
  have hid : Continuous (fun t : ℝ => t) := continuous_id
  have hlinear : Continuous (fun t : ℝ => 1 / 2 - t) := continuous_const.sub hid
  have hu : Continuous (fun t : ℝ => (1 / 2 - t) / a - 3) :=
    (hlinear.div_const a).sub continuous_const
  have hnum : Continuous (fun t : ℝ => cubic ((1 / 2 - t) / a)) :=
    (continuous_const.add ((hu.pow 2).div_const 4)).sub ((hu.pow 3).div_const 12)
  unfold majorant
  refine hnum.continuousOn.div (hid.mul hlinear).continuousOn ?_
  intro t ht
  rw [uIcc_of_le geometry.2.2.1] at ht
  have ht0 := geometry.1.trans_le (geometry.2.1.trans ht.1)
  have hd : 0 < 1/2-t := by linarith [ht.2,geometry.2.2.2]
  exact (mul_pos ht0 hd).ne'

theorem integral_upper :
    (∫ t in c 4..s, ClassicalSingleBounds.g t) ≤ primitive s-primitive (c 4) := by
  have hi := intervalIntegral.integral_mono_on geometry.2.2.1
    (ClassicalSingleBounds.g_integrable geometry.2.1 geometry.2.2.2 geometry.2.2.1)
    integrable (fun t ht => pointwise_upper ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt _ integrable] at hi
  · exact hi
  · intro t ht
    rw [uIcc_of_le geometry.2.2.1] at ht
    exact derivative (geometry.1.trans_le (geometry.2.1.trans ht.1)).ne'
      (show 1/2-t ≠ 0 by linarith [ht.2,geometry.2.2.2])

theorem endpoint : primitive s-primitive (c 4) =
    logCoefficient*log (s/c 4)+linearCoefficient*(s-c 4)-
      (s^2-(c 4)^2)/(24*a^3)+11*log (4/3 : ℝ) := by
  have hc0 : 0 < c 4 := geometry.1.trans_le geometry.2.1
  have hs0 : 0 < s := hc0.trans_le geometry.2.2.1
  have he : log (1/2-c 4)-log (1/2-s) = log (4/3 : ℝ) := by
    rw [← log_div (by norm_num [c,SharpSingleBalance.c,SharpSingleBalance.a,truncatedSixthLowerAlpha])
      (by norm_num [s,truncatedSixthLowerSigma,truncatedSixthLowerAlpha])]
    congr 1
    norm_num [s,c,SharpSingleBalance.c,SharpSingleBalance.a,truncatedSixthLowerAlpha,truncatedSixthLowerSigma]
  rw [log_div hs0.ne' hc0.ne']
  unfold primitive
  rw [← he]
  ring

end Wu2008DoubleSieve.VariableGIntegral

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.VariableCoefficientBalance

namespace Wu2008DoubleSieve.VariableCoefficientBalance

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence VariableGIntegral

open scoped Interval

noncomputable def rationalG : ℝ :=
  (8/a)*((42823/151875)*upperLog (c 5/a)+(311/1080)*upperLog (c 4/c 5))+
    8*(logCoefficient*upperLog (s/c 4)+linearCoefficient*(s-c 4)-
      (s^2-(c 4)^2)/(24*a^3)+11*upperLog (4/3))+8*upperLog (6*a/s)

end Wu2008DoubleSieve.VariableCoefficientBalance

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.DynamicSixthEnvelope

namespace Wu2008DoubleSieve.DynamicSixthEnvelope

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence SharpMassBalance

open PositiveSixthFTC

open scoped Interval

theorem moving_geometry {x : ℝ} (hx : x ∈ Icc a b) :
    b ≤ lam-x ∧ lam-x ≤ s := by
  have hg := geometry
  have hm : m = lam-b := rfl
  have he : s = lam-a := by
    norm_num [s,lam,a,truncatedSixthLowerAlpha,truncatedSixthLowerSigma]
  constructor <;> linarith [hx.1,hx.2,hg.2.2.2.1]

noncomputable def movingValue (x : ℝ) : ℝ := innerPrimitive x (lam-x)-innerPrimitive x b

end Wu2008DoubleSieve.DynamicSixthEnvelope

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.RationalMovingSixth

namespace Wu2008DoubleSieve.RationalMovingSixth

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence SharpMassBalance

open PositiveSixthFTC DynamicSixthEnvelope

open scoped Interval

noncomputable def e : ℝ := lam+b

noncomputable def quadraticCoefficient : ℝ := 1/(3*b)

noncomputable def linearCoefficient : ℝ := 1/3-(8*m+8*e+1)/(24*b)

noncomputable def constantCoefficient : ℝ :=
  -(m-1/12)-m/3+(m*(8*e+1)+e)/(24*b)-8*b/3

noncomputable def initialLogCoefficient : ℝ := m*(m-1/12)-m*e/(24*b)+b*m/(3*e)

noncomputable def terminalLogCoefficient : ℝ := -b/3*(1-16*b-m/e)

noncomputable def rationalMoving (x : ℝ) : ℝ :=
  128*((m-x)*((m+1/4)/x-3)+(lam-x)*(2-1/(4*x))*upperLog ((lam-x)/b))

noncomputable def outerPrimitive (x : ℝ) : ℝ := 128*(
  quadraticCoefficient*x^3/3+linearCoefficient*x^2/2+constantCoefficient*x+
    initialLogCoefficient*log x-terminalLogCoefficient*log (e-x))

theorem denominators {x : ℝ} (hx : x ∈ Icc a b) :
    x ≠ 0 ∧ lam-x ≠ 0 ∧ e-x ≠ 0 := by
  have hq := geometry.2.2.1.trans_le (moving_geometry hx).1
  refine ⟨(geometry.1.trans_le hx.1).ne',hq.ne',?_⟩
  have hb := geometry.2.2.1
  dsimp [e]
  linarith

end Wu2008DoubleSieve.RationalMovingSixth

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FixedCoefficientScalarEnclosure

namespace Wu2008DoubleSieve.FixedCoefficientScalarEnclosure

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

open scoped Interval

theorem lower_affine_upper {s : ℝ} (hs : 4 ≤ s) :
    wuLowerCoefficient s ≤ log 3+(s-4)/3 := by
  have hr := wuLowerCoefficient_sub_eq_integral (by norm_num : (2 : ℝ) ≤ 4) hs
  have he : wuLowerCoefficient 4 = log 3 := by
    convert jr1965f_normalized_firstInterval (s := 4) (by norm_num) le_rfl using 1 <;> norm_num [wuLowerCoefficient]
  have hab : 3 ≤ s-1 := by linarith
  have hi := intervalIntegral.integral_mono_on hab
    (wuUpperCoefficient_div_intervalIntegrable (by norm_num) hab)
    (intervalIntegrable_const (c := (1/3 : ℝ)) (μ := volume))
    (fun u hu => ClassicalLogBounds.upper_div_le_third hu.1)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hi
  norm_num only [show (4 : ℝ)-1=3 by norm_num, he] at hr
  linarith

theorem lower_ratio_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    wuLowerCoefficient s/s ≤ wuLowerCoefficient t/t := by
  have ht := hs.trans_le hst
  have hf := monotoneOn_jr1965f hs ht hst
  have hd : 0 < 2*exp eulerMascheroniConstant := by positivity
  have hm := div_le_div_of_nonneg_right hf hd.le
  simpa [wuLowerCoefficient, mul_div_assoc, hs.ne', ht.ne'] using hm

theorem lower_five_ratio : wuLowerCoefficient 5/5 ≤ 43/150 := by
  have h := lower_affine_upper (s := 5) (by norm_num)
  have h3 := log_three_bounds.2
  linarith

theorem lower_linear_upper {s : ℝ} (hs : 0 < s) (hs5 : s ≤ 5) :
    wuLowerCoefficient s ≤ (43/150)*s := by
  exact (div_le_iff₀ hs).mp ((lower_ratio_mono hs hs5).trans lower_five_ratio)

noncomputable def quartic (s : ℝ) : ℝ :=
  log (s-1)+(s-4)^3/36-(s-4)^4/144

theorem quartic_density {u : ℝ} (hu : 3 ≤ u) (hu4 : u ≤ 4) :
    wuUpperCoefficient u/u ≤ 1/u+(u-3)^2/12-(u-3)^3/36 := by
  have hu0 : 0 < u := by linarith
  have h := div_le_div_of_nonneg_right (VariableUpperEnvelope.upper_cubic hu hu4) hu0.le
  apply h.trans
  apply (div_le_iff₀ hu0).2
  dsimp [VariableUpperEnvelope.cubic]
  have hp := mul_nonneg (pow_nonneg (show 0 ≤ u-3 by linarith) 3)
    (show 0 ≤ 6-u by linarith)
  have hc : 1/u*u = 1 := div_mul_cancel₀ 1 hu0.ne'
  nlinarith only [hp, hc]

theorem lower_quartic_upper {s : ℝ} (hs : 4 ≤ s) (hs5 : s ≤ 5) :
    wuLowerCoefficient s ≤ quartic s := by
  have hr := wuLowerCoefficient_sub_eq_integral (by norm_num : (2 : ℝ) ≤ 4) hs
  have he : wuLowerCoefficient 4 = log 3 := by
    convert jr1965f_normalized_firstInterval (s := 4) (by norm_num) le_rfl using 1 <;> norm_num [wuLowerCoefficient]
  have hab : 3 ≤ s-1 := by linarith
  have hi : IntervalIntegrable (fun u : ℝ => 1/u+(u-3)^2/12-(u-3)^3/36)
      volume 3 (s-1) := by
    apply ContinuousOn.intervalIntegrable
    have hshift : Continuous (fun u : ℝ => u - 3) := continuous_id.sub continuous_const
    have hinv : ContinuousOn (fun u : ℝ => 1 / u) (uIcc 3 (s - 1)) :=
      continuousOn_const.div continuousOn_id (fun u hu => by
        rw [uIcc_of_le hab] at hu
        linarith [hu.1])
    exact (hinv.add ((hshift.pow 2).div_const 12).continuousOn).sub
      ((hshift.pow 3).div_const 36).continuousOn
  have hm := intervalIntegral.integral_mono_on hab
    (wuUpperCoefficient_div_intervalIntegrable (by norm_num) hab) hi
    (fun u hu => quartic_density hu.1 (by linarith [hu.2]))
  have hd (u : ℝ) (hu : u ∈ uIcc 3 (s-1)) :
      HasDerivAt (fun u : ℝ => log u+(u-3)^3/36-(u-3)^4/144)
        (1/u+(u-3)^2/12-(u-3)^3/36) u := by
    rw [uIcc_of_le hab] at hu
    have h := ((hasDerivAt_log (by linarith [hu.1] : u ≠ 0)).add
      ((((hasDerivAt_id u).sub_const 3).pow 3).div_const 36)).sub
      ((((hasDerivAt_id u).sub_const 3).pow 4).div_const 144)
    convert h using 1 <;> first | rfl | (dsimp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi] at hm
  norm_num only [show (4 : ℝ)-1=3 by norm_num, he] at hr
  norm_num at hm
  dsimp [quartic]
  linarith

noncomputable def lowerPrimitive (v : ℝ) : ℝ :=
  (8/3)*log v+8/v-4/v^2+16/(9*v^3)

theorem lowerPrimitive_derivative {v : ℝ} (hv : 2 ≤ v) :
    HasDerivAt lowerPrimitive (lowerLog (v-1)/v) v := by
  have hv0 : v ≠ 0 := by linarith
  have h := (((((hasDerivAt_log hv0).const_mul (8/3)).add
    ((hasDerivAt_const v (8 : ℝ)).div (hasDerivAt_id v) hv0)).sub
    ((hasDerivAt_const v (4 : ℝ)).div ((hasDerivAt_id v).pow 2) (pow_ne_zero 2 hv0))).add
    ((hasDerivAt_const v (16 : ℝ)).div (((hasDerivAt_id v).pow 3).const_mul 9)
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 hv0))))
  convert h using 1 <;> first | rfl | (dsimp [lowerLog]; field_simp [hv0]; ring)

end Wu2008DoubleSieve.FixedCoefficientScalarEnclosure

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FixedCoefficientUpperEnclosure

namespace Wu2008DoubleSieve.FixedCoefficientUpperEnclosure

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open FixedCoefficientScalarEnclosure

open scoped Interval

noncomputable abbrev a : ℝ := truncatedSixthLowerAlpha

noncomputable abbrev b : ℝ := truncatedSixthLowerBeta

noncomputable abbrev s : ℝ := truncatedSixthLowerSigma

noncomputable def densityConstant : ℝ := 43/(150*a)

noncomputable def baseBound : ℝ :=
  24*(203/144+(311/1080)*(1/(2*a)-5))+8*(11/10+(1/(2*b)-4)/3)

noncomputable def fifthBound : ℝ := 2*(densityConstant/(a*a))*(b-a)^2

noncomputable def sixthBound : ℝ := 4*(densityConstant/(a*b))*(b-a)*(s-b)

noncomputable def reciprocalPrimitive (t : ℝ) : ℝ := 2*(log t-log (1/2-t))

noncomputable def Gbound : ℝ :=
  4*(reciprocalPrimitive (1/3)-reciprocalPrimitive a)+
  4*(reciprocalPrimitive s-reciprocalPrimitive a)

noncomputable def upperEnvelope : ℝ :=
  baseBound+fifthBound+sixthBound+47/481250-Gbound-
    8*J9-16*SeventhEighth.J7-8*SeventhEighth.J8-
    8*FourRoughClosedMass.I10-8*FourRoughClosedMass.I11

noncomputable def crossRatio (r : ℝ) : ℝ := r*(1/2-a)/(a*(1/2-r))

noncomputable def rationalG : ℝ := 32*(56/81)+
  8*lowerLog (crossRatio (1/3)/4)+8*lowerLog (crossRatio s/4)

end Wu2008DoubleSieve.FixedCoefficientUpperEnclosure

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GConvexChord

namespace Wu2008DoubleSieve.GConvexChord

open Real Set MeasureTheory SharpLogRecurrence

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

noncomputable def r4 : ℝ := 311/270

noncomputable def r5 : ℝ := 42823/30375

noncomputable def m : ℝ := r5-r4

noncomputable def C : ℝ := 5*r4-4*r5

noncomputable def density (u : ℝ) : ℝ := log (u-2)/(u-1)

theorem upper_derivative {u : ℝ} (hu : u ∈ Icc (4 : ℝ) 5) :
    HasDerivAt wuUpperCoefficient (density u) u := by
  have h := (hasDerivAt_mul_jr1965F (show 2 < u by linarith [hu.1])).div_const
    (2*exp eulerMascheroniConstant)
  have he : wuLowerCoefficient (u-1) = log (u-2) := by
    simpa only [wuLowerCoefficient, show u-1-1 = u-2 by ring] using
      jr1965f_normalized_firstInterval (s := u-1) (by linarith [hu.1])
        (by linarith [hu.2])
  have hz : u-1 ≠ 0 := by linarith [hu.1]
  have he' : jr1965f (u-1)/(2*exp eulerMascheroniConstant) = density u := by
    unfold density
    rw [← he]
    unfold wuLowerCoefficient
    field_simp [hz]
  exact h.congr_deriv he'

theorem density_derivative {u : ℝ} (hu : u ∈ Icc (4 : ℝ) 5) :
    HasDerivAt density ((1+1/(u-2)-log (u-2))/(u-1)^2) u := by
  have h2 : u-2 ≠ 0 := by linarith [hu.1]
  have h1 : u-1 ≠ 0 := by linarith [hu.1]
  convert (((hasDerivAt_id u).sub_const 2).log h2).div
    ((hasDerivAt_id u).sub_const 1) h1 using 1 <;>
    first | rfl | (dsimp; field_simp; ring)

theorem density_derivative_pos {u : ℝ} (hu : u ∈ Icc (4 : ℝ) 5) :
    0 < (1+1/(u-2)-log (u-2))/(u-1)^2 := by
  have h2 : 0 < u-2 := by linarith [hu.1]
  have hl : log (u-2) ≤ (10/9 : ℝ) := by
    have h := log_upper (by norm_num : (1 : ℝ) ≤ 3)
    norm_num [upperLog] at h
    exact (log_le_log h2 (by linarith [hu.2])).trans h
  have hi : (1/3 : ℝ) ≤ 1/(u-2) := by
    apply (le_div_iff₀ h2).2
    linarith [hu.2]
  apply div_pos
  · linarith
  · exact sq_pos_of_pos (by linarith [hu.1])

theorem density_monotone : MonotoneOn density (Icc (4 : ℝ) 5) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro u hu
    exact (density_derivative hu).continuousAt.continuousWithinAt
  · intro u hu
    exact (density_derivative (interior_subset hu)).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [(density_derivative (interior_subset hu)).deriv]
    exact (density_derivative_pos (interior_subset hu)).le

theorem upper_convex : ConvexOn ℝ (Icc (4 : ℝ) 5) wuUpperCoefficient := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
  · intro u hu
    exact (upper_derivative hu).continuousAt.continuousWithinAt
  · intro u hu
    exact (upper_derivative (interior_subset hu)).differentiableAt.differentiableWithinAt
  · intro u hu v hv huv
    rw [(upper_derivative (interior_subset hu)).deriv,
      (upper_derivative (interior_subset hv)).deriv]
    exact density_monotone (interior_subset hu) (interior_subset hv) huv

theorem upper_chord {u : ℝ} (hu : u ∈ Icc (4 : ℝ) 5) :
    wuUpperCoefficient u ≤ m*u+C := by
  have h := upper_convex.2 (by norm_num : (4 : ℝ) ∈ Icc (4 : ℝ) 5)
    (by norm_num : (5 : ℝ) ∈ Icc (4 : ℝ) 5)
    (show 0 ≤ 5-u by linarith [hu.2]) (show 0 ≤ u-4 by linarith [hu.1])
    (show (5-u)+(u-4)=1 by ring)
  simp only [smul_eq_mul] at h
  have he : (5-u)*4+(u-4)*5 = u := by ring
  rw [he] at h
  have h4 : wuUpperCoefficient 4 ≤ r4 := by
    dsimp [r4]; linarith [upper_four_div]
  have h5 : wuUpperCoefficient 5 ≤ r5 := by
    dsimp [r5]; linarith [upper_five_div]
  have h4' := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 5-u by linarith [hu.2])
  have h5' := mul_le_mul_of_nonneg_left h5 (show 0 ≤ u-4 by linarith [hu.1])
  dsimp [m,C]
  nlinarith

end Wu2008DoubleSieve.GConvexChord

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SixthReciprocalKernel

namespace Wu2008DoubleSieve.SixthReciprocalCorrection

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence SharpMassBalance

open PositiveSixthFTC DynamicSixthEnvelope

open scoped Interval

noncomputable def cubic (z : ℝ) : ℝ := 16*(1-2*(4*z-1)+3*(4*z-1)^2-4*(4*z-1)^3)

noncomputable def correction (z : ℝ) : ℝ := 16*(4*z-1)^2*(7-16*z)

noncomputable def correctionKernel (x y : ℝ) : ℝ :=
  2*(lam-x-y)*correction (1/2-x-y)/(x*y)

noncomputable def d0 (x : ℝ) : ℝ := 4096*x^3-2304*x^2+384*x-16

noncomputable def d1 (x : ℝ) : ℝ := 12288*x^2-4608*x+384

noncomputable def d2 (x : ℝ) : ℝ := 12288*x-2304

noncomputable def A0 (x : ℝ) : ℝ := (lam-x)*d0 x

noncomputable def A1 (x : ℝ) : ℝ := (lam-x)*d1 x-d0 x

noncomputable def A2 (x : ℝ) : ℝ := (lam-x)*d2 x-d1 x

noncomputable def A3 (x : ℝ) : ℝ := (lam-x)*4096-d2 x

noncomputable def polynomialPart (x y : ℝ) : ℝ := A1 x*y+A2 x*y^2/2+A3 x*y^3/3-1024*y^4

noncomputable def innerPrimitive (x y : ℝ) : ℝ := (2/x)*(A0 x*log y+polynomialPart x y)

noncomputable def movingCorrection (x : ℝ) : ℝ := innerPrimitive x (lam-x)-innerPrimitive x b

theorem inner_derivative {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    HasDerivAt (innerPrimitive x) (correctionKernel x y) y := by
  have hi := hasDerivAt_id y
  have h := ((((((hasDerivAt_log hy).const_mul (A0 x)).add (hi.const_mul (A1 x))).add
    (((hi.pow 2).const_mul (A2 x)).div_const 2)).add
    (((hi.pow 3).const_mul (A3 x)).div_const 3)).sub ((hi.pow 4).const_mul 1024)).const_mul (2/x)
  convert h using 1 <;> first
  | (funext t; dsimp [innerPrimitive,polynomialPart]; ring)
  | (dsimp [correctionKernel,correction,A0,A1,A2,A3,d0,d1,d2]; field_simp [hx,hy]; ring)

theorem inner_integrable {x : ℝ} (hx : x ∈ Icc a b) :
    IntervalIntegrable (correctionKernel x) volume b (lam-x) := by
  apply ContinuousOn.intervalIntegrable
  have hn (y : ℝ) (hy : y ∈ uIcc b (lam-x)) : x*y ≠ 0 := by
    rw [uIcc_of_le (moving_geometry hx).1] at hy
    exact mul_ne_zero (geometry.1.trans_le hx.1).ne' (geometry.2.2.1.trans_le hy.1).ne'
  unfold correctionKernel correction
  exact (by fun_prop : ContinuousOn (fun y : ℝ => 2*(lam-x-y)*(16*(4*(1/2-x-y)-1)^2*(7-16*(1/2-x-y))))
    (uIcc b (lam-x))).div (by fun_prop) hn

theorem inner_ftc {x : ℝ} (hx : x ∈ Icc a b) :
    (∫ y in b..lam-x, correctionKernel x y) = movingCorrection x := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (inner_integrable hx)
  intro y hy
  rw [uIcc_of_le (moving_geometry hx).1] at hy
  exact inner_derivative (geometry.1.trans_le hx.1).ne' (geometry.2.2.1.trans_le hy.1).ne'

end Wu2008DoubleSieve.SixthReciprocalCorrection

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.UnroundedFifthJPayments

namespace Wu2008DoubleSieve.UnroundedPayments

open Real Set SharpLogRecurrence

theorem lowerLog_lt_log {t : ℝ} (ht : 1 < t) : lowerLog t < log t := by
  have hm : StrictMonoOn (fun x => log x-lowerLog x) (Ici 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1)
      (fun x hx => (lower_gap_derivative hx).continuousAt.continuousWithinAt)
      (fun x hx => (lower_gap_derivative (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => by
        have hx1 : 1 < x := by simpa only [interior_Ici,mem_Ioi] using hx
        exact div_pos (pow_pos (sub_pos.mpr hx1) 4)
          (mul_pos (by linarith) (pow_pos (by linarith) 4)))
  have h := hm (by simp) ht.le ht
  norm_num [lowerLog] at h
  exact h

noncomputable def fifthRational : ℝ :=
  2*SharpMassBalance.fifthDensity*(lowerLog (SharpMassBalance.b/SharpMassBalance.a))^2

theorem fifth_payment_positive :
    0 < SharpMassBalance.fifthDensity ∧
    0 < lowerLog (SharpMassBalance.b/SharpMassBalance.a) := by
  norm_num [SharpMassBalance.fifthDensity,SharpMassBalance.s0,SharpMassBalance.a,
    SharpMassBalance.b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta,lowerLog]

noncomputable def j7Upper : ℝ :=
  16055256726697334136505614781/219428002893992653201870442520

noncomputable def j8Upper : ℝ :=
  38631675036930513122533/58123722505742197073280

noncomputable def j9Upper : ℝ :=
  275938557198367451880230872675789916592/409354979752334202072944129963534298617

noncomputable def weightedJUpper : ℝ := 16*j7Upper+8*j8Upper+8*j9Upper

end Wu2008DoubleSieve.UnroundedPayments

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SixthReciprocalPayment

namespace Wu2008DoubleSieve.SixthReciprocalCorrection

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence SharpMassBalance

open PositiveSixthFTC DynamicSixthEnvelope

open scoped Interval

noncomputable def e : ℝ := lam+b

noncomputable def rationalCorrection (x : ℝ) : ℝ :=
  (2/x)*(A0 x*lowerLog ((lam-x)/b)+polynomialPart x (lam-x)-polynomialPart x b)

noncomputable def q0 : ℝ := -2472010863229095008/7660298574927723

noncomputable def q1 : ℝ := -8942033122816/18681695761

noncomputable def q2 : ℝ := -83865856/136681

noncomputable def q3 : ℝ := -14336/3

noncomputable def initialLogCoefficient : ℝ := 2470725199934989636947656103006421/2903238799818358346206658156999056

noncomputable def terminalLogCoefficient : ℝ := 277006899931687186858844723125/1648697250041516918743832464

noncomputable def poleTwo : ℝ := -31676226705541188766953125/2639842941709306097354414

noncomputable def poleThree : ℝ := 20294516456014510937500/50722016477314735983243

theorem partial_fractions {x : ℝ} (hx : x ≠ 0) (he : e-x ≠ 0) :
    rationalCorrection x = q0+q1*x+q2*x^2+q3*x^3+
      initialLogCoefficient/x+terminalLogCoefficient/(e-x)+poleTwo/(e-x)^2+poleThree/(e-x)^3 := by
  have hb : b ≠ 0 := geometry.2.2.1.ne'
  have heq : lam-x+b ≠ 0 := by intro h; apply he; dsimp [e]; linarith
  unfold rationalCorrection lowerLog polynomialPart A0 A1 A2 A3 d0 d1 d2
  field_simp [hx,hb,heq,he]
  norm_num [q0,q1,q2,q3,initialLogCoefficient,terminalLogCoefficient,poleTwo,poleThree,
    e,lam,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta]
  ring

noncomputable def polynomialPrimitive (x : ℝ) : ℝ := q0*x+q1*x^2/2+q2*x^3/3+q3*x^4/4

noncomputable def outerPrimitive (x : ℝ) : ℝ :=
  polynomialPrimitive x+initialLogCoefficient*log x-terminalLogCoefficient*log (e-x)+
    poleTwo/(e-x)+poleThree/(2*(e-x)^2)

theorem outer_derivative {x : ℝ} (hx : x ≠ 0) (he : e-x ≠ 0) :
    HasDerivAt outerPrimitive (rationalCorrection x) x := by
  rw [partial_fractions hx he]
  have hi := hasDerivAt_id x
  have hd := (hasDerivAt_const x e).sub hi
  have hp := (((hi.const_mul q0).add (((hi.pow 2).const_mul q1).div_const 2)).add
    (((hi.pow 3).const_mul q2).div_const 3)).add (((hi.pow 4).const_mul q3).div_const 4)
  have h := ((((hp.add ((hasDerivAt_log hx).const_mul initialLogCoefficient)).sub
    ((hd.log he).const_mul terminalLogCoefficient)).add
    ((hasDerivAt_const x poleTwo).div hd he)).add
    ((hasDerivAt_const x poleThree).div ((hd.pow 2).const_mul 2) (by exact mul_ne_zero (by norm_num) (pow_ne_zero 2 he))))
  convert h using 1 <;> first
  | rfl
  | (dsimp; field_simp [hx,he]; ring)

theorem denominators {x : ℝ} (hx : x ∈ Icc a b) : x ≠ 0 ∧ e-x ≠ 0 := by
  have hd := RationalMovingSixth.denominators hx
  exact ⟨hd.1,hd.2.2⟩

theorem rationalCorrection_integrable : IntervalIntegrable rationalCorrection volume a b := by
  apply ContinuousOn.intervalIntegrable
  have hn (x : ℝ) (hx : x ∈ uIcc a b) := denominators (uIcc_of_le geometry.2.1 ▸ hx)
  have hi : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc a b) := continuousOn_id.inv₀ (fun x hx => (hn x hx).1)
  have he : ContinuousOn (fun x : ℝ => (e-x)⁻¹) (uIcc a b) :=
    (continuousOn_const.sub continuousOn_id).inv₀ (fun x hx => (hn x hx).2)
  have hc : ContinuousOn (fun x : ℝ => q0+q1*x+q2*x^2+q3*x^3+
      initialLogCoefficient/x+terminalLogCoefficient/(e-x)+poleTwo/(e-x)^2+poleThree/(e-x)^3) (uIcc a b) := by
    have hx : ContinuousOn (fun x : ℝ => x) (uIcc a b) := continuousOn_id
    have p1 := (continuousOn_const (c := q1)).mul hx
    have p2 := (continuousOn_const (c := q2)).mul (hx.pow 2)
    have p3 := (continuousOn_const (c := q3)).mul (hx.pow 3)
    have hp := (((continuousOn_const (c := q0)).add p1).add p2).add p3
    have hsum := (((hp.add ((continuousOn_const (c := initialLogCoefficient)).mul hi)).add
      ((continuousOn_const (c := terminalLogCoefficient)).mul he)).add
      ((continuousOn_const (c := poleTwo)).mul (he.pow 2))).add
      ((continuousOn_const (c := poleThree)).mul (he.pow 3))
    apply hsum.congr
    intro x _
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, div_eq_mul_inv, ← inv_pow]
  apply hc.congr
  intro x hx
  exact partial_fractions (hn x hx).1 (hn x hx).2

theorem outer_ftc : (∫ x in a..b, rationalCorrection x) = outerPrimitive b-outerPrimitive a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ rationalCorrection_integrable
  intro x hx
  have hd := denominators (uIcc_of_le geometry.2.1 ▸ hx)
  exact outer_derivative hd.1 hd.2

noncomputable def rationalEndpointPart : ℝ := polynomialPrimitive b-polynomialPrimitive a+
  poleTwo*(1/(e-b)-1/(e-a))+(poleThree/2)*(1/(e-b)^2-1/(e-a)^2)

theorem endpoint_exact : 4*(outerPrimitive b-outerPrimitive a) = 4*(rationalEndpointPart+
    initialLogCoefficient*log (b/a)+terminalLogCoefficient*log ((e-a)/(e-b))) := by
  have he1 : e-a ≠ 0 := (denominators (left_mem_Icc.mpr geometry.2.1)).2
  have he2 : e-b ≠ 0 := (denominators (right_mem_Icc.mpr geometry.2.1)).2
  rw [log_div geometry.2.2.1.ne' geometry.1.ne',log_div he1 he2]
  unfold outerPrimitive rationalEndpointPart
  field_simp [he1,he2]
  ring

end Wu2008DoubleSieve.SixthReciprocalCorrection

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourLogAffineDensity

namespace Wu2008DoubleSieve.FourLogAffine

open Real Set MeasureTheory FourRoughClosedMass ClassicalLogFourBounds

open scoped Interval

theorem reciprocal_log_affine {a b y : ℝ} (ha : 0 < a) (hay : a ≤ y)
    (hyb : y ≤ b) : 1/y ≤ 1/a-log (y/a)/b := by
  have hy := ha.trans_le hay
  have hb := hy.trans_le hyb
  have hl : log (y/a) ≤ (y-a)/a := by
    convert log_le_sub_one_of_pos (div_pos hy ha) using 1
    field_simp
  have hs : 1/y ≤ 1/a-(y-a)/(a*b) := by
    have hid : 1/a-(y-a)/(a*b)-1/y = (y-a)*(b-y)/(a*b*y) := by
      field_simp
      ring
    have hn : 0 ≤ (y-a)*(b-y)/(a*b*y) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hay) (sub_nonneg.mpr hyb)) (by positivity)
    linarith
  have hh : log (y/a)/b ≤ (y-a)/(a*b) := by
    calc
      _ ≤ ((y-a)/a)/b := div_le_div_of_nonneg_right hl hb.le
      _ = _ := by ring
  linarith

noncomputable def C0 : ℝ := 1/alpha-tailLog/beta

noncomputable def ell (y : ℝ) : ℝ := log beta-log y

noncomputable def affine (y : ℝ) : ℝ := C0+ell y/beta

theorem C0_lower : 1/beta ≤ C0 := by
  have ha := fixed_geometry.2.1
  have hb := ha.trans_le fixed_geometry.2.2.1
  have h := reciprocal_log_affine ha fixed_geometry.2.2.1 (le_refl beta)
  rw [log_div hb.ne' ha.ne'] at h
  exact h

theorem C0_pos : 0 < C0 :=
  lt_of_lt_of_le (one_div_pos.mpr (fixed_geometry.2.1.trans_le fixed_geometry.2.2.1)) C0_lower

theorem ell_nonneg {y : ℝ} (hy : alpha ≤ y) (hyb : y ≤ beta) : 0 ≤ ell y :=
  sub_nonneg.mpr (log_le_log (fixed_geometry.2.1.trans_le hy) hyb)

theorem affine_pos {y : ℝ} (hy : alpha ≤ y) (hyb : y ≤ beta) : 0 < affine y := by
  have hb := fixed_geometry.2.1.trans_le fixed_geometry.2.2.1
  exact add_pos_of_pos_of_nonneg C0_pos (div_nonneg (ell_nonneg hy hyb) hb.le)

theorem affine_eq {y : ℝ} (hy : alpha ≤ y) : affine y = 1/alpha-log (y/alpha)/beta := by
  rw [log_div (fixed_geometry.2.1.trans_le hy).ne' fixed_geometry.2.1.ne']
  unfold affine C0 ell tailLog
  ring

theorem reciprocal_le_affine {y : ℝ} (hy : alpha ≤ y) (hyb : y ≤ beta) :
    1/y ≤ affine y := by
  rw [affine_eq hy]
  exact reciprocal_log_affine fixed_geometry.2.1 hy hyb

theorem regular_le_affine {x y z t : ℝ} (hx : alpha ≤ x) (hy : alpha ≤ y)
    (hyb : y ≤ beta) (hz : alpha ≤ z) (ht : alpha ≤ t) :
    regularKernel x y z t ≤ (4/7)*affine y/(x*y*z*t) := by
  have ha := fixed_geometry.2.1
  have hx0 := ha.trans_le hx
  have hy0 := ha.trans_le hy
  have hz0 := ha.trans_le hz
  have ht0 := ha.trans_le ht
  have h := SecondFunctionalFourSevenths.buchstab_le_four_sevenths
    (show (7/4 : ℝ) ≤ max 2 (parameter x y z t) from
      le_trans (by norm_num) (le_max_left _ _))
  have he : regularKernel x y z t =
      LiLiuPrereqBuchstab.buchstab (max 2 (parameter x y z t))/(x*y^2*z*t) := by
    simp only [regularKernel, clip, max_eq_right hx, max_eq_right hy,
      max_eq_right hz, max_eq_right ht]
  rw [he]
  calc
    _ ≤ (4/7)/(x*y^2*z*t) := div_le_div_of_nonneg_right h (by positivity)
    _ = ((4/7)*(1/y))/(x*y*z*t) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (reciprocal_le_affine hy hyb) (by norm_num)) (by positivity)

theorem tail_integrable {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b) (n : ℕ) :
    IntervalIntegrable (fun x => C*(log b-log x)^n/x) volume a b := by
  apply ContinuousOn.intervalIntegrable
  have hx : ∀ x ∈ uIcc a b, x ≠ 0 := by
    intro x hx; rw [uIcc_of_le hab] at hx; exact (ha.trans_le hx.1).ne'
  exact (continuousOn_const.mul ((continuousOn_const.sub
    (continuousOn_id.log hx)).pow n)).div continuousOn_id hx

theorem integral_two_tails {a b C D : ℝ} (ha : 0 < a) (hab : a ≤ b) (n m : ℕ) :
    (∫ x in a..b, (C*(log b-log x)^n/x+D*(log b-log x)^m/x)) =
      C*(log b-log a)^(n+1)/(n+1)+D*(log b-log a)^(m+1)/(m+1) := by
  rw [intervalIntegral.integral_add (tail_integrable ha hab n) (tail_integrable ha hab m),
    integral_log_tail ha hab n, integral_log_tail ha hab m]

theorem integral_le_two_tails {f : ℝ → ℝ} {a b C D : ℝ} (hf : Continuous f)
    (ha : 0 < a) (hab : a ≤ b) (n m : ℕ)
    (hb : ∀ x ∈ Icc a b, f x ≤ C*(log b-log x)^n/x+D*(log b-log x)^m/x) :
    (∫ x in a..b, f x) ≤
      C*(log b-log a)^(n+1)/(n+1)+D*(log b-log a)^(m+1)/(m+1) := by
  rw [← integral_two_tails ha hab n m]
  exact intervalIntegral.integral_mono_on hab (hf.intervalIntegrable a b)
    ((tail_integrable ha hab n).add (tail_integrable ha hab m)) hb

end Wu2008DoubleSieve.FourLogAffine

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FixedCoefficientLogMassEnclosure

namespace Wu2008DoubleSieve.FixedCoefficientLogMassEnclosure

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open FixedCoefficientUpperEnclosure

open scoped Interval

noncomputable def fifthLog : ℝ := 2*densityConstant*(log b-log a)^2

end Wu2008DoubleSieve.FixedCoefficientLogMassEnclosure

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourLogAffineMass

namespace Wu2008DoubleSieve.FourLogAffine

open Real Set MeasureTheory FourRoughClosedMass ClassicalLogFourBounds

open scoped Interval

theorem inner10_upper {x y z : ℝ} (hx : alpha ≤ x) (hy : alpha ≤ y)
    (hyb : y ≤ beta) (hz : alpha ≤ z) (hzb : z ≤ beta) :
    regularInner10 x y z ≤ (4/7)*affine y/(x*y*z)*ell z := by
  have h := integral_le_log_tail (f := fun t => regularKernel x y z t) (C := (4/7)*affine y/(x*y*z))
    (regularKernel_continuous.comp (f := fun t : ℝ => (x,y,z,t)) (by fun_prop))
    (fixed_geometry.2.1.trans_le hz) hzb 0 (fun t ht => by
      simpa only [pow_zero, mul_one, div_div] using
        regular_le_affine hx hy hyb hz (hz.trans ht.1))
  simpa [regularInner10, ell] using h

theorem middle10_upper {x y : ℝ} (hx : alpha ≤ x) (hy : alpha ≤ y) (hyb : y ≤ beta) :
    regularMiddle10 x y ≤ (4/7)*(C0*ell y^2/2+ell y^3/(2*beta))/(x*y) := by
  have h := integral_le_log_tail (f := fun z => regularInner10 x y z) (C := (4/7)*affine y/(x*y))
    (regularInner10_continuous.comp (f := fun z : ℝ => (x,y,z)) (by fun_prop))
    (fixed_geometry.2.1.trans_le hy) hyb 1 (fun z hz => by
      have hh := inner10_upper hx hy hyb (hy.trans hz.1) hz.2
      convert hh using 1
      unfold ell
      ring)
  change regularMiddle10 x y ≤ _ at h
  convert h using 1
  unfold affine ell
  ring

theorem outer10_upper {x : ℝ} (hx : alpha ≤ x) (hxb : x ≤ beta) :
    regularOuter10 x ≤ (4/7)*(C0*ell x^3/6+ell x^4/(8*beta))/x := by
  have h := integral_le_two_tails (f := fun y => regularMiddle10 x y) (C := (4/7)*C0/(2*x)) (D := (4/7)/(2*beta*x))
    (regularMiddle10_continuous.comp (f := fun y : ℝ => (x,y)) (by fun_prop))
    (fixed_geometry.2.1.trans_le hx) hxb 2 3 (fun y hy => by
      have hh := middle10_upper hx (hx.trans hy.1) hy.2
      convert hh using 1
      unfold ell
      ring)
  change regularOuter10 x ≤ _ at h
  convert h using 1
  unfold ell
  ring

theorem inner11_upper {x y z : ℝ} (hx : alpha ≤ x) (hy : alpha ≤ y)
    (hyb : y ≤ beta) (hz : alpha ≤ z) (hzb : z ≤ beta) :
    regularInner11 x y z ≤ (4/7)*affine y*crossLog/(x*y*z) := by
  have ha := fixed_geometry.2.1
  have hb := ha.trans_le fixed_geometry.2.2.1
  have horder : beta ≤ lam-z := by linarith [fixed_geometry.2.2.2.2.2.2.1]
  have h := integral_le_log_tail (f := fun t => regularKernel x y z t) (C := (4/7)*affine y/(x*y*z))
    (regularKernel_continuous.comp (f := fun t : ℝ => (x,y,z,t)) (by fun_prop))
    hb horder 0 (fun t ht => by
      simpa only [pow_zero, mul_one, div_div] using
        regular_le_affine hx hy hyb hz (fixed_geometry.2.2.1.trans ht.1))
  change regularInner11 x y z ≤ _ at h
  norm_num only [Nat.cast_zero, zero_add, pow_one, div_one] at h
  have hl : log (lam-z) ≤ log (lam-alpha) :=
    log_le_log (hb.trans_le horder) (by linarith)
  have hd : 0 ≤ (4/7)*affine y/(x*y*z) := by
    have hx0 := ha.trans_le hx
    have hy0 := ha.trans_le hy
    have hz0 := ha.trans_le hz
    have hp := affine_pos hy hyb
    positivity
  calc
    _ ≤ (4/7)*affine y/(x*y*z)*(log (lam-z)-log beta) := h
    _ ≤ (4/7)*affine y/(x*y*z)*(log (lam-alpha)-log beta) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hl _) hd
    _ = _ := by unfold crossLog; ring

theorem middle11_upper {x y : ℝ} (hx : alpha ≤ x) (hy : alpha ≤ y) (hyb : y ≤ beta) :
    regularMiddle11 x y ≤ (4/7)*crossLog*(C0*ell y+ell y^2/beta)/(x*y) := by
  have h := integral_le_log_tail (f := fun z => regularInner11 x y z) (C := (4/7)*affine y*crossLog/(x*y))
    (regularInner11_continuous.comp (f := fun z : ℝ => (x,y,z)) (by fun_prop))
    (fixed_geometry.2.1.trans_le hy) hyb 0 (fun z hz => by
      have hh := inner11_upper hx hy hyb (hy.trans hz.1) hz.2
      convert hh using 1
      ring)
  change regularMiddle11 x y ≤ _ at h
  convert h using 1
  unfold affine ell
  ring

theorem outer11_upper {x : ℝ} (hx : alpha ≤ x) (hxb : x ≤ beta) :
    regularOuter11 x ≤ (4/7)*crossLog*(C0*ell x^2/2+ell x^3/(3*beta))/x := by
  have h := integral_le_two_tails (f := fun y => regularMiddle11 x y) (C := (4/7)*crossLog*C0/x) (D := (4/7)*crossLog/(beta*x))
    (regularMiddle11_continuous.comp (f := fun y : ℝ => (x,y)) (by fun_prop))
    (fixed_geometry.2.1.trans_le hx) hxb 1 2 (fun y hy => by
      have hh := middle11_upper hx (hx.trans hy.1) hy.2
      convert hh using 1
      unfold ell
      ring)
  change regularOuter11 x ≤ _ at h
  convert h using 1
  unfold ell
  ring

end Wu2008DoubleSieve.FourLogAffine

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourLogAffineRational

namespace Wu2008DoubleSieve.FourLogAffine

open Real FourRoughClosedMass ClassicalLogFourBounds SharpLogRecurrence

noncomputable def l : ℝ := lowerLog (beta/alpha)

noncomputable def u : ℝ := upperLog (beta/alpha)

noncomputable def w : ℝ := upperLog ((lam-alpha)/beta)

noncomputable def tenUpper : ℝ := (4/7)*(u^4/(24*alpha)-l^5/(60*beta))

noncomputable def elevenUpper : ℝ := (4/7)*w*(u^3/(6*alpha)-l^4/(12*beta))

noncomputable def newFour : ℝ := 8*tenUpper+8*elevenUpper

theorem fixed_log_bounds : 0 < l ∧ l ≤ tailLog ∧ tailLog ≤ u ∧ 0 ≤ crossLog ∧ crossLog ≤ w := by
  have ha := fixed_geometry.2.1
  have hb := ha.trans_le fixed_geometry.2.2.1
  have hab : 1 ≤ beta/alpha := (le_div_iff₀ ha).2 (by simpa using fixed_geometry.2.2.1)
  have hbc : beta ≤ lam-alpha := by
    norm_num [alpha,beta,lam,truncatedSixthLowerAlpha,truncatedSixthLowerBeta,truncatedSixthLowerLambda]
  have hl := log_lower hab
  have hu := log_upper hab
  have hw := log_upper ((le_div_iff₀ hb).2 (by simpa using hbc))
  rw [log_div hb.ne' ha.ne'] at hl hu
  rw [log_div (hb.trans_le hbc).ne' hb.ne'] at hw
  refine ⟨?_,hl,hu,log_caps.2.2.1,hw⟩
  norm_num [l,lowerLog,alpha,beta,truncatedSixthLowerAlpha,truncatedSixthLowerBeta]

end Wu2008DoubleSieve.FourLogAffine

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FixedCoefficientJLowerEnclosure

namespace Wu2008DoubleSieve.FixedCoefficientJLowerEnclosure

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence SharpJBalance

open scoped Interval

noncomputable def seventhLower : ℝ :=
  2*log ((1/3)/s)+2*log ((1-s)/(2/3))-4*(3/2-1/(1-s))

noncomputable def eighthLower : ℝ :=
  (2/3)*log ((1/3)/a)+(2/3)*log ((1-a)/(2/3))-(4/3)*(3/2-1/(1-a))

noncomputable def ninthLower : ℝ :=
  2*(1-2*s)*(log (s/b)+log ((1-b)/(1-s)))-4*s*(1/(1-s)-1/(1-b))

noncomputable def seventhRational : ℝ :=
  2*lowerLog ((1/3)/s)+2*lowerLog ((1-s)/(2/3))-4*(3/2-1/(1-s))

noncomputable def eighthRational : ℝ :=
  (2/3)*lowerLog ((1/3)/a)+(2/3)*lowerLog ((1-a)/(2/3))-(4/3)*(3/2-1/(1-a))

noncomputable def ninthRational : ℝ :=
  2*(1-2*s)*(lowerLog (s/b)+lowerLog ((1-b)/(1-s)))-4*s*(1/(1-s)-1/(1-b))

noncomputable def weightedRational : ℝ := 16*seventhRational+8*eighthRational+8*ninthRational

end Wu2008DoubleSieve.FixedCoefficientJLowerEnclosure

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FixedCoefficientHLowerEnclosure

namespace Wu2008DoubleSieve.FixedCoefficientHLowerEnclosure

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open FixedCoefficientScalarEnclosure FixedCoefficientUpperEnclosure

open scoped Interval

noncomputable def c (j : ℝ) : ℝ := 1/2-j*a

noncomputable def Hbound : ℝ :=
  8*((340/243)*(reciprocalPrimitive (c 5)-reciprocalPrimitive a)+
    (34832/30375)*(reciprocalPrimitive (c 4)-reciprocalPrimitive (c 5))+
    (reciprocalPrimitive s-reciprocalPrimitive (c 4)))+
    4*(reciprocalPrimitive (1/3)-reciprocalPrimitive s)

noncomputable def ratio (l r : ℝ) : ℝ := r*(1/2-l)/(l*(1/2-r))

noncomputable def rationalH : ℝ :=
  16*(340/243)*lowerLog (ratio a (c 5))+
  16*(34832/30375)*lowerLog (ratio (c 5) (c 4))+
  16*lowerLog (ratio (c 4) s)+8*lowerLog (ratio s (1/3))

end Wu2008DoubleSieve.FixedCoefficientHLowerEnclosure

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GConvexChordIntegral

namespace Wu2008DoubleSieve.GConvexChord

open Real Set MeasureTheory SharpLogRecurrence

open scoped Interval

open VariableGIntegral (a s c)

noncomputable def majorant (t : ℝ) : ℝ := m/(a*t)+C/(t*(1/2-t))

noncomputable def primitive (t : ℝ) : ℝ := (m/a+2*C)*log t-2*C*log (1/2-t)

noncomputable def endpoint : ℝ := (m/a+2*C)*log (c 4/c 5)+2*C*log (5/4 : ℝ)

theorem geometry : 0 < a ∧ a ≤ c 5 ∧ c 5 ≤ c 4 ∧ c 4 ≤ s ∧ s ≤ 1/3 := by
  norm_num [a,s,c,SharpSingleBalance.c,SharpSingleBalance.a,
    truncatedSixthLowerAlpha,truncatedSixthLowerSigma]

theorem pointwise_upper {t : ℝ} (ht : t ∈ Icc (c 5) (c 4)) :
    ClassicalSingleBounds.g t ≤ majorant t := by
  have ht0 : 0 < t := geometry.1.trans_le (geometry.2.1.trans ht.1)
  have hd : 0 < 1/2-t := by linarith [ht.2,geometry.2.2.2.1,geometry.2.2.2.2]
  have hu : (1/2-t)/a ∈ Icc (4 : ℝ) 5 := by
    constructor
    · apply (le_div_iff₀ geometry.1).2
      have hh : t ≤ 1/2-4*a := ht.2
      linarith
    · apply (div_le_iff₀ geometry.1).2
      have hh : 1/2-5*a ≤ t := ht.1
      linarith
  have h := div_le_div_of_nonneg_right (upper_chord hu) (mul_pos ht0 hd).le
  change wuUpperCoefficient ((1/2-t)/a)/(t*(1/2-t)) ≤ _
  apply h.trans_eq
  dsimp [majorant]
  have hd2 : 1-t*2 ≠ 0 := by intro h; apply hd.ne'; linarith
  field_simp [ht0.ne',hd.ne',hd2]
  ring_nf
  field_simp [hd2]
  ring

theorem primitive_derivative {t : ℝ} (ht : t ≠ 0) (hd : 1/2-t ≠ 0) :
    HasDerivAt primitive (majorant t) t := by
  have h := ((hasDerivAt_log ht).const_mul (m/a+2*C)).sub
    ((((hasDerivAt_const t (1/2 : ℝ)).sub (hasDerivAt_id t)).log hd).const_mul (2*C))
  have hd2 : 1-t*2 ≠ 0 := by intro h; apply hd; linarith
  convert h using 1 <;> first | rfl | (dsimp [majorant]; field_simp [ht,hd,hd2]; ring)

theorem majorant_integrable : IntervalIntegrable majorant volume (c 5) (c 4) := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [uIcc_of_le geometry.2.2.1] at ht
  have ht0 := geometry.1.trans_le (geometry.2.1.trans ht.1)
  have hd : 0 < 1/2-t := by linarith [ht.2,geometry.2.2.2.1,geometry.2.2.2.2]
  unfold majorant
  apply ContinuousAt.continuousWithinAt
  exact (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
    (mul_pos geometry.1 ht0).ne').add
    (continuousAt_const.div (continuousAt_id.mul (continuousAt_const.sub continuousAt_id))
      (mul_pos ht0 hd).ne')

theorem primitive_endpoint : primitive (c 4)-primitive (c 5) = endpoint := by
  have h5 : 0 < c 5 := geometry.1.trans_le geometry.2.1
  have h4 : 0 < c 4 := h5.trans_le geometry.2.2.1
  have he : log (1/2-c 5)-log (1/2-c 4) = log (5/4 : ℝ) := by
    rw [← log_div (by norm_num [c,SharpSingleBalance.c,SharpSingleBalance.a,truncatedSixthLowerAlpha])
      (by norm_num [c,SharpSingleBalance.c,SharpSingleBalance.a,truncatedSixthLowerAlpha])]
    congr 1
    norm_num [c,SharpSingleBalance.c,SharpSingleBalance.a,truncatedSixthLowerAlpha]
  unfold endpoint primitive
  rw [log_div h4.ne' h5.ne',← he]
  ring

theorem majorant_integral_eq : (∫ t in c 5..c 4, majorant t) = endpoint := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt _ majorant_integrable,primitive_endpoint]
  intro t ht
  rw [uIcc_of_le geometry.2.2.1] at ht
  exact primitive_derivative (geometry.1.trans_le (geometry.2.1.trans ht.1)).ne'
    (show 1/2-t ≠ 0 by linarith [ht.2,geometry.2.2.2.1,geometry.2.2.2.2])

theorem integral_upper : (∫ t in c 5..c 4, ClassicalSingleBounds.g t) ≤ endpoint := by
  rw [← majorant_integral_eq]
  exact intervalIntegral.integral_mono_on geometry.2.2.1
    (ClassicalSingleBounds.g_integrable geometry.2.1
      (geometry.2.2.2.1.trans geometry.2.2.2.2) geometry.2.2.1)
    majorant_integrable (fun _ ht => pointwise_upper ht)

theorem full_G_upper :
    SingleUpperClassicalLimit.Glin (1/3)+SingleUpperClassicalLimit.Glin s ≤
      (8/a)*(42823/151875)*log (c 5/a)+8*endpoint+
      8*(VariableGIntegral.primitive s-VariableGIntegral.primitive (c 4))+8*log (6*a/s) := by
  have ha := geometry.1
  have h5 := geometry.2.1
  have h54 := geometry.2.2.1
  have h4s := geometry.2.2.2.1
  have hs := geometry.2.2.2.2
  have ha4 := h5.trans h54
  have hseg5 := SharpSingleBalance.g_segment (by norm_num : (0 : ℝ) < 5) le_rfl le_rfl
    (h54.trans (h4s.trans hs)) h5
  have hl5 : 0 ≤ log (c 5)-log a := sub_nonneg.mpr (log_le_log ha h5)
  have hq5 := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right upper_five_div ha.le) hl5
  have hi5 := ClassicalSingleBounds.g_integrable h5 (h4s.trans hs) h54
  have hi0 := ClassicalSingleBounds.g_integrable le_rfl (h54.trans (h4s.trans hs)) h5
  have hi4 := ClassicalSingleBounds.g_integrable ha4 hs h4s
  have his := hi0.trans (hi5.trans hi4)
  have hih := ClassicalSingleBounds.g_integrable (ha4.trans h4s) le_rfl hs
  have he54 := intervalIntegral.integral_add_adjacent_intervals hi0 hi5
  have he43 := intervalIntegral.integral_add_adjacent_intervals (hi0.trans hi5) hi4
  have hesh := intervalIntegral.integral_add_adjacent_intervals his hih
  have heh := ClassicalSingleBounds.high_integral_eq
  have hchord := integral_upper
  have hcubic := VariableGIntegral.integral_upper
  have he1 : SingleUpperClassicalLimit.Glin (1/3) =
      4*∫ t in a..(1/3 : ℝ), ClassicalSingleBounds.g t := by
    simp only [SingleUpperClassicalLimit.Glin,SingleUpperClassicalLimit.Gdelta,sub_zero,
      ClassicalSingleBounds.g,a,ClassicalSingleBounds.a]
  have he2 : SingleUpperClassicalLimit.Glin s =
      4*∫ t in a..s, ClassicalSingleBounds.g t := by
    simp only [SingleUpperClassicalLimit.Glin,SingleUpperClassicalLimit.Gdelta,sub_zero,
      ClassicalSingleBounds.g,a,ClassicalSingleBounds.a]
  rw [he1,he2,log_div (ha.trans_le h5).ne' ha.ne']
  change (∫ t in s..(1/3 : ℝ), ClassicalSingleBounds.g t) = 2*log (6*a/s) at heh
  change (∫ t in a..c 5, ClassicalSingleBounds.g t) ≤
    (wuUpperCoefficient 5/5)/a*(log (c 5)-log a) at hseg5
  norm_num [a,ClassicalSingleBounds.a,truncatedSixthLowerAlpha] at hq5 hseg5 he54 he43 hesh heh ⊢
  linarith

end Wu2008DoubleSieve.GConvexChord

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GCurvatureChord

namespace Wu2008DoubleSieve.GCurvatureChord

open Real Set MeasureTheory SharpLogRecurrence

open VariableGIntegral (a s c)

theorem curvature_lower {u : ℝ} (hu : u ∈ Icc (4 : ℝ) 5) :
    (1/72 : ℝ) ≤ (1+1/(u-2)-log (u-2))/(u-1)^2 := by
  have h2 : 0 < u-2 := by linarith [hu.1]
  have hl : log (u-2) ≤ (10/9 : ℝ) := by
    have h := log_upper (by norm_num : (1 : ℝ) ≤ 3)
    norm_num [upperLog] at h
    exact (log_le_log h2 (by linarith [hu.2])).trans h
  have hi : (1/3 : ℝ) ≤ 1/(u-2) := by
    apply (le_div_iff₀ h2).2
    linarith [hu.2]
  have hs : (u-1)^2 ≤ 16 := by nlinarith [hu.1,hu.2]
  apply (le_div_iff₀ (sq_pos_of_pos (show 0 < u-1 by linarith [hu.1]))).2
  linarith

noncomputable def correctedUpper (u : ℝ) : ℝ := wuUpperCoefficient u-u^2/144

noncomputable def correctedDensity (u : ℝ) : ℝ := GConvexChord.density u-u/72

theorem corrected_upper_derivative {u : ℝ} (hu : u ∈ Icc (4 : ℝ) 5) :
    HasDerivAt correctedUpper (correctedDensity u) u := by
  convert (GConvexChord.upper_derivative hu).sub
    (((hasDerivAt_id u).pow 2).div_const 144) using 1 <;>
    first | rfl | (dsimp [correctedDensity]; ring)

theorem corrected_density_derivative {u : ℝ} (hu : u ∈ Icc (4 : ℝ) 5) :
    HasDerivAt correctedDensity
      ((1+1/(u-2)-log (u-2))/(u-1)^2-1/72) u := by
  exact (GConvexChord.density_derivative hu).sub ((hasDerivAt_id u).div_const 72)

theorem corrected_density_monotone : MonotoneOn correctedDensity (Icc (4 : ℝ) 5) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro u hu
    exact (corrected_density_derivative hu).continuousAt.continuousWithinAt
  · intro u hu
    exact (corrected_density_derivative (interior_subset hu)).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [(corrected_density_derivative (interior_subset hu)).deriv]
    exact sub_nonneg.mpr (curvature_lower (interior_subset hu))

theorem corrected_upper_convex : ConvexOn ℝ (Icc (4 : ℝ) 5) correctedUpper := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
  · intro u hu
    exact (corrected_upper_derivative hu).continuousAt.continuousWithinAt
  · intro u hu
    exact (corrected_upper_derivative (interior_subset hu)).differentiableAt.differentiableWithinAt
  · intro u hu v hv huv
    rw [(corrected_upper_derivative (interior_subset hu)).deriv,
      (corrected_upper_derivative (interior_subset hv)).deriv]
    exact corrected_density_monotone (interior_subset hu) (interior_subset hv) huv

theorem upper_quadratic_chord {u : ℝ} (hu : u ∈ Icc (4 : ℝ) 5) :
    wuUpperCoefficient u ≤ GConvexChord.m*u+GConvexChord.C-(u-4)*(5-u)/144 := by
  have h := corrected_upper_convex.2 (by norm_num : (4 : ℝ) ∈ Icc (4 : ℝ) 5)
    (by norm_num : (5 : ℝ) ∈ Icc (4 : ℝ) 5)
    (show 0 ≤ 5-u by linarith [hu.2]) (show 0 ≤ u-4 by linarith [hu.1])
    (show (5-u)+(u-4)=1 by ring)
  simp only [smul_eq_mul] at h
  rw [show (5-u)*4+(u-4)*5 = u by ring] at h
  have h4 : wuUpperCoefficient 4 ≤ GConvexChord.r4 := by
    dsimp [GConvexChord.r4]; linarith [upper_four_div]
  have h5 : wuUpperCoefficient 5 ≤ GConvexChord.r5 := by
    dsimp [GConvexChord.r5]; linarith [upper_five_div]
  have h4' := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 5-u by linarith [hu.2])
  have h5' := mul_le_mul_of_nonneg_left h5 (show 0 ≤ u-4 by linarith [hu.1])
  dsimp [correctedUpper] at h
  dsimp [GConvexChord.m,GConvexChord.C]
  nlinarith

theorem segment_domain {t : ℝ} (ht : t ∈ Icc (c 5) (c 4)) :
    0 < t ∧ 0 < 1/2-t ∧ (1/2-t)/a ∈ Icc (4 : ℝ) 5 := by
  have hg := GConvexChord.geometry
  refine ⟨hg.1.trans_le (hg.2.1.trans ht.1), ?_, ?_⟩
  · linarith [ht.2,hg.2.2.2.1,hg.2.2.2.2]
  · constructor
    · apply (le_div_iff₀ hg.1).2
      have hh : t ≤ 1/2-4*a := ht.2
      linarith
    · apply (div_le_iff₀ hg.1).2
      have hh : 1/2-5*a ≤ t := ht.1
      linarith

theorem pointwise_joint_exact {t : ℝ} (ht : t ∈ Icc (c 5) (c 4)) :
    ClassicalSingleBounds.g t+(c 4-t)*(t-c 5)/(144*a^2*t*(1/2-t)) ≤
      GConvexChord.majorant t := by
  obtain ⟨ht0,hd,hu⟩ := segment_domain ht
  have ha := GConvexChord.geometry.1.ne'
  have h := div_le_div_of_nonneg_right (upper_quadratic_chord hu) (mul_pos ht0 hd).le
  have hid : (GConvexChord.m*((1/2-t)/a)+GConvexChord.C-
      ((1/2-t)/a-4)*(5-(1/2-t)/a)/144)/(t*(1/2-t)) =
      GConvexChord.majorant t-(c 4-t)*(t-c 5)/(144*a^2*t*(1/2-t)) := by
    rw [show c 4 = 1/2-4*a from rfl, show c 5 = 1/2-5*a from rfl]
    dsimp [GConvexChord.majorant]
    have hd2 : 1-t*2 ≠ 0 := by intro hzero; apply hd.ne'; linarith
    field_simp [ha,ht0.ne',hd.ne',hd2]
    ring_nf
    field_simp [hd2]
    ring
  rw [hid] at h
  change wuUpperCoefficient ((1/2-t)/a)/(t*(1/2-t)) + _ ≤ _
  linarith only [h]

noncomputable def deficit (t : ℝ) : ℝ := (c 4-t)*(t-c 5)/(9*a^2)

theorem deficit_nonneg {t : ℝ} (ht : t ∈ Icc (c 5) (c 4)) : 0 ≤ deficit t := by
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1))
    (mul_nonneg (by norm_num) (sq_nonneg a))

theorem pointwise_joint {t : ℝ} (ht : t ∈ Icc (c 5) (c 4)) :
    ClassicalSingleBounds.g t+deficit t ≤ GConvexChord.majorant t := by
  obtain ⟨ht0,hd,_⟩ := segment_domain ht
  have ha := GConvexChord.geometry.1
  have hp : 0 ≤ (c 4-t)*(t-c 5) :=
    mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1)
  have hden : 0 < 144*a^2*t*(1/2-t) := by positivity
  have hquad : t*(1/2-t) ≤ (1/16 : ℝ) := by nlinarith [sq_nonneg (t-1/4)]
  have hscale := mul_le_mul_of_nonneg_left hquad (show 0 ≤ 144*a^2 by positivity)
  have hdle : 144*a^2*t*(1/2-t) ≤ 9*a^2 := by nlinarith only [hscale]
  have hgain : deficit t ≤ (c 4-t)*(t-c 5)/(144*a^2*t*(1/2-t)) :=
    div_le_div_of_nonneg_left hp hden hdle
  linarith only [hgain,pointwise_joint_exact ht]

end Wu2008DoubleSieve.GCurvatureChord

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.BaseRecurrencePrimitives

namespace Wu2008DoubleSieve.BaseRecurrenceLower

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

open scoped Interval

noncomputable def Q (v : ℝ) : ℝ := v^2/18-(2/3)*v+2*log v

noncomputable def P (j C d v : ℝ) : ℝ := d*v+(C-j*d)*log v

theorem P_derivative (j C d : ℝ) {v : ℝ} (hv : v ≠ 0) :
    HasDerivAt (P j C d) ((C+d*(v-j))/v) v := by
  have h := ((hasDerivAt_id v).const_mul d).add
    ((hasDerivAt_log hv).const_mul (C-j*d))
  convert h using 1 <;> first | rfl | (field_simp; ring)

theorem P_difference (j C d : ℝ) {l r : ℝ} (hl : l ≠ 0) (hr : r ≠ 0) :
    P j C d r-P j C d l = d*(r-l)+(C-j*d)*log (r/l) := by
  rw [log_div hr hl]
  unfold P
  ring

theorem lower_four_value : wuLowerCoefficient 4 = log 3 := by
  convert jr1965f_normalized_firstInterval (s := 4) (by norm_num) le_rfl using 1 <;>
    norm_num [wuLowerCoefficient]

end Wu2008DoubleSieve.BaseRecurrenceLower

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.BaseRecurrenceCount

namespace Wu2008DoubleSieve.BaseRecurrenceLower

open Real SharpLogRecurrence

noncomputable def exactBalance : ℝ :=
  98697095732325861981554436884516820894316954154236270988608761224410668869899 /
    57260466202464827763752800279172533130654742579192222367595883791237146875000

end Wu2008DoubleSieve.BaseRecurrenceLower

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FourLogAffineBalance

namespace Wu2008DoubleSieve.FourLogAffine

open Real SharpLogRecurrence

noncomputable def exactBalance : ℝ :=
  288456083195586583790899322687285842234658473180999635023085472022915921575183506917007091716155912856260159579815615057319182399/
  152174190298990431806451667401428618834322333713124409151916978175574505808897245998894167417357371174161313587946603801600000000

end Wu2008DoubleSieve.FourLogAffine

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.UnroundedCoefficientCount

namespace Wu2008DoubleSieve.UnroundedPayments

open Real

noncomputable def exactBalance : ℝ :=
  670722682979739294230518720643049159328852986728990752562220147372995382606701570798320654096424989761665931006304407589588523165449801883309441056040137794846920977734446746355831/
  325760824883814642339829488763961472006012999653215624059333105340134159003379834806075025954975306213913614508559371090525830321724955337904232996626742229237539242937830400000000

end Wu2008DoubleSieve.UnroundedPayments

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.GConvexChordCount

namespace Wu2008DoubleSieve.GConvexChord

open Real SharpLogRecurrence

open VariableGIntegral (a s c logCoefficient linearCoefficient)

noncomputable def rationalG : ℝ :=
  (8/a)*(42823/151875)*upperLog (c 5/a)+
    8*((m/a+2*C)*upperLog (c 4/c 5)+2*C*upperLog (5/4))+
    8*(logCoefficient*upperLog (s/c 4)+linearCoefficient*(s-c 4)-
      (s^2-(c 4)^2)/(24*a^3)+11*upperLog (4/3))+8*upperLog (6*a/s)

theorem full_G_rational :
    SingleUpperClassicalLimit.Glin (1/3)+SingleUpperClassicalLimit.Glin s ≤ rationalG := by
  have h := full_G_upper
  rw [VariableGIntegral.endpoint] at h
  have h1 := log_upper (t := c 5/a)
    (by norm_num [c,SharpSingleBalance.c,SharpSingleBalance.a,a,truncatedSixthLowerAlpha])
  have h2 := log_upper (t := c 4/c 5)
    (by norm_num [c,SharpSingleBalance.c,SharpSingleBalance.a,truncatedSixthLowerAlpha])
  have h3 := log_upper (t := s/c 4)
    (by norm_num [s,c,SharpSingleBalance.c,SharpSingleBalance.a,truncatedSixthLowerAlpha,truncatedSixthLowerSigma])
  have h4 := log_upper (t := (4/3 : ℝ)) (by norm_num)
  have h5 := log_upper (t := 6*a/s)
    (by norm_num [s,a,truncatedSixthLowerAlpha,truncatedSixthLowerSigma])
  have h6 := log_upper (t := (5/4 : ℝ)) (by norm_num)
  unfold rationalG endpoint at *
  norm_num [m,C,r4,r5,logCoefficient,linearCoefficient,a,truncatedSixthLowerAlpha] at h h1 h5 ⊢
  linarith

noncomputable def exactBalance : ℝ :=
  UnroundedPayments.exactBalance+33485718377/190855389375

noncomputable def exactQuarter : ℝ := exactBalance/4

end Wu2008DoubleSieve.GConvexChord

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SixthReciprocalCount

namespace Wu2008DoubleSieve.SixthReciprocalCorrection

open Real SharpLogRecurrence

noncomputable def exactBalance : ℝ := GConvexChord.exactBalance+
  1609168471475952604903444376820277244537532780965684646396726475412762/8973226984304932235772272497178442189932542751246851968056677532004417

noncomputable def exactQuarter : ℝ := exactBalance/4

end Wu2008DoubleSieve.SixthReciprocalCorrection

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SixthLogCubicKernel

namespace Wu2008DoubleSieve.SixthLogCubicCorrection

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence SharpMassBalance

open PositiveSixthFTC DynamicSixthEnvelope

open scoped Interval

noncomputable def logCubicKernel (x y : ℝ) : ℝ :=
  (2/3)*(lam-x-y)^3*SixthReciprocalCorrection.cubic (1/2-x-y)^2/(x*y)

noncomputable def d0 (x : ℝ) : ℝ := -32+512*x-2304*x^2+4096*x^3

noncomputable def d1 (x : ℝ) : ℝ := 512-4608*x+12288*x^2

noncomputable def d2 (x : ℝ) : ℝ := -2304+12288*x

noncomputable def d3 : ℝ := 4096

noncomputable def Q0 (x : ℝ) : ℝ := (d0 x)*(d0 x)

noncomputable def Q1 (x : ℝ) : ℝ := (d0 x)*(d1 x)+(d1 x)*(d0 x)

noncomputable def Q2 (x : ℝ) : ℝ := (d0 x)*(d2 x)+(d1 x)*(d1 x)+(d2 x)*(d0 x)

noncomputable def Q3 (x : ℝ) : ℝ := (d0 x)*(d3)+(d1 x)*(d2 x)+(d2 x)*(d1 x)+(d3)*(d0 x)

noncomputable def Q4 (x : ℝ) : ℝ := (d1 x)*(d3)+(d2 x)*(d2 x)+(d3)*(d1 x)

noncomputable def Q5 (x : ℝ) : ℝ := (d2 x)*(d3)+(d3)*(d2 x)

noncomputable def Q6 (_x : ℝ) : ℝ := (d3)*(d3)

noncomputable def A0 (x : ℝ) : ℝ := (1)*(lam-x)^3*Q0 x

noncomputable def A1 (x : ℝ) : ℝ := (1)*(lam-x)^3*Q1 x+(-3)*(lam-x)^2*Q0 x

noncomputable def A2 (x : ℝ) : ℝ := (1)*(lam-x)^3*Q2 x+(-3)*(lam-x)^2*Q1 x+(3)*(lam-x)^1*Q0 x

noncomputable def A3 (x : ℝ) : ℝ := (1)*(lam-x)^3*Q3 x+(-3)*(lam-x)^2*Q2 x+(3)*(lam-x)^1*Q1 x+(-1)*(lam-x)^0*Q0 x

noncomputable def A4 (x : ℝ) : ℝ := (1)*(lam-x)^3*Q4 x+(-3)*(lam-x)^2*Q3 x+(3)*(lam-x)^1*Q2 x+(-1)*(lam-x)^0*Q1 x

noncomputable def A5 (x : ℝ) : ℝ := (1)*(lam-x)^3*Q5 x+(-3)*(lam-x)^2*Q4 x+(3)*(lam-x)^1*Q3 x+(-1)*(lam-x)^0*Q2 x

noncomputable def A6 (x : ℝ) : ℝ := (1)*(lam-x)^3*Q6 x+(-3)*(lam-x)^2*Q5 x+(3)*(lam-x)^1*Q4 x+(-1)*(lam-x)^0*Q3 x

noncomputable def A7 (x : ℝ) : ℝ := (-3)*(lam-x)^2*Q6 x+(3)*(lam-x)^1*Q5 x+(-1)*(lam-x)^0*Q4 x

noncomputable def A8 (x : ℝ) : ℝ := (3)*(lam-x)^1*Q6 x+(-1)*(lam-x)^0*Q5 x

noncomputable def A9 (x : ℝ) : ℝ := (-1)*(lam-x)^0*Q6 x

theorem numerator_expansion (x y : ℝ) :
    (lam-x-y)^3*SixthReciprocalCorrection.cubic (1/2-x-y)^2 = A0 x*y^0+A1 x*y^1+A2 x*y^2+A3 x*y^3+A4 x*y^4+A5 x*y^5+A6 x*y^6+A7 x*y^7+A8 x*y^8+A9 x*y^9 := by
  unfold SixthReciprocalCorrection.cubic A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 Q0 Q1 Q2 Q3 Q4 Q5 Q6 d0 d1 d2 d3
  ring

noncomputable def polynomialPart (x y : ℝ) : ℝ := A1 x*y^1/1+A2 x*y^2/2+A3 x*y^3/3+A4 x*y^4/4+A5 x*y^5/5+A6 x*y^6/6+A7 x*y^7/7+A8 x*y^8/8+A9 x*y^9/9

noncomputable def innerPrimitive (x y : ℝ) : ℝ := (2/(3*x))*(A0 x*log y+polynomialPart x y)

noncomputable def movingLogCubic (x : ℝ) : ℝ := innerPrimitive x (lam-x)-innerPrimitive x b

theorem inner_derivative {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    HasDerivAt (innerPrimitive x) (logCubicKernel x y) y := by
  have hi := hasDerivAt_id y
  have h := (((((((((((hasDerivAt_log hy).const_mul (A0 x)).add (((hi.pow 1).const_mul (A1 x)).div_const 1)).add (((hi.pow 2).const_mul (A2 x)).div_const 2)).add (((hi.pow 3).const_mul (A3 x)).div_const 3)).add (((hi.pow 4).const_mul (A4 x)).div_const 4)).add (((hi.pow 5).const_mul (A5 x)).div_const 5)).add (((hi.pow 6).const_mul (A6 x)).div_const 6)).add (((hi.pow 7).const_mul (A7 x)).div_const 7)).add (((hi.pow 8).const_mul (A8 x)).div_const 8)).add (((hi.pow 9).const_mul (A9 x)).div_const 9)).const_mul (2/(3*x))
  convert h using 1 <;> first
  | (funext t; dsimp [innerPrimitive,polynomialPart]; ring)
  | (unfold logCubicKernel; rw [mul_assoc (2/3),numerator_expansion]; dsimp; field_simp [hx,hy]; ring)

theorem inner_integrable {x : ℝ} (hx : x ∈ Icc a b) :
    IntervalIntegrable (logCubicKernel x) volume b (lam-x) := by
  apply ContinuousOn.intervalIntegrable
  have hn (y : ℝ) (hy : y ∈ uIcc b (lam-x)) : x*y ≠ 0 := by
    rw [uIcc_of_le (moving_geometry hx).1] at hy
    exact mul_ne_zero (geometry.1.trans_le hx.1).ne' (geometry.2.2.1.trans_le hy.1).ne'
  have hden : Continuous (fun y : ℝ => x * y) :=
    (continuous_const (y := x)).mul continuous_id
  have harg : Continuous (fun y : ℝ => 1 / 2 - x - y) :=
    continuous_const.sub continuous_id
  have hcubic : Continuous SixthReciprocalCorrection.cubic := by
    unfold SixthReciprocalCorrection.cubic
    fun_prop
  have hfactor : Continuous (fun y : ℝ => (2 / 3) * (lam - x - y) ^ 3) :=
    continuous_const.mul ((continuous_const (y := lam - x)).sub continuous_id |>.pow 3)
  exact (hfactor.mul ((hcubic.comp harg).pow 2)).continuousOn.div hden.continuousOn hn

theorem inner_ftc {x : ℝ} (hx : x ∈ Icc a b) :
    (∫ y in b..lam-x, logCubicKernel x y) = movingLogCubic x := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (inner_integrable hx)
  intro y hy
  rw [uIcc_of_le (moving_geometry hx).1] at hy
  exact inner_derivative (geometry.1.trans_le hx.1).ne' (geometry.2.2.1.trans_le hy.1).ne'

end Wu2008DoubleSieve.SixthLogCubicCorrection

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SixthLogCubicPayment

namespace Wu2008DoubleSieve.SixthLogCubicCorrection

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence SharpMassBalance

open PositiveSixthFTC DynamicSixthEnvelope

open scoped Interval

noncomputable def e : ℝ := lam+b

noncomputable def rationalLogCubic (x : ℝ) : ℝ :=
  (2/(3*x))*(A0 x*lowerLog ((lam-x)/b)+polynomialPart x (lam-x)-polynomialPart x b)

noncomputable def q0 : ℝ := -34977403155419255189042940963244903961610962432/38368580693536798577332675155578918798481915

noncomputable def q1 : ℝ := -214221816325402140730911264632619927377408/93572090472308510515562209708686451905

noncomputable def q2 : ℝ := 812292382566199175660761589977742336/293400871285198519123973369823645

noncomputable def q3 : ℝ := -125342479873502637947705580044288/2146610511228323754757233045

noncomputable def q4 : ℝ := 4324247250000075208216150016/15705259042795441610445

noncomputable def q5 : ℝ := -14138871702942956797952/12767164291546205

noncomputable def q6 : ℝ := 15300362145667514368/5884734164715

noncomputable def q7 : ℝ := -54440650866688/14351505

noncomputable def q8 : ℝ := 1715470336/945

noncomputable def initialLogCoefficient : ℝ := -1515813146569538574569986921474813463731849425088084000017583/8179661338138488581857949777491610681239341857085553248569745

noncomputable def terminalLogCoefficient : ℝ := 4009063088239887948863108734744184983469951171875/8374156592846617114099166598330573732498962403

noncomputable def poleTwo : ℝ := -6363419900039733359736107668567009642578125000/321802560277279528448780310767833264934980647

noncomputable def poleThree : ℝ := 1570182337419041757322561281984765625000000/4122082291824374011966717076120734521614601

theorem partial_fractions {x : ℝ} (hx : x ≠ 0) (he : e-x ≠ 0) :
    rationalLogCubic x = q0+q1*x^1+q2*x^2+q3*x^3+q4*x^4+q5*x^5+q6*x^6+q7*x^7+q8*x^8+
      initialLogCoefficient/x+terminalLogCoefficient/(e-x)+poleTwo/(e-x)^2+poleThree/(e-x)^3 := by
  have hb : b ≠ 0 := geometry.2.2.1.ne'
  have heq : lam-x+b ≠ 0 := by intro h; apply he; dsimp [e]; linarith
  unfold rationalLogCubic lowerLog polynomialPart A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 Q0 Q1 Q2 Q3 Q4 Q5 Q6 d0 d1 d2 d3
  field_simp [hx,hb,heq,he]
  norm_num [q0,q1,q2,q3,q4,q5,q6,q7,q8,initialLogCoefficient,terminalLogCoefficient,poleTwo,poleThree,
    e,lam,a,b,truncatedSixthLowerAlpha,truncatedSixthLowerBeta]
  ring

noncomputable def polynomialPrimitive (x : ℝ) : ℝ := q0*x^1/1+q1*x^2/2+q2*x^3/3+q3*x^4/4+q4*x^5/5+q5*x^6/6+q6*x^7/7+q7*x^8/8+q8*x^9/9

noncomputable def outerPrimitive (x : ℝ) : ℝ :=
  polynomialPrimitive x+initialLogCoefficient*log x-terminalLogCoefficient*log (e-x)+
    poleTwo/(e-x)+poleThree/(2*(e-x)^2)

theorem outer_derivative {x : ℝ} (hx : x ≠ 0) (he : e-x ≠ 0) :
    HasDerivAt outerPrimitive (rationalLogCubic x) x := by
  rw [partial_fractions hx he]
  have hi := hasDerivAt_id x
  have hd := (hasDerivAt_const x e).sub hi
  have hp := (((((((((((hi.pow 1).const_mul q0).div_const 1).add (((hi.pow 2).const_mul q1).div_const 2)).add (((hi.pow 3).const_mul q2).div_const 3)).add (((hi.pow 4).const_mul q3).div_const 4)).add (((hi.pow 5).const_mul q4).div_const 5)).add (((hi.pow 6).const_mul q5).div_const 6)).add (((hi.pow 7).const_mul q6).div_const 7)).add (((hi.pow 8).const_mul q7).div_const 8)).add (((hi.pow 9).const_mul q8).div_const 9))
  have h := ((((hp.add ((hasDerivAt_log hx).const_mul initialLogCoefficient)).sub
    ((hd.log he).const_mul terminalLogCoefficient)).add
    ((hasDerivAt_const x poleTwo).div hd he)).add
    ((hasDerivAt_const x poleThree).div ((hd.pow 2).const_mul 2) (by exact mul_ne_zero (by norm_num) (pow_ne_zero 2 he))))
  convert h using 1 <;> first
  | rfl
  | (dsimp; field_simp [hx,he]; ring)

theorem denominators {x : ℝ} (hx : x ∈ Icc a b) : x ≠ 0 ∧ e-x ≠ 0 := by
  have hd := RationalMovingSixth.denominators hx
  exact ⟨hd.1,hd.2.2⟩

theorem rationalLogCubic_integrable : IntervalIntegrable rationalLogCubic volume a b := by
  apply ContinuousOn.intervalIntegrable
  have hn (x : ℝ) (hx : x ∈ uIcc a b) := denominators (uIcc_of_le geometry.2.1 ▸ hx)
  have hi : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc a b) := continuousOn_id.inv₀ (fun x hx => (hn x hx).1)
  have he : ContinuousOn (fun x : ℝ => (e-x)⁻¹) (uIcc a b) :=
    (continuousOn_const.sub continuousOn_id).inv₀ (fun x hx => (hn x hx).2)
  have hp (q : ℝ) (n : ℕ) : Continuous (fun x : ℝ => q * x ^ n) :=
    continuous_const.mul (continuous_id.pow n)
  have hpoly : Continuous (fun x : ℝ =>
      q0 + q1*x^1 + q2*x^2 + q3*x^3 + q4*x^4 + q5*x^5 + q6*x^6 + q7*x^7 + q8*x^8) :=
    (((((((continuous_const.add (hp q1 1)).add (hp q2 2)).add (hp q3 3)).add
      (hp q4 4)).add (hp q5 5)).add (hp q6 6)).add (hp q7 7)).add (hp q8 8)
  have hc : ContinuousOn (fun x : ℝ => q0+q1*x^1+q2*x^2+q3*x^3+q4*x^4+q5*x^5+q6*x^6+q7*x^7+q8*x^8+
      initialLogCoefficient/x+terminalLogCoefficient/(e-x)+poleTwo/(e-x)^2+poleThree/(e-x)^3) (uIcc a b) := by
    simp only [div_eq_mul_inv, ← inv_pow]
    exact (((hpoly.continuousOn.add (continuousOn_const.mul hi)).add
      (continuousOn_const.mul he)).add (continuousOn_const.mul (he.pow 2))).add
      (continuousOn_const.mul (he.pow 3))
  apply hc.congr
  intro x hx
  exact partial_fractions (hn x hx).1 (hn x hx).2

theorem outer_ftc : (∫ x in a..b, rationalLogCubic x) = outerPrimitive b-outerPrimitive a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ rationalLogCubic_integrable
  intro x hx
  have hd := denominators (uIcc_of_le geometry.2.1 ▸ hx)
  exact outer_derivative hd.1 hd.2

noncomputable def rationalEndpointPart : ℝ := polynomialPrimitive b-polynomialPrimitive a+
  poleTwo*(1/(e-b)-1/(e-a))+(poleThree/2)*(1/(e-b)^2-1/(e-a)^2)

theorem endpoint_exact : 4*(outerPrimitive b-outerPrimitive a) = 4*(rationalEndpointPart+
    initialLogCoefficient*log (b/a)+terminalLogCoefficient*log ((e-a)/(e-b))) := by
  have he1 : e-a ≠ 0 := (denominators (left_mem_Icc.mpr geometry.2.1)).2
  have he2 : e-b ≠ 0 := (denominators (right_mem_Icc.mpr geometry.2.1)).2
  rw [log_div geometry.2.2.1.ne' geometry.1.ne',log_div he1 he2]
  unfold outerPrimitive rationalEndpointPart
  field_simp [he1,he2]
  ring

end Wu2008DoubleSieve.SixthLogCubicCorrection

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SixthLogCubicCount

namespace Wu2008DoubleSieve.SixthLogCubicCorrection

open Real SharpLogRecurrence

noncomputable def exactBalance : ℝ := SixthReciprocalCorrection.exactBalance+
  1187400847683322048386560078365256261041294877546103876976007289970830388271148310198906709618961179/7545885901676678275919158598554354710005799650469246322063206213824795976825339983586567540013665636

noncomputable def exactQuarter : ℝ := exactBalance/4

end Wu2008DoubleSieve.SixthLogCubicCorrection

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.RetainedSixthDensity

namespace Wu2008DoubleSieve.RetainedSixthDensity

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open FixedCoefficientScalarEnclosure FixedCoefficientUpperEnclosure

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

open scoped Interval

noncomputable def lam : ℝ := 1/2-2*a

noncomputable def m : ℝ := lam-b

noncomputable def zmax : ℝ := 1/2-a-b

noncomputable def error : ℝ := (zmax/a-4)^3/36

noncomputable def chord (l r t : ℝ) : ℝ := (l+r-t)/(l*r)

theorem moving_geometry {x : ℝ} (hx : x ∈ Icc a b) : b ≤ lam-x ∧ lam-x ≤ s :=
  DynamicSixthEnvelope.moving_geometry hx

noncomputable def principal (x y : ℝ) : ℝ :=
  (lam-x-y)*(x+y-b)/(2*a^2*m)+error/(2*a)

noncomputable def correction (x y : ℝ) : ℝ :=
  (lam-x-y)^3/(3*a*m*zmax^2)

noncomputable def polynomial (x y : ℝ) : ℝ :=
  principal x y*chord a b x*chord b s y-correction x y/(b*s)

end Wu2008DoubleSieve.RetainedSixthDensity

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.RefinedRetainedDensity

namespace Wu2008DoubleSieve.RefinedRetainedDensity

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open FixedCoefficientUpperEnclosure

open RetainedSixthDensity (lam m zmax error correction moving_geometry)

open scoped Interval

noncomputable def reciprocalUpper (l r t : ℝ) : ℝ :=
  RetainedSixthDensity.chord l r t-(t-l)*(r-t)/(l*r^2)

noncomputable def reciprocalLower (r t : ℝ) : ℝ := (2*r-t)/r^2

noncomputable def principal (x y : ℝ) : ℝ :=
  (lam-x-y)/(2*a)*reciprocalUpper a m (1/2-a-x-y)+error/(2*a)

noncomputable def polynomial (x y : ℝ) : ℝ :=
  principal x y*reciprocalUpper a b x*reciprocalUpper b s y-
    correction x y*reciprocalLower b x*reciprocalLower s y

end Wu2008DoubleSieve.RefinedRetainedDensity

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.BaseUpperSplitRecurrence

namespace Wu2008DoubleSieve.BaseUpperSplitRecurrence

open Real Set MeasureTheory ClassicalAnalyticLeaves SharpLogRecurrence

open FixedCoefficientUpperEnclosure

open scoped Interval

noncomputable def newBase : ℝ :=
  24*(203/144+311/1080+(42823/151875)*(1/(2*a)-6))+
  8*(11/10+(1/(2*b)-4)/3)

end Wu2008DoubleSieve.BaseUpperSplitRecurrence

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixPsiActualCount

namespace Wu2008DoubleSieve.HighSixPsiMother

open Real SingleUpperClassicalLimit

open TruncatedElevenClassicalCountLower

noncomputable def psiCoefficient (δ : ℝ) : ℝ :=
  24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
    8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) + fifthPairFlin +
    truncatedSixthLowerF6lin + 47/481250 -
    Gdelta δ (1/3) - Gdelta δ truncatedSixthLowerSigma +
    4*firstFunctionalGainPsi δ HighSix.s HighSix.S*HighSix.primeIntegral δ - 8*J9 -
    16*SeventhEighth.J7 - 8*SeventhEighth.J8 -
    8*FourRoughClosedMass.I10 - 8*FourRoughClosedMass.I11

end Wu2008DoubleSieve.HighSixPsiMother

end
