import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart099

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: W13WeightedMoments

noncomputable section

open Real Set MeasureTheory Wu2008DoubleSieve

open FourRoughClosedMass SharpLogRecurrence

namespace WuTarget.W13

def cut : ℝ := 1/10

def h : ℝ := lowerLog (beta/cut)

def d : ℝ := lowerLog (cut/alpha)

def k : ℝ := alpha/(1-alpha)

def tail (n : ℕ) (x : ℝ) : ℝ := (log beta-log x)^n/x

def moment (n : ℕ) : ℝ :=
  (36/5)*(∫ x in alpha..cut, tail n x/(1-x))+
    8*(∫ x in cut..beta, tail n x)

def momentUpper (n : ℕ) : ℝ :=
  8*FourLogAffine.u^(n+1)/(n+1)-8*k*h^n*d^2/2

theorem geometry :
    0 < alpha ∧ alpha ≤ cut ∧ cut ≤ beta ∧ cut < 1 := by
  norm_num [alpha, beta, cut, truncatedSixthLowerAlpha, truncatedSixthLowerBeta]

theorem fixed_lower_logs :
    0 < h ∧ h ≤ log beta-log cut ∧
    0 < d ∧ d ≤ log cut-log alpha ∧ 0 < k := by
  have hc : 0 < cut := geometry.1.trans_le geometry.2.1
  have hb : 0 < beta := hc.trans_le geometry.2.2.1
  have hh := log_lower ((le_div_iff₀ hc).mpr (by simpa using geometry.2.2.1))
  have hd := log_lower ((le_div_iff₀ geometry.1).mpr (by simpa using geometry.2.1))
  rw [log_div hb.ne' hc.ne'] at hh
  rw [log_div hc.ne' geometry.1.ne'] at hd
  refine ⟨?_, hh, ?_, hd, ?_⟩ <;>
    norm_num [h, d, k, lowerLog, cut, alpha, beta,
      truncatedSixthLowerAlpha, truncatedSixthLowerBeta]

theorem tail_continuousOn (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (tail n) (uIcc a b) := by
  have hx : ∀ x ∈ uIcc a b, x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact (ha.trans_le hx.1).ne'
  exact ((continuousOn_const.sub (continuousOn_id.log hx)).pow n).div
    continuousOn_id hx

theorem weighted_tail_integrable (n : ℕ) :
    IntervalIntegrable (fun x => tail n x/(1-x)) volume alpha cut := by
  apply ContinuousOn.intervalIntegrable
  apply (tail_continuousOn n geometry.1 geometry.2.1).div (by fun_prop)
  intro x hx
  rw [uIcc_of_le geometry.2.1] at hx
  linarith [hx.2, geometry.2.2.2]

theorem original_weight_discount {x : ℝ} (hx : x ∈ Icc alpha cut) :
    k*(log cut-log x) ≤ (cut-x)/(1-x) := by
  have hx0 := geometry.1.trans_le hx.1
  have hc0 := hx0.trans_le hx.2
  have hax : 0 < 1-alpha := by linarith [geometry.2.1, geometry.2.2.2]
  have hxx : 0 < 1-x := by linarith [hx.2, geometry.2.2.2]
  have hl0 : 0 ≤ log cut-log x := sub_nonneg.mpr (log_le_log hx0 hx.2)
  have hl : log cut-log x ≤ (cut-x)/x := by
    have hh := log_le_sub_one_of_pos (div_pos hc0 hx0)
    rw [log_div hc0.ne' hx0.ne'] at hh
    convert hh using 1
    field_simp
  have hk : k ≤ x/(1-x) := by
    unfold k
    apply (div_le_div_iff₀ hax hxx).mpr
    nlinarith only [hx.1]
  calc
    _ ≤ (x/(1-x))*(log cut-log x) := mul_le_mul_of_nonneg_right hk hl0
    _ ≤ (x/(1-x))*((cut-x)/x) :=
      mul_le_mul_of_nonneg_left hl (div_nonneg hx0.le hxx.le)
    _ = _ := by field_simp

theorem small_pointwise (n : ℕ) {x : ℝ} (hx : x ∈ Icc alpha cut) :
    (36/5)*(tail n x/(1-x))+
      (8*k*h^n)*(log cut-log x)/x ≤ 8*tail n x := by
  have hx0 := geometry.1.trans_le hx.1
  have hl0 : 0 ≤ log cut-log x := sub_nonneg.mpr (log_le_log hx0 hx.2)
  have hh : h ≤ log beta-log x :=
    fixed_lower_logs.2.1.trans (by linarith only [hl0])
  have hhpow := pow_le_pow_left₀ fixed_lower_logs.1.le hh n
  have htail0 : 0 ≤ tail n x :=
    div_nonneg (pow_nonneg (fixed_lower_logs.1.le.trans hh) n) hx0.le
  have h1 := mul_le_mul_of_nonneg_right (original_weight_discount hx) htail0
  have h2 := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hhpow hx0.le)
    (mul_nonneg fixed_lower_logs.2.2.2.2.le hl0)
  have he : (36/5)*(tail n x/(1-x)) =
      8*tail n x-8*((cut-x)/(1-x))*tail n x := by
    have hn : 1-x ≠ 0 := by linarith [hx.2, geometry.2.2.2]
    unfold cut
    field_simp
    ring
  rw [he]
  dsimp only [tail] at h1 h2 ⊢
  ring_nf at h1 h2 ⊢
  linarith only [h1, h2]

theorem moment_upper (n : ℕ) : moment n ≤ momentUpper n := by
  have hc0 := geometry.1.trans_le geometry.2.1
  have hs := (tail_continuousOn n geometry.1 geometry.2.1).intervalIntegrable (μ := volume)
  have ht := (tail_continuousOn n hc0 geometry.2.2.1).intervalIntegrable (μ := volume)
  have hdI := FourLogAffine.tail_integrable
    (C := 8*k*h^n) geometry.1 geometry.2.1 1
  have hi := intervalIntegral.integral_mono_on geometry.2.1
    ((weighted_tail_integrable n).const_mul (36/5) |>.add hdI)
    (hs.const_mul 8) (fun x hx => by
      simpa only [pow_one] using small_pointwise n hx)
  rw [intervalIntegral.integral_add
    ((weighted_tail_integrable n).const_mul (36/5)) hdI,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ClassicalLogFourBounds.integral_log_tail geometry.1 geometry.2.1 1] at hi
  have hadj := intervalIntegral.integral_add_adjacent_intervals hs ht
  have hfull := ClassicalLogFourBounds.integral_log_tail
    (C := (1 : ℝ)) geometry.1 (geometry.2.1.trans geometry.2.2.1) n
  simp only [one_mul] at hfull
  change (∫ x in alpha..beta, tail n x) = _ at hfull
  have hdpow := pow_le_pow_left₀ fixed_lower_logs.2.2.1.le
    fixed_lower_logs.2.2.2.1 2
  have hpay := mul_le_mul_of_nonneg_left hdpow
    (show 0 ≤ 8*k*h^n from by
      have hk := fixed_lower_logs.2.2.2.2
      have hh := fixed_lower_logs.1
      positivity)
  have hu := pow_le_pow_left₀ ClassicalLogFourBounds.log_caps.1
    FourLogAffine.fixed_log_bounds.2.2.1 (n+1)
  have hupper := div_le_div_of_nonneg_right hu
    (show (0 : ℝ) ≤ (n : ℝ)+1 by positivity)
  unfold moment momentUpper
  unfold ClassicalLogFourBounds.tailLog at hupper
  norm_num only [Nat.cast_one, one_add_one_eq_two] at hi
  rw [hfull] at hadj
  ring_nf at hi hadj hpay hupper ⊢
  linarith only [hi, hadj, hpay, hupper]

end WuTarget.W13

end

end

section

-- Source: W13OriginalPairUpper

noncomputable section

open Real Set MeasureTheory Wu2008DoubleSieve

open FourRoughClosedMass Wu08OriginalFourWeights

namespace WuTarget.W13

def c0Upper : ℝ := 1/alpha-FourLogAffine.l/beta

def a2 : ℝ := (4/7)*FourLogAffine.w*c0Upper/2

def a3 : ℝ := (4/7)*(c0Upper/6+FourLogAffine.w/(3*beta))

def a4 : ℝ := (4/7)/(8*beta)

def profile (x : ℝ) : ℝ := a2*tail 2 x+a3*tail 3 x+a4*tail 4 x

def pairUpper : ℝ := a2*momentUpper 2+a3*momentUpper 3+a4*momentUpper 4

theorem coefficients_positive : 0 < c0Upper ∧ 0 < a2 ∧ 0 < a3 ∧ 0 < a4 := by
  norm_num [c0Upper, a2, a3, a4, FourLogAffine.l, FourLogAffine.w,
    SharpLogRecurrence.lowerLog, SharpLogRecurrence.upperLog,
    alpha, beta, lam, truncatedSixthLowerAlpha, truncatedSixthLowerBeta,
    truncatedSixthLowerLambda]

theorem C0_le_upper : FourLogAffine.C0 ≤ c0Upper := by
  have hb := geometry.1.trans_le (geometry.2.1.trans geometry.2.2.1)
  exact sub_le_sub_left
    (div_le_div_of_nonneg_right FourLogAffine.fixed_log_bounds.2.1 hb.le) _

theorem outer_pair_upper {x : ℝ} (hx : x ∈ Icc alpha beta) :
    regularOuter10 x+regularOuter11 x ≤ profile x := by
  have hx0 := geometry.1.trans_le hx.1
  have hb := geometry.1.trans_le (geometry.2.1.trans geometry.2.2.1)
  have hE := FourLogAffine.ell_nonneg hx.1 hx.2
  have hC := FourLogAffine.C0_pos
  have hW := ClassicalLogFourBounds.log_caps.2.2.1
  have hw := hW.trans FourLogAffine.fixed_log_bounds.2.2.2.2
  have h3 := mul_le_mul_of_nonneg_right C0_le_upper (pow_nonneg hE 3)
  have h2 := mul_le_mul_of_nonneg_right C0_le_upper (pow_nonneg hE 2)
  have hten :
      (4/7)*(FourLogAffine.C0*FourLogAffine.ell x^3/6+
        FourLogAffine.ell x^4/(8*beta))/x ≤
      (4/7)*(c0Upper*FourLogAffine.ell x^3/6+
        FourLogAffine.ell x^4/(8*beta))/x := by
    apply div_le_div_of_nonneg_right _ hx0.le
    linarith only [h3]
  have hbracket :
      FourLogAffine.C0*FourLogAffine.ell x^2/2+
        FourLogAffine.ell x^3/(3*beta) ≤
      c0Upper*FourLogAffine.ell x^2/2+
        FourLogAffine.ell x^3/(3*beta) := by linarith only [h2]
  have hbracket0 :
      0 ≤ FourLogAffine.C0*FourLogAffine.ell x^2/2+
        FourLogAffine.ell x^3/(3*beta) := by positivity
  have heleven := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (mul_le_mul FourLogAffine.fixed_log_bounds.2.2.2.2 hbracket hbracket0 hw)
      (show (0 : ℝ) ≤ 4/7 by norm_num)) hx0.le
  have h10 := (FourLogAffine.outer10_upper hx.1 hx.2).trans hten
  have h11 := FourLogAffine.outer11_upper hx.1 hx.2
  simp only [profile, a2, a3, a4, tail, FourLogAffine.ell] at h10 h11 heleven ⊢
  ring_nf at h10 h11 heleven ⊢
  linarith only [h10, h11, heleven]

theorem profile_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable profile volume a b :=
  (((tail_continuousOn 2 ha hab).intervalIntegrable.const_mul a2).add
    ((tail_continuousOn 3 ha hab).intervalIntegrable.const_mul a3)).add
    ((tail_continuousOn 4 ha hab).intervalIntegrable.const_mul a4)

theorem weighted_profile_integrable :
    IntervalIntegrable (fun x => profile x/(1-x)) volume alpha cut := by
  convert (((weighted_tail_integrable 2).const_mul a2).add
    ((weighted_tail_integrable 3).const_mul a3)).add
    ((weighted_tail_integrable 4).const_mul a4) using 1
  funext x
  unfold profile
  ring

theorem profile_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, profile x) =
      a2*(∫ x in a..b, tail 2 x)+a3*(∫ x in a..b, tail 3 x)+
        a4*(∫ x in a..b, tail 4 x) := by
  have h2 := (tail_continuousOn 2 ha hab).intervalIntegrable (μ := volume)
  have h3 := (tail_continuousOn 3 ha hab).intervalIntegrable (μ := volume)
  have h4 := (tail_continuousOn 4 ha hab).intervalIntegrable (μ := volume)
  unfold profile
  rw [intervalIntegral.integral_add ((h2.const_mul a2).add (h3.const_mul a3))
    (h4.const_mul a4),
    intervalIntegral.integral_add (h2.const_mul a2) (h3.const_mul a3)]
  simp only [intervalIntegral.integral_const_mul]

theorem weighted_profile_integral :
    (∫ x in alpha..cut, profile x/(1-x)) =
      a2*(∫ x in alpha..cut, tail 2 x/(1-x))+
        a3*(∫ x in alpha..cut, tail 3 x/(1-x))+
        a4*(∫ x in alpha..cut, tail 4 x/(1-x)) := by
  have he : (fun x => profile x/(1-x)) =
      (fun x => a2*(tail 2 x/(1-x))+a3*(tail 3 x/(1-x))+
        a4*(tail 4 x/(1-x))) := by funext x; unfold profile; ring
  rw [he, intervalIntegral.integral_add
    (((weighted_tail_integrable 2).const_mul a2).add
      ((weighted_tail_integrable 3).const_mul a3))
    ((weighted_tail_integrable 4).const_mul a4),
    intervalIntegral.integral_add ((weighted_tail_integrable 2).const_mul a2)
      ((weighted_tail_integrable 3).const_mul a3)]
  simp only [intervalIntegral.integral_const_mul]

theorem original_pair_le_moments :
    original10+original11 ≤ a2*moment 2+a3*moment 3+a4*moment 4 := by
  have hs10 := weighted_integrable regularOuter10_continuous
  have hs11 := weighted_integrable regularOuter11_continuous
  change IntervalIntegrable (fun x => regularOuter10 x/(1-x)) volume alpha cut at hs10
  change IntervalIntegrable (fun x => regularOuter11 x/(1-x)) volume alpha cut at hs11
  have hl10 := regularOuter10_continuous.intervalIntegrable (μ := volume) cut beta
  have hl11 := regularOuter11_continuous.intervalIntegrable (μ := volume) cut beta
  have hs := intervalIntegral.integral_mono_on geometry.2.1
    (hs10.add hs11) weighted_profile_integrable (fun x hx => by
      have hden : 0 ≤ 1-x := by linarith [hx.2, geometry.2.2.2]
      simpa only [add_div] using div_le_div_of_nonneg_right
        (outer_pair_upper ⟨hx.1, hx.2.trans geometry.2.2.1⟩) hden)
  have hl := intervalIntegral.integral_mono_on geometry.2.2.1
    (hl10.add hl11)
    (profile_integrable (geometry.1.trans_le geometry.2.1) geometry.2.2.1)
    (fun x hx => outer_pair_upper ⟨geometry.2.1.trans hx.1, hx.2⟩)
  rw [intervalIntegral.integral_add hs10 hs11, weighted_profile_integral] at hs
  rw [intervalIntegral.integral_add hl10 hl11,
    profile_integral (geometry.1.trans_le geometry.2.1) geometry.2.2.1] at hl
  unfold original10 original11 original moment
  dsimp only [cut] at hs hl ⊢
  ring_nf at hs hl ⊢
  linarith only [hs, hl]

theorem original_pair_upper : original10+original11 ≤ pairUpper := by
  have h2 := mul_le_mul_of_nonneg_left (moment_upper 2) coefficients_positive.2.1.le
  have h3 := mul_le_mul_of_nonneg_left (moment_upper 3) coefficients_positive.2.2.1.le
  have h4 := mul_le_mul_of_nonneg_left (moment_upper 4) coefficients_positive.2.2.2.le
  exact original_pair_le_moments.trans (add_le_add (add_le_add h2 h3) h4)

end WuTarget.W13

end

end

section

-- Source: W13TightMoments

noncomputable section

open Real Set MeasureTheory Wu2008DoubleSieve

open FourRoughClosedMass WuTarget.W13

namespace WuTarget.W13Tight

def primitive (n : ℕ) (s : ℝ) : ℝ :=
  (h+s)^(n+2)/((n : ℝ)+2)-h*(h+s)^(n+1)/((n : ℝ)+1)

def discount (n : ℕ) : ℝ := primitive n d-primitive n 0

def discountDensity (n : ℕ) (x : ℝ) : ℝ :=
  (log cut-log x)*(h+(log cut-log x))^n/x

def momentUpper (n : ℕ) : ℝ :=
  8*FourLogAffine.u^(n+1)/((n : ℝ)+1)-8*k*discount n

theorem primitive_derivative (n : ℕ) (s : ℝ) :
    HasDerivAt (primitive n) (s*(h+s)^n) s := by
  have hg := (hasDerivAt_id s).const_add h
  have hp := ((hg.pow (n+2)).div_const ((n : ℝ)+2)).sub
    (((hg.pow (n+1)).const_mul h).div_const ((n : ℝ)+1))
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hp
  change HasDerivAt (primitive n)
    ((n+2 : ℝ)*(h+s)^(n+2-1)*1/((n : ℝ)+2)-
      h*((n+1 : ℝ)*(h+s)^(n+1-1)*1)/((n : ℝ)+1)) s at hp
  convert hp using 1
  simp only [show n+2-1 = n+1 by omega, Nat.add_sub_cancel, mul_one]
  have hn1 : (n : ℝ)+1 ≠ 0 := by positivity
  have hn2 : (n : ℝ)+2 ≠ 0 := by positivity
  field_simp
  simp only [pow_succ]
  ring

theorem polynomial_integral (n : ℕ) (a b : ℝ) :
    (∫ s in a..b, s*(h+s)^n) = primitive n b-primitive n a := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => primitive_derivative n s)
    ((by fun_prop : Continuous (fun s : ℝ => s*(h+s)^n)).intervalIntegrable a b)

theorem primitive_monotone (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    primitive n a ≤ primitive n b := by
  have hh := fixed_lower_logs.1
  have hi : 0 ≤ ∫ s in a..b, s*(h+s)^n :=
    intervalIntegral.integral_nonneg hab (fun s hs => by
      have hs0 := ha.trans hs.1
      positivity)
  rw [polynomial_integral] at hi
  linarith only [hi]

theorem density_integrable (n : ℕ) :
    IntervalIntegrable (discountDensity n) volume alpha cut := by
  have hx : ∀ x ∈ uIcc alpha cut, x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le geometry.2.1] at hx
    exact (geometry.1.trans_le hx.1).ne'
  have hs : ContinuousOn (fun x => log cut-log x) (uIcc alpha cut) :=
    continuousOn_const.sub (continuousOn_id.log hx)
  exact ((hs.mul ((continuousOn_const.add hs).pow n)).div
    continuousOn_id hx).intervalIntegrable

theorem density_integral (n : ℕ) :
    (∫ x in alpha..cut, discountDensity n x) =
      primitive n (log cut-log alpha)-primitive n 0 := by
  have hd (x : ℝ) (hx : x ∈ uIcc alpha cut) :
      HasDerivAt (fun x => -primitive n (log cut-log x)) (discountDensity n x) x := by
    rw [uIcc_of_le geometry.2.1] at hx
    have hx0 := geometry.1.trans_le hx.1
    have hd := ((primitive_derivative n (log cut-log x)).comp x
      ((hasDerivAt_const x (log cut)).sub (hasDerivAt_log hx0.ne'))).neg
    convert hd using 1 <;> first | rfl | (unfold discountDensity; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (density_integrable n)]
  simp only [sub_self]
  ring

theorem density_payment (n : ℕ) :
    discount n ≤ ∫ x in alpha..cut, discountDensity n x := by
  rw [density_integral]
  have hp := primitive_monotone n fixed_lower_logs.2.2.1.le
    fixed_lower_logs.2.2.2.1
  unfold discount
  linarith only [hp]

theorem small_pointwise (n : ℕ) {x : ℝ} (hx : x ∈ Icc alpha cut) :
    (36/5)*(tail n x/(1-x))+8*k*discountDensity n x ≤ 8*tail n x := by
  have hx0 := geometry.1.trans_le hx.1
  have hs0 : 0 ≤ log cut-log x := sub_nonneg.mpr (log_le_log hx0 hx.2)
  have hl : h+(log cut-log x) ≤ log beta-log x := by
    linarith only [fixed_lower_logs.2.1]
  have hbase0 : 0 ≤ h+(log cut-log x) := by
    have hh := fixed_lower_logs.1
    positivity
  have hp := pow_le_pow_left₀ hbase0 hl n
  have ht0 : 0 ≤ tail n x := div_nonneg (pow_nonneg (hbase0.trans hl) _) hx0.le
  have h1 := mul_le_mul_of_nonneg_right (original_weight_discount hx) ht0
  have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp hx0.le)
    (mul_nonneg fixed_lower_logs.2.2.2.2.le hs0)
  have he : (36/5)*(tail n x/(1-x)) =
      8*tail n x-8*((cut-x)/(1-x))*tail n x := by
    have hn : 1-x ≠ 0 := by linarith [hx.2, geometry.2.2.2]
    unfold cut
    field_simp
    ring
  rw [he]
  dsimp only [tail, discountDensity] at h1 h2 ⊢
  ring_nf at h1 h2 ⊢
  linarith only [h1, h2]

theorem moment_upper (n : ℕ) : moment n ≤ momentUpper n := by
  have hc0 := geometry.1.trans_le geometry.2.1
  have hs := (tail_continuousOn n geometry.1 geometry.2.1).intervalIntegrable (μ := volume)
  have ht := (tail_continuousOn n hc0 geometry.2.2.1).intervalIntegrable (μ := volume)
  have hdI := (density_integrable n).const_mul (8*k)
  have hi := intervalIntegral.integral_mono_on geometry.2.1
    (((weighted_tail_integrable n).const_mul (36/5)).add hdI)
    (hs.const_mul 8) (fun x hx => small_pointwise n hx)
  rw [intervalIntegral.integral_add
    ((weighted_tail_integrable n).const_mul (36/5)) hdI] at hi
  simp only [intervalIntegral.integral_const_mul] at hi
  have hadj := intervalIntegral.integral_add_adjacent_intervals hs ht
  have hfull := ClassicalLogFourBounds.integral_log_tail
    (C := (1 : ℝ)) geometry.1 (geometry.2.1.trans geometry.2.2.1) n
  simp only [one_mul] at hfull
  change (∫ x in alpha..beta, tail n x) = _ at hfull
  rw [hfull] at hadj
  have hpay := mul_le_mul_of_nonneg_left (density_payment n)
    (show 0 ≤ 8*k from by have hk := fixed_lower_logs.2.2.2.2; positivity)
  have hu := pow_le_pow_left₀ ClassicalLogFourBounds.log_caps.1
    FourLogAffine.fixed_log_bounds.2.2.1 (n+1)
  have hupper := div_le_div_of_nonneg_right hu
    (show (0 : ℝ) ≤ (n : ℝ)+1 by positivity)
  unfold moment momentUpper
  unfold ClassicalLogFourBounds.tailLog at hupper
  ring_nf at hi hadj hpay hupper ⊢
  linarith only [hi, hadj, hpay, hupper]

end WuTarget.W13Tight

end

end

section

-- Source: W11JointBound

noncomputable section

open Real Set MeasureTheory Wu2008DoubleSieve

open scoped Interval

namespace WuTarget.W11

open Wu08TerminalAlignment

open VariableGIntegral (a s c)

def pairUpper : ℝ := GConvexChord.rationalG - GCurvatureChord.deltaG

theorem actual_pair_upper : thirdMain + fourthMain ≤ pairUpper :=
  GCurvatureChord.full_G_rational

def sharedRecovery : ℝ :=
  ExactWeightTripleEnclosure.highLower + ExactWeightTripleEnclosure.middleLower +
    BaseSharedSlack.lowGain

theorem sharedRecovery_le : sharedRecovery ≤ AnalyticTotalThreshold.sharedLoss := by
  have hw := ExactWeightTripleEnclosure.window_payments
  have hl := BaseSharedSlack.low_gain_paid
  rw [BaseGSharedActualRecovery.shared_exact]
  unfold sharedRecovery
  linarith only [hw.1, hw.2.2.1, hl]

def correlatedCredit : ℝ :=
  24 * Phase23.alphaModel - Phase23.gModel +
    SharedRationalEnvelope.deltaShared + sharedRecovery

theorem actual_correlated_lower :
    correlatedCredit ≤ 3 * firstMain - thirdMain - fourthMain := by
  have h := sharedRecovery_le
  unfold AnalyticTotalThreshold.sharedLoss at h
  rw [← first_exact]
  unfold correlatedCredit thirdMain fourthMain
  change sharedRecovery ≤
    24 * wuLowerCoefficient (1 / (2 * truncatedSixthLowerAlpha)) -
      (SingleUpperClassicalLimit.Glin (1 / 3) +
        SingleUpperClassicalLimit.Glin truncatedSixthLowerSigma) -
      (24 * Phase23.alphaModel - Phase23.gModel +
        SharedRationalEnvelope.deltaShared) at h
  linarith only [h]

end WuTarget.W11

end

end

section

-- Source: W11CreditExpression

noncomputable section

open Real Wu2008DoubleSieve

namespace WuTarget.W11Credit

open FixedCoefficientUpperEnclosure (a s)

open FixedCoefficientHLowerEnclosure (c)

open TotalEndpointComparison (H gap A1 rationalShared)

open ExactWeightTripleEnclosure (poly algebraic tA tB tC tD)

def endpointPacket (f : ℝ → ℝ) (j A B C D l r : ℝ) : ℝ :=
  16 * tA j A B C D * f (r / l) -
    8 * poly (tA j A B C D) (tB j B C D) (tC j C D) (tD D) (1 / 2) *
      f ((1 / 2 - l) / (1 / 2 - r)) +
    algebraic (tB j B C D) (tC j C D) (tD D) r -
    algebraic (tB j B C D) (tC j C D) (tD D) l

def alphaPacket (f : ℝ → ℝ) : ℝ :=
  f (4 / 3) + 2 * f (3 / 2) +
    (11 / 2 * f (4 / 3) - 15 / 4 * (4 - 3) +
      ((4 : ℝ)^2 - 3^2) / 2 - (4^3 - 3^3) / 36) +
    GConvexChord.m + GConvexChord.C * f (5 / 4) +
    (42823 / 151875) * (1127 / 200 - 5)

def gPacket (f : ℝ → ℝ) : ℝ :=
  (8 / a) * (42823 / 151875) * f (c 5 / a) +
    8 * ((GConvexChord.m / a + 2 * GConvexChord.C) * f (c 4 / c 5) +
      2 * GConvexChord.C * f (5 / 4)) +
    8 * (VariableGIntegral.logCoefficient * f (s / c 4) +
      VariableGIntegral.linearCoefficient * (s - c 4) -
      (s^2 - (c 4)^2) / (24 * a^3) + 11 * f (4 / 3)) +
    8 * f (6 * a / s)

def packet (f : ℝ → ℝ) : ℝ :=
  24 * alphaPacket f - gPacket f +
    (rationalShared + A1 * f (3 / 2) - 144 * f (4 / 3) +
      16 * gap H * f ((H - 2) / (H - 3))) +
    endpointPacket f 0 0 ((1845671 / 520931250) / 5) 0 0 a (c 5) +
    endpointPacket f 4 (GConvexChord.r4 - 287 / 250)
      ((GConvexChord.r5 - 9044059 / 6431250) -
        (GConvexChord.r4 - 287 / 250) + 1 / 144) (-1 / 144) 0 (c 5) (c 4) +
    BaseSharedSlack.lowGain

theorem log_three_identity :
    log (3 : ℝ) = log (4 / 3) + 2 * log (3 / 2) := by
  have h1 := log_mul (by norm_num : (4 / 3 : ℝ) ≠ 0)
    (by norm_num : (3 / 2 : ℝ) ≠ 0)
  have h2 := log_mul (by norm_num : (2 : ℝ) ≠ 0)
    (by norm_num : (3 / 2 : ℝ) ≠ 0)
  norm_num at h1 h2
  linarith only [h1, h2]

theorem alpha_exact : Phase23.alphaModel = alphaPacket log := by
  unfold Phase23.alphaModel
  rw [Phase23.CP_difference (by norm_num) (by norm_num),
    BaseRecurrenceLower.P_difference 0 GConvexChord.C GConvexChord.m
      (by norm_num) (by norm_num), log_three_identity]
  unfold alphaPacket
  norm_num
  ring

theorem g_exact : Phase23.gModel = gPacket log := by
  change (8 / a) * (42823 / 151875) * log (c 5 / a) +
    8 * GConvexChord.endpoint +
    8 * (VariableGIntegral.primitive VariableGIntegral.s -
      VariableGIntegral.primitive (VariableGIntegral.c 4)) +
    8 * log (6 * a / s) = _
  rw [VariableGIntegral.endpoint]
  rfl

theorem shared_exact :
    SharedRationalEnvelope.deltaShared =
      rationalShared + A1 * log (3 / 2) - 144 * log (4 / 3) +
        16 * gap H * log ((H - 2) / (H - 3)) := by
  rw [TotalEndpointComparison.shared_log_endpoint]
  have he : log ((H - 3) / (H - 2)) = -log ((H - 2) / (H - 3)) := by
    rw [← log_inv]
    congr 1
    norm_num [H, a, truncatedSixthLowerAlpha]
  rw [he]
  ring

theorem credit_exact : WuTarget.W11.correlatedCredit = packet log := by
  unfold WuTarget.W11.correlatedCredit WuTarget.W11.sharedRecovery
  rw [alpha_exact, g_exact, shared_exact]
  unfold packet ExactWeightTripleEnclosure.highLower
    ExactWeightTripleEnclosure.middleLower ExactWeightTripleEnclosure.pay
    ExactWeightTripleEnclosure.payment endpointPacket
  ring

end WuTarget.W11Credit

end

end

section

-- Source: W11CreditPayment

noncomputable section

open Real Wu2008DoubleSieve

namespace WuTarget.W11Credit

open SharpLogRecurrence (lowerLog upperLog log_lower)

open JointLogTotalComparison (V log_le_V)

def collected (L U : ℝ → ℝ) : ℝ :=
  3058842562664904768103 / 188713714767834375000 -
    76 * U (4 / 3) +
    (531432559600 / 4294306149) * L (3 / 2) +
    (19588418 / 9646875) * L (5 / 4) -
    (12001466293 / 401953125) * U (327 / 200) -
    (50995965659 / 1715000000) * U (527 / 327) -
    (3577926257123 / 107357653725) * U (727 / 527) -
    8 * U (1200 / 727)

theorem packet_collection (f : ℝ → ℝ) : packet f = collected f f := by
  norm_num [packet, alphaPacket, gPacket, endpointPacket, collected,
    ExactWeightTripleEnclosure.tA, ExactWeightTripleEnclosure.tB,
    ExactWeightTripleEnclosure.tC, ExactWeightTripleEnclosure.tD,
    ExactWeightTripleEnclosure.poly, ExactWeightTripleEnclosure.algebraic,
    GConvexChord.m, GConvexChord.C, GConvexChord.r4, GConvexChord.r5,
    VariableGIntegral.logCoefficient, VariableGIntegral.linearCoefficient,
    TotalEndpointComparison.rationalShared, TotalEndpointComparison.A1,
    TotalEndpointComparison.A2, TotalEndpointComparison.A3,
    TotalEndpointComparison.H, TotalEndpointComparison.gap,
    BaseSharedSlack.lowGain, BaseSharedSlack.rate,
    FixedCoefficientUpperEnclosure.a, FixedCoefficientUpperEnclosure.s,
    FixedCoefficientHLowerEnclosure.c, VariableGIntegral.a,
    truncatedSixthLowerAlpha, truncatedSixthLowerSigma]
  ring

theorem credit_collected : WuTarget.W11.correlatedCredit = collected log log := by
  rw [credit_exact, packet_collection]

def payment : ℝ := collected lowerLog V

theorem payment_le_credit : payment ≤ WuTarget.W11.correlatedCredit := by
  have h0 := log_le_V (by norm_num : (1 : ℝ) ≤ 4 / 3)
  have h1 := log_lower (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have h2 := log_lower (by norm_num : (1 : ℝ) ≤ 5 / 4)
  have h3 := log_le_V (by norm_num : (1 : ℝ) ≤ 327 / 200)
  have h4 := log_le_V (by norm_num : (1 : ℝ) ≤ 527 / 327)
  have h5 := log_le_V (by norm_num : (1 : ℝ) ≤ 727 / 527)
  have h6 := log_le_V (by norm_num : (1 : ℝ) ≤ 1200 / 727)
  rw [credit_collected]
  unfold payment collected
  linarith only [h0, h1, h2, h3, h4, h5, h6]

theorem payment_exact :
    payment =
      83001243975163052107842728834523676034673755018536865176775087 /
      61155381611119450770290424186958629545268860216769067968750000 := by
  norm_num [payment, collected, lowerLog, upperLog, V]

theorem payment_bounds :
    (1357218 / 1000000 : ℝ) < payment ∧ payment < 1357219 / 1000000 := by
  rw [payment_exact]
  norm_num

end WuTarget.W11Credit

end

end

section

-- Source: Wu04RemainingStrongGammaMass

namespace Wu04RemainingStrongGammaMass

open Wu2008DoubleSieve Set MeasureTheory Real Wu04RemainingCore Wu04RemainingStrongGamma

open SecondFunctionalGeometricMass SecondFunctionalJointTail

noncomputable section

theorem mass_exact (i : Fin 3) :
    (∫ a in lo i..cut i,∫ b in a..cut i,∫ c in cut i..hi i,Wu04RecoverGamma.W a b c)=
    log (hi i/cut i)*(1/lo i-(1+log (cut i/lo i))/cut i) := by
  have g := geometry i
  have hr := g.2.1.trans g.2.2.1
  have hh := hr.trans g.2.2.2
  have inner (a b : ℝ) (ha : lo i≤a) (hb : lo i≤b) :
      (∫ c in cut i..hi i,Wu04RecoverGamma.W a b c)=log (hi i/cut i)/a/b^2 := by
    calc
      _ = ∫ c in cut i..hi i,(1/(a*b^2))*(1/c) := by
        apply intervalIntegral.integral_congr
        intro c hc
        rw [uIcc_of_le g.2.2.2.le] at hc
        rw [show Wu04RecoverGamma.W a b c=1/(a*b^2*c) from
          Omega3ElementaryRegularity.extension_eq (g.1.trans ha) (g.1.trans hb)
            ((g.1.trans g.2.2.1.le).trans hc.1)]
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul,integral_one_div_of_pos hr hh]; ring
  have middle (a : ℝ) (ha : a∈Icc (lo i) (cut i)) :
      (∫ b in a..cut i,∫ c in cut i..hi i,Wu04RecoverGamma.W a b c)=
      log (hi i/cut i)/a*(1/a-1/cut i) := by
    calc
      _ = ∫ b in a..cut i,(log (hi i/cut i)/a)*(1/b^2) := by
        apply intervalIntegral.integral_congr
        intro b hb
        rw [uIcc_of_le ha.2] at hb
        dsimp only
        rw [inner a b ha.1 (ha.1.trans hb.1)]
        ring
      _ = _ := by rw [intervalIntegral.integral_const_mul,
        Wu04RecoverGammaMass.invsq_integral (g.2.1.trans_le ha.1) ha.2]
  have hi1 : IntervalIntegrable (fun a : ℝ => 1/a) volume (lo i) (cut i) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le g.2.2.1.le]
    exact continuousOn_const.div continuousOn_id (fun a ha => (g.2.1.trans_le ha.1).ne')
  calc
    _ = log (hi i/cut i)*((∫ a in lo i..cut i,1/a^2)-
        (1/cut i)*(∫ a in lo i..cut i,1/a)) := by
      rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
        (Wu04RecoverGammaMass.invsq_integrable g.2.1 g.2.2.1.le) (hi1.const_mul _),
        ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro a ha
      rw [uIcc_of_le g.2.2.1.le] at ha
      dsimp only
      rw [middle a ha]
      ring
    _ = _ := by rw [Wu04RecoverGammaMass.invsq_integral g.2.1 g.2.2.1.le,
      integral_one_div_of_pos g.2.1 hr]; ring

def massLower (i : Fin 3) : ℝ := Wu04FactorEnvelopes.lower (hi i/cut i)*
  (1/lo i-(1+Wu04FactorEnvelopes.upper (cut i/lo i))/cut i)

def gain (i : Fin 3) : ℝ := Wu04RecoverGamma.d*massLower i

theorem factor_pos (i : Fin 3) :
    0<1/lo i-(1+Wu04FactorEnvelopes.upper (cut i/lo i))/cut i := by
  revert i
  simp only [lo,hi,cut,row,ActualNineFeedback.coupledRow,SecondFunctionalPositive.parameters,
    Fin.forall_fin_succ,Fin.forall_fin_zero,and_true,Matrix.cons_val_zero,Matrix.cons_val_succ]
  norm_num [SecondFunctionalParameters.row2,SecondFunctionalParameters.row3,SecondFunctionalParameters.row4,
    Wu04FactorEnvelopes.upper,Wu04FactorEnvelopes.leftFactor,Wu04FactorEnvelopes.rightFactor,
    SharpLogRecurrence.lowerLog,SharpLogRecurrence.upperLog,JointLogTotalComparison.V]

theorem lower_pos (i : Fin 3) : 0<Wu04FactorEnvelopes.lower (hi i/cut i) := by
  revert i
  simp only [hi,cut,row,ActualNineFeedback.coupledRow,SecondFunctionalPositive.parameters,
    Fin.forall_fin_succ,Fin.forall_fin_zero,and_true,Matrix.cons_val_zero,Matrix.cons_val_succ]
  norm_num [SecondFunctionalParameters.row2,SecondFunctionalParameters.row3,SecondFunctionalParameters.row4,
    Wu04FactorEnvelopes.lower,Wu04FactorEnvelopes.leftFactor,Wu04FactorEnvelopes.rightFactor,
    SharpLogRecurrence.lowerLog]

theorem mass_paid (i : Fin 3) : massLower i≤
    ∫ a in lo i..cut i,∫ b in a..cut i,∫ c in cut i..hi i,Wu04RecoverGamma.W a b c := by
  rw [mass_exact]
  have g := geometry i
  have hr := g.2.1.trans g.2.2.1
  have hl := Wu04FactorEnvelopes.lower_le_log ((one_le_div hr).mpr g.2.2.2.le)
  have hu := Wu04FactorEnvelopes.log_le_upper ((one_le_div g.2.1).mpr g.2.2.1.le)
  have hm := div_le_div_of_nonneg_right (add_le_add_right hu 1) hr.le
  exact mul_le_mul hl (by linarith only [hm]) (factor_pos i).le ((lower_pos i).le.trans hl)

theorem deficit_identity (i : Fin 3) (φ : ℝ) :
    (∫ a in lo i..hi i,∫ b in a..hi i,∫ c in b..hi i,Wu04RecoverGamma.D φ a b c)=
    Wu04MainTail.cap*Elementary.elementaryMomentOne 1 (lo i) (hi i)-
      omega3XIntegral (row i).kappa3 (row i).kappa1 φ := by
  have g := geometry i
  have inner (a b : ℝ) : (∫ c in b..hi i,Wu04RecoverGamma.D φ a b c)=
      Wu04MainTail.cap*(∫ c in b..hi i,Wu04RecoverGamma.W a b c)-
      ∫ c in b..hi i,omega3XIntegralKernelExtension φ a b c := by
    have hw : Continuous (fun c => Wu04RecoverGamma.W a b c) := by
      simpa only [Function.comp_def, Prod.fst, Prod.snd] using
        (Continuous.comp (g := fun p : ℝ × ℝ × ℝ => Wu04RecoverGamma.W p.1 p.2.1 p.2.2)
          (f := fun c : ℝ => (a,b,c)) Wu04RecoverGamma.W_cont
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    have hk : Continuous (fun c => omega3XIntegralKernelExtension φ a b c) :=
      omega3XIntegralKernelExtension_continuous.comp (f:=fun c : ℝ => (φ,a,b,c)) (by fun_prop)
    unfold Wu04RecoverGamma.D
    rw [intervalIntegral.integral_sub ((hw.const_mul _).intervalIntegrable _ _)
      (hk.intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  have middle (a : ℝ) : (∫ b in a..hi i,∫ c in b..hi i,Wu04RecoverGamma.D φ a b c)=
      Wu04MainTail.cap*(∫ b in a..hi i,∫ c in b..hi i,Wu04RecoverGamma.W a b c)-
      ∫ b in a..hi i,∫ c in b..hi i,omega3XIntegralKernelExtension φ a b c := by
    have hw : Continuous (fun b => ∫ c in b..hi i,Wu04RecoverGamma.W a b c) := by
      simpa only [Function.comp_def, Prod.fst, Prod.snd] using
        (Continuous.comp (g := fun p : ℝ × ℝ => ∫ c in p.2..hi i, Wu04RecoverGamma.W p.1 p.2 c)
          (f := fun b : ℝ => (a,b)) (Omega3ElementaryRegularity.inner_continuous (hi i))
          (continuous_const.prodMk continuous_id))
    have hk : Continuous (fun b => ∫ c in b..hi i,omega3XIntegralKernelExtension φ a b c) :=
      omega3XIntegral_innerExtension_continuous.comp (f:=fun b : ℝ => (φ,hi i,a,b)) (by fun_prop)
    simp_rw [inner]
    rw [intervalIntegral.integral_sub ((hw.const_mul _).intervalIntegrable _ _)
      (hk.intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  have hw : Continuous (fun a => ∫ b in a..hi i,∫ c in b..hi i,Wu04RecoverGamma.W a b c) :=
    Omega3ElementaryRegularity.middle_continuous (hi i)
  have hk : Continuous (fun a => ∫ b in a..hi i,∫ c in b..hi i,omega3XIntegralKernelExtension φ a b c) :=
    omega3XIntegral_middleExtension_continuous.comp (f:=fun a : ℝ => (φ,hi i,a)) (by fun_prop)
  simp_rw [middle]
  rw [intervalIntegral.integral_sub ((hw.const_mul _).intervalIntegrable _ _)
    (hk.intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  have hw' : (∫ a in lo i..hi i,∫ b in a..hi i,∫ c in b..hi i,Wu04RecoverGamma.W a b c)=
      Elementary.elementaryMomentOne 1 (lo i) (hi i) := by
    calc
      _ = ∫ a in lo i..hi i,∫ b in a..hi i,∫ c in b..hi i,(1:ℝ)/(a*b^2*c) := by
        apply intervalIntegral.integral_congr
        intro a ha
        rw [uIcc_of_le (g.2.2.1.trans g.2.2.2).le] at ha
        exact Omega3ElementaryRegularity.middle_eq (g.1.trans ha.1) ha.2
      _ = _ := Omega3ElementaryMass.nested_eq_elementary g.2.1 (g.2.2.1.trans g.2.2.2).le
  rw [hw']
  change _-omega3XIntegralExtension (lo i) (hi i) φ=_
  rw [omega3XIntegralExtension_eq g.1 (g.2.2.1.trans g.2.2.2).le]
  rfl

theorem remaining_omega (i : Fin 3) {φ : ℝ} (hφ : 2≤φ) :
    omega3XIntegral (row i).kappa3 (row i).kappa1 φ≤
    Wu04MainTail.cap*Elementary.elementaryMomentOne 1 (lo i) (hi i)-gain i := by
  have hd := deficit_paid i hφ
  rw [deficit_identity] at hd
  have hm := mul_le_mul_of_nonneg_left (mass_paid i) Wu04RecoverGamma.d_pos.le
  unfold gain
  linarith only [hd,hm]

end

end Wu04RemainingStrongGammaMass

end

section

-- Source: Wu04RemainingStrongFourth

namespace Wu04RemainingStrongFourth

open Wu2008DoubleSieve Set MeasureTheory Real Wu04RemainingCore

open SecondFunctionalGeometricMass SecondFunctionalJointTail SecondFunctionalFourSevenths

noncomputable section

def a (i : Fin 3) : ℝ := 1/(row i).S

def b (i : Fin 3) : ℝ := 1/(row i).kappa1

def c (i : Fin 3) : ℝ := 1/(row i).kappa2

def f (i : Fin 3) : ℝ := 1/(row i).s

def r (i : Fin 3) : ℝ := (2-b i-f i)/4

def rc (i : Fin 3) : ℝ := (2-b i-c i)/4

def v (i : Fin 3) : ℝ := min (rc i) (c i)

def R (i : Fin 3) : Set (Fin 3 → ℝ) := continuousRectangle ![a i,b i,c i] ![b i,r i,f i]

def T (i : Fin 3) : Set (Fin 3 → ℝ) := {t | a i≤t 0 ∧ t 0≤b i ∧
  r i<t 1 ∧ t 1≤v i ∧ c i≤t 2 ∧ t 2≤2-b i-4*t 1}

theorem geometry (i : Fin 3) : 0<a i ∧ a i<b i ∧ b i<r i ∧ r i<v i ∧ v i≤c i ∧ c i<f i := by
  revert i
  simp only [a,b,c,f,r,rc,v,row,ActualNineFeedback.coupledRow,SecondFunctionalPositive.parameters,
    Fin.forall_fin_succ,Fin.forall_fin_zero,and_true,Matrix.cons_val_zero,Matrix.cons_val_succ]
  norm_num [SecondFunctionalParameters.row2,SecondFunctionalParameters.row3,SecondFunctionalParameters.row4]

theorem clip_le (i : Fin 3) : v i≤rc i := min_le_left _ _

theorem R_literal (i : Fin 3) {t : Fin 3 → ℝ} : t∈R i ↔
    a i≤t 0 ∧ t 0≤b i ∧ b i≤t 1 ∧ t 1≤r i ∧ c i≤t 2 ∧ t 2≤f i := by
  simp only [R,continuousRectangle,mem_pi,mem_univ,forall_const,Fin.forall_fin_succ,
    Fin.forall_fin_zero,and_true,Matrix.cons_val_zero,Matrix.cons_val_succ,mem_Icc]
  tauto

theorem R_measurable (i : Fin 3) : MeasurableSet (R i) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

theorem T_measurable (i : Fin 3) : MeasurableSet (T i) := by
  unfold T
  exact (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
    ((measurableSet_le (measurable_pi_apply 0) measurable_const).inter
    ((measurableSet_lt measurable_const (measurable_pi_apply 1)).inter
    ((measurableSet_le (measurable_pi_apply 1) measurable_const).inter
    ((measurableSet_le measurable_const (measurable_pi_apply 2)).inter
    (measurableSet_le (measurable_pi_apply 2)
      ((measurable_const.sub measurable_const).sub (measurable_const.mul (measurable_pi_apply 1))))))))

theorem R_subset (i : Fin 3) : R i⊆LowerTripleContinuous.D (1/(row i).S) (1/(row i).kappa1)
    (1/(row i).kappa2) (1/(row i).kappa3) (1/(row i).s) 3 := by
  intro t ht
  obtain ⟨h0,h0',h1,h1',h2,h2'⟩ := (R_literal i).mp ht
  have g := geometry i
  have hrc := g.2.2.2.1.le.trans g.2.2.2.2.1
  change a i≤t 0 ∧ t 0≤b i ∧ b i≤t 1 ∧ t 1≤c i ∧ c i≤t 2 ∧ t 2≤f i ∧ t 0≤t 1 ∧ t 1≤t 2
  exact ⟨h0,h0',h1,h1'.trans hrc,h2,h2',h0'.trans h1,(h1'.trans hrc).trans h2⟩

theorem T_subset (i : Fin 3) : T i⊆LowerTripleContinuous.D (1/(row i).S) (1/(row i).kappa1)
    (1/(row i).kappa2) (1/(row i).kappa3) (1/(row i).s) 3 := by
  intro t ht
  obtain ⟨h0,h0',h1,h1',h2,h2'⟩ := ht
  have g := geometry i
  have hb := (g.2.2.1.trans h1).le
  have hc := h1'.trans g.2.2.2.2.1
  have hf : t 2≤f i := by unfold r at h1; linarith only [h1,h2']
  change a i≤t 0 ∧ t 0≤b i ∧ b i≤t 1 ∧ t 1≤c i ∧ c i≤t 2 ∧ t 2≤f i ∧ t 0≤t 1 ∧ t 1≤t 2
  exact ⟨h0,h0',hb,hc,h2,hf,h0'.trans hb,hc.trans h2⟩

theorem R_argument (i : Fin 3) {φ : ℝ} (hφ : 2≤φ) {t : Fin 3 → ℝ} (ht : t∈R i) :
    3≤(φ-(t 0+t 1+t 2))/t 1 := by
  obtain ⟨_,h0,h1,h1',_,h2⟩ := (R_literal i).mp ht
  have hp := ((geometry i).1.trans (geometry i).2.1).trans_le h1
  apply (le_div_iff₀ hp).mpr
  unfold r at h1'
  linarith only [hφ,h0,h1',h2]

theorem T_argument (i : Fin 3) {φ : ℝ} (hφ : 2≤φ) {t : Fin 3 → ℝ} (ht : t∈T i) :
    3≤(φ-(t 0+t 1+t 2))/t 1 := by
  have cube := LowerTripleContinuous.D_subset_cube (original_compact i.succ) 3 (T_subset i ht)
  have hp : 0<t 1 := by linarith [(cube 1 (mem_univ 1)).1]
  apply (le_div_iff₀ hp).mpr
  obtain ⟨_,hx,_,_,_,hz⟩ := ht
  linarith only [hφ,hx,hz]

theorem disjoint (i : Fin 3) : Disjoint (R i) (T i) := by
  apply Set.disjoint_left.mpr
  intro t hr ht
  exact (not_lt_of_ge ((R_literal i).mp hr).2.2.2.1) ht.2.2.1

theorem weight_lower (i : Fin 3) {t : Fin 3 → ℝ} (ht : t∈T i) :
    1/(b i*(v i)^2*f i)≤geometricWeight 1 t := by
  have cube := LowerTripleContinuous.D_subset_cube (original_compact i.succ) 3 (T_subset i ht)
  have hp (j : Fin 3) : 0<t j := by linarith [(cube j (mem_univ j)).1]
  have g := geometry i
  have hb := g.1.trans g.2.1
  have hv := (hb.trans g.2.2.1).trans g.2.2.2.1
  have hz := (T_subset i ht).2.2.2.2.2.1
  rw [Wu04CurveGeometry.weight_literal]
  apply one_div_le_one_div_of_le (mul_pos (mul_pos (hp 0) (sq_pos_of_pos (hp 1))) (hp 2))
  have hs : (t 1)^2≤(v i)^2 := (sq_le_sq₀ (hp 1).le hv.le).mpr ht.2.2.2.1
  exact mul_le_mul (mul_le_mul ht.2.1 hs (sq_nonneg _) hb.le) hz (hp 2).le
    (mul_nonneg hb.le (sq_nonneg _))

end

end Wu04RemainingStrongFourth

end

section

-- Source: Wu04RemainingStrongFourthVolume

namespace Wu04RemainingStrongFourthVolume

open Wu2008DoubleSieve Set MeasureTheory Real Wu04RemainingStrongFourth

noncomputable section

def P (i : Fin 3) : Set (ℝ×ℝ) := {p | r i<p.1 ∧ p.1≤v i ∧ c i≤p.2 ∧ p.2≤2-b i-4*p.1}

def area (i : Fin 3) : ℝ := (v i-r i)*(2-b i-c i-2*(v i+r i))

theorem P_measurable (i : Fin 3) : MeasurableSet (P i) := by
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
    ((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd
      ((measurable_const.sub measurable_const).sub (measurable_const.mul measurable_fst)))))

theorem section_volume (i : Fin 3) (x : ℝ) : volume (Prod.mk x ⁻¹' P i)=
    (Ioc (r i) (v i)).indicator (fun x => ENNReal.ofReal (2-b i-4*x-c i)) x := by
  by_cases hx : x∈Ioc (r i) (v i)
  · have he : Prod.mk x ⁻¹' P i=Icc (c i) (2-b i-4*x) := by
      ext z
      simp only [mem_preimage,P,mem_ofPred_eq,mem_Icc]
      exact ⟨fun h => h.2.2,fun h => ⟨hx.1,hx.2,h⟩⟩
    rw [he,Real.volume_Icc,indicator_of_mem hx]
  · have he : Prod.mk x ⁻¹' P i=∅ := by
      ext z
      simp only [mem_preimage,P,mem_ofPred_eq,mem_empty_iff_false,iff_false]
      intro h
      exact hx ⟨h.1,h.2.1⟩
    rw [he,measure_empty,indicator_of_notMem hx]

theorem height_integral (i : Fin 3) :
    (∫ x in Ioc (r i) (v i),(2-b i-4*x-c i))=area i := by
  rw [← intervalIntegral.integral_of_le (geometry i).2.2.2.1.le]
  have hi : IntervalIntegrable (fun x : ℝ => 2-b i-4*x-c i) volume (r i) (v i) :=
    (by fun_prop : Continuous (fun x : ℝ => 2-b i-4*x-c i)).intervalIntegrable _ _
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => (2-b i-c i)*y-2*y^2) (2-b i-4*x-c i) x := by
    convert (((hasDerivAt_id x).const_mul (2-b i-c i)).sub
      (((hasDerivAt_id x).pow 2).const_mul 2)) using 1 <;> first | rfl | (simp only [id_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
  unfold area
  ring

theorem area_pos (i : Fin 3) : 0<area i := by
  have g := geometry i
  have hv := clip_le i
  unfold rc at hv
  unfold area
  apply mul_pos (sub_pos.mpr g.2.2.2.1)
  linarith only [hv,g.2.2.2.1]

theorem P_volume (i : Fin 3) : volume (P i)=ENNReal.ofReal (area i) := by
  change (volume.prod volume) (P i)=_
  rw [Measure.prod_apply (P_measurable i)]
  simp_rw [section_volume]
  rw [lintegral_indicator measurableSet_Ioc]
  have hi : IntegrableOn (fun x : ℝ => 2-b i-4*x-c i) (Ioc (r i) (v i)) :=
    (by fun_prop : Continuous (fun x : ℝ => 2-b i-4*x-c i)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : 0≤ᵐ[volume.restrict (Ioc (r i) (v i))] (fun x : ℝ => 2-b i-4*x-c i) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    change 0≤2-b i-4*x-c i
    have hv := hx.2.trans (clip_le i)
    unfold rc at hv
    linarith only [hv]
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,height_integral]

theorem T_volume (i : Fin 3) : volume (T i)=ENNReal.ofReal ((b i-a i)*area i) := by
  have he : T i=(fun t : Fin 3 → ℝ => (t 0,(t 1,t 2))) ⁻¹' (Icc (a i) (b i) ×ˢ P i) := by
    ext t
    simp only [T,P,mem_ofPred_eq,mem_preimage,mem_prod,mem_Icc]
    tauto
  rw [he,Wu04CurveVolume.split3_preserving.measure_preimage
    (measurableSet_Icc.prod (P_measurable i)).nullMeasurableSet]
  change (volume.prod volume) (Icc (a i) (b i) ×ˢ P i)=_
  rw [Measure.prod_prod,Real.volume_Icc,P_volume,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr (geometry i).2.1.le)]

theorem T_volume_real (i : Fin 3) : volume.real (T i)=(b i-a i)*area i := by
  rw [Measure.real,T_volume,ENNReal.toReal_ofReal]
  exact mul_nonneg (sub_nonneg.mpr (geometry i).2.1.le) (area_pos i).le

end

end Wu04RemainingStrongFourthVolume

end

section

-- Source: Wu04RemainingStrongFourthMass

namespace Wu04RemainingStrongFourthMass

open Wu2008DoubleSieve Set MeasureTheory Real Wu04RemainingCore Wu04RemainingStrongFourth

open Wu04RemainingStrongFourthVolume SecondFunctionalGeometricMass SecondFunctionalJointTail SecondFunctionalFourSevenths

noncomputable section

def rectLower (i : Fin 3) : ℝ := Wu04FactorEnvelopes.lower (b i/a i)*
  (1/b i-1/r i)*Wu04FactorEnvelopes.lower (f i/c i)

def curveLower (i : Fin 3) : ℝ := (b i-a i)*area i/(b i*(v i)^2*f i)

def gain (i : Fin 3) : ℝ := (Wu04MainTail.cap-Wu04ThreeTail.cap)*(rectLower i+curveLower i)

theorem rect_exact (i : Fin 3) : geometricMass 1 (R i)=
    log (b i/a i)*(1/b i-1/r i)*log (f i/c i) := by
  have g := geometry i
  have hb := g.1.trans g.2.1
  have hc := ((hb.trans g.2.2.1).trans g.2.2.2.1).trans_le g.2.2.2.2.1
  exact triple_rectangle_mass g.1 hb hc g.2.1.le g.2.2.1.le g.2.2.2.2.2.le

theorem rect_factors (i : Fin 3) : 0<Wu04FactorEnvelopes.lower (b i/a i) ∧
    0<1/b i-1/r i ∧ 0<Wu04FactorEnvelopes.lower (f i/c i) := by
  revert i
  simp only [a,b,c,f,r,row,ActualNineFeedback.coupledRow,SecondFunctionalPositive.parameters,
    Fin.forall_fin_succ,Fin.forall_fin_zero,and_true,Matrix.cons_val_zero,Matrix.cons_val_succ]
  norm_num [SecondFunctionalParameters.row2,SecondFunctionalParameters.row3,SecondFunctionalParameters.row4,
    Wu04FactorEnvelopes.lower,Wu04FactorEnvelopes.leftFactor,Wu04FactorEnvelopes.rightFactor,
    SharpLogRecurrence.lowerLog]

theorem rect_paid (i : Fin 3) : rectLower i≤geometricMass 1 (R i) := by
  rw [rect_exact]
  have g := geometry i
  have hb := g.1.trans g.2.1
  have hc := ((hb.trans g.2.2.1).trans g.2.2.2.1).trans_le g.2.2.2.2.1
  have hx := Wu04FactorEnvelopes.lower_le_log ((one_le_div g.1).mpr g.2.1.le)
  have hz := Wu04FactorEnvelopes.lower_le_log ((one_le_div hc).mpr g.2.2.2.2.2.le)
  obtain ⟨hx0,hd,hz0⟩ := rect_factors i
  exact mul_le_mul (mul_le_mul_of_nonneg_right hx hd.le) hz hz0.le
    (mul_nonneg (hx0.le.trans hx) hd.le)

theorem curve_paid (i : Fin 3) : curveLower i≤geometricMass 1 (T i) := by
  have hi : IntegrableOn (fun _ : Fin 3 → ℝ => 1/(b i*(v i)^2*f i)) (T i) :=
    integrableOn_const (by rw [T_volume]; exact ENNReal.ofReal_ne_top)
  have cube := (T_subset i).trans (LowerTripleContinuous.D_subset_cube (original_compact i.succ) 3)
  have hh := setIntegral_mono_on hi (geometricWeight_integrable 1 cube)
    (T_measurable i) (fun _ ht => weight_lower i ht)
  rw [setIntegral_const,T_volume_real] at hh
  change _≤geometricMass 1 (T i) at hh
  convert hh using 1
  simp only [smul_eq_mul]
  unfold curveLower
  ring

theorem union_mass (i : Fin 3) : geometricMass 1 (R i∪T i)=
    geometricMass 1 (R i)+geometricMass 1 (T i) := by
  unfold geometricMass
  exact setIntegral_union (disjoint i) (T_measurable i)
    (geometricWeight_integrable 1 ((R_subset i).trans
      (LowerTripleContinuous.D_subset_cube (original_compact i.succ) 3)))
    (geometricWeight_integrable 1 ((T_subset i).trans
      (LowerTripleContinuous.D_subset_cube (original_compact i.succ) 3)))

theorem kernel_paid (i : Fin 3) {φ : ℝ} (hφ : 2≤φ) :
    LowerTripleContinuous.K (1/(row i).S) (1/(row i).kappa1) (1/(row i).kappa2)
      (1/(row i).kappa3) (1/(row i).s) 3 φ≤Wu04MainTail.cap*lowerMass (row i) 3-gain i := by
  have hk := Wu04RemainingTail.subdomain_paid i 3 ((R_measurable i).union (T_measurable i))
    (union_subset (R_subset i) (T_subset i)) hφ
    (fun _ ht => ht.elim (R_argument i hφ) (T_argument i hφ))
  rw [union_mass] at hk
  have hm := mul_le_mul_of_nonneg_left (add_le_add (rect_paid i) (curve_paid i))
    (sub_nonneg.mpr Wu04ThreeTail.cap_lt_main.le)
  unfold gain
  linarith only [hk,hm]

end

end Wu04RemainingStrongFourthMass

end

section

-- Source: Wu04RemainingStrongCompleteCost

namespace Wu04RemainingStrongCompleteCost

open Wu2008DoubleSieve ActualNineFeedback NodeExtension Wu08OriginalPsiRecovery

open Wu04RemainingCore SecondFunctionalFourSevenths SecondFunctionalJointTail SecondFunctionalGeometricMass

open scoped BigOperators

noncomputable section

def costCap (i : Fin 3) : ℝ := Wu04RemainingStrongPrefixCost.costCap (row i)-
  Wu04RemainingStrongGammaMass.gain i-Wu04RemainingStrongFourthMass.gain i

theorem six_paid (i : Fin 3) {φ : ℝ} (hφ : 2≤φ) :
    (∑ j : Fin 6,LowerTripleContinuous.K (1/(row i).S) (1/(row i).kappa1)
      (1/(row i).kappa2) (1/(row i).kappa3) (1/(row i).s) j φ)≤
    Wu04MainTail.cap*(∑ j : Fin 6,lowerMass (row i) j)-
      Wu04RemainingStrongThird.gain (row i)-Wu04RemainingStrongFourthMass.gain i := by
  have hp (j : Fin 6) : LowerTripleContinuous.K (1/(row i).S) (1/(row i).kappa1)
      (1/(row i).kappa2) (1/(row i).kappa3) (1/(row i).s) j φ≤
      Wu04MainTail.cap*lowerMass (row i) j-
      (if j=2 then Wu04RemainingStrongThird.gain (row i) else 0)-
      (if j=3 then Wu04RemainingStrongFourthMass.gain i else 0) := by
    by_cases h2 : j=2
    · subst j
      simpa only [ite_true,show (2:Fin 6)≠3 by decide,ite_false,sub_zero] using
        Wu04RemainingStrongThird.kernel_paid i hφ
    · by_cases h3 : j=3
      · subst j
        simpa only [h2,ite_false,ite_true,sub_zero] using Wu04RemainingStrongFourthMass.kernel_paid i hφ
      · simpa only [h2,h3,ite_false,sub_zero] using Wu04RemainingLower.lower_paid i j hφ
  have hs := Finset.sum_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin 6))) => hp j)
  simpa only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using hs

theorem joint_paid (i : Fin 3) {φ : ℝ} (hφ : 2≤φ) :
    SecondFunctionalCoupled.kernel (row i) φ≤Wu04RemainingCost.jointCore (row i)-
      Wu04RemainingStrongThird.gain (row i)-Wu04RemainingStrongFourthMass.gain i := by
  have hl := six_paid i hφ
  have hf := Finset.sum_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin 4))) =>
    four_mass_bound (row i) (original_mother i.succ) (original_s_ge_two i.succ) φ j)
  have hh := Wu04CoupledCostProducer.original_high_le_U20 i.succ φ
  change Wu04HighCoupledSupport.highKernel (row i) φ≤Wu04HighCoupledSupport.U20 (row i) at hh
  unfold SecondFunctionalCoupled.kernel Wu04RemainingCost.jointCore Wu04HighCoupledSupport.highKernel at *
  linarith only [hl,hf,hh]

theorem complete_paid (i : Fin 3) : coupledCostMass (row i)≤costCap i := by
  have hc := original_cost_of_pointwise (fun _ hφ => Wu04RemainingStrongGammaMass.remaining_omega i hφ)
    (fun _ hφ => joint_paid i hφ)
  have he := Wu04RemainingCost.complete_identity (row i) (original_mother i.succ) (original_s_ge_two i.succ)
  have ht := mul_le_mul_of_nonneg_left (Wu04RemainingEnvelope.polynomials_paid i).1
    (show 0≤Wu04MainTail.cap by norm_num [Wu04MainTail.cap])
  have hf := (Wu04RemainingEnvelope.polynomials_paid i).2
  have hh := Wu04RemainingEnvelope.high_paid i
  have hb : Wu04RemainingCost.costCore (row i)≤Wu04RemainingEnvelope.costCap (row i) := by
    unfold Wu04RemainingCost.costCore Wu04RemainingEnvelope.costCap
    linarith only [ht,hf,hh]
  unfold Wu04RemainingStrongGamma.lo Wu04RemainingStrongGamma.hi at hc
  unfold costCap Wu04RemainingStrongPrefixCost.costCap
  linarith only [hc,he,hb]

theorem actual_remaining (i : Fin 3) {δ : ℝ} (hd : 0<δ) (hh : δ≤1/10) :
    Wu04RemainingStrongClassical.certificate (row i)/5-2*costCap i/(5*(1-2*δ))+
      coupledFeedback (row i) (actualNine δ)≤wuImprovementLimit true δ (row i).s :=
  actual_of_paid (coupledRow_geometry i.succ) (Wu04RemainingStrongClassical.complete_paid i)
    (complete_paid i) hd hh

end

end Wu04RemainingStrongCompleteCost

end

section

-- Source: Wu04RemainingStrongPublication

namespace Wu04RemainingStrongPublication

open Wu2008DoubleSieve Wu04RemainingCore Wu04RemainingStrongCompleteCost

open Wu04RemainingStrongClassical Wu04FactorEnvelopes Wu04WholeCollection

open SharpLogRecurrence JointLogTotalComparison

noncomputable section

def slack (i : Fin 3) : ℝ := certificate (row i)-2*costCap i-5*publication i

theorem slack_zero : 0<slack (0 : Fin 3) := by
  simp only [slack,costCap,Wu04RemainingStrongPrefixCost.costCap,
    Wu04RemainingStrongGammaMass.gain,Wu04RemainingStrongGammaMass.massLower,
    Wu04RemainingStrongGamma.lo,Wu04RemainingStrongGamma.hi,Wu04RemainingStrongGamma.cut,
    Wu04RemainingStrongFourthMass.gain,Wu04RemainingStrongFourthMass.rectLower,
    Wu04RemainingStrongFourthMass.curveLower,Wu04RemainingStrongFourthVolume.area,
    Wu04RemainingStrongFourth.a,Wu04RemainingStrongFourth.b,Wu04RemainingStrongFourth.c,
    Wu04RemainingStrongFourth.f,Wu04RemainingStrongFourth.r,Wu04RemainingStrongFourth.rc,
    Wu04RemainingStrongFourth.v,publication,row,ActualNineFeedback.coupledRow,SecondFunctionalPositive.parameters,
    Matrix.cons_val_zero,Matrix.cons_val_succ]
  norm_num [min_def,certificate,jS,jK,lS,lK,chainLow,chainUp,Wu04RemainingClassical.lCertificate,
    Wu04WholePayment.paidJ,Wu04WholePayment.paidL,Wu04MainClassical.a,
    paid,signedLow,low,up,ratio,yl,yu,rest,pay,upperPay,
    Wu04MainPayment.pS,Wu04MainPayment.qS,Wu04MainPayment.pK,Wu04MainPayment.qK,
    Wu04MainPayment.lS,Wu04MainPayment.uS,Wu04MainPayment.lK,Wu04MainPayment.uK,
    Wu04FactorJPrimitive.c0,Wu04FactorJPrimitive.c1,Wu04FactorJPrimitive.cubic,
    Wu04FactorJPrimitive.h2,Wu04FactorJPrimitive.h3,Wu04FactorLPrimitive.rationalPart,
    Wu04RemainingEnvelope.costCap,Wu04RemainingEnvelope.tripleCap,Wu04RemainingEnvelope.fourCap,
    Wu04RemainingEnvelope.highCap,Wu04RemainingEnvelope.lx,Wu04RemainingEnvelope.ux,
    Wu04RemainingEnvelope.ly,Wu04RemainingEnvelope.uy,Wu04RemainingEnvelope.lz,Wu04RemainingEnvelope.uz,
    Wu04RemainingEnvelope.lw,Wu04RemainingEnvelope.uw,Wu04RemainingStrongThird.gain,
    Wu04RemainingStrongThird.massLower,Wu04MainTail.cap,Wu04ThreeTail.cap,Wu04RecoverGamma.d,
    lower,upper,leftFactor,rightFactor,lowerLog,V,upperLog,
    SecondFunctionalParameters.row2,SecondFunctionalParameters.row3,SecondFunctionalParameters.row4]

theorem slack_one : 0<slack (Fin.succ (0 : Fin 2)) := by
  simp only [slack,costCap,Wu04RemainingStrongPrefixCost.costCap,
    Wu04RemainingStrongGammaMass.gain,Wu04RemainingStrongGammaMass.massLower,
    Wu04RemainingStrongGamma.lo,Wu04RemainingStrongGamma.hi,Wu04RemainingStrongGamma.cut,
    Wu04RemainingStrongFourthMass.gain,Wu04RemainingStrongFourthMass.rectLower,
    Wu04RemainingStrongFourthMass.curveLower,Wu04RemainingStrongFourthVolume.area,
    Wu04RemainingStrongFourth.a,Wu04RemainingStrongFourth.b,Wu04RemainingStrongFourth.c,
    Wu04RemainingStrongFourth.f,Wu04RemainingStrongFourth.r,Wu04RemainingStrongFourth.rc,
    Wu04RemainingStrongFourth.v,publication,row,ActualNineFeedback.coupledRow,SecondFunctionalPositive.parameters,
    Matrix.cons_val_zero,Matrix.cons_val_succ]
  norm_num [min_def,certificate,jS,jK,lS,lK,chainLow,chainUp,Wu04RemainingClassical.lCertificate,
    Wu04WholePayment.paidJ,Wu04WholePayment.paidL,Wu04MainClassical.a,
    paid,signedLow,low,up,ratio,yl,yu,rest,pay,upperPay,
    Wu04MainPayment.pS,Wu04MainPayment.qS,Wu04MainPayment.pK,Wu04MainPayment.qK,
    Wu04MainPayment.lS,Wu04MainPayment.uS,Wu04MainPayment.lK,Wu04MainPayment.uK,
    Wu04FactorJPrimitive.c0,Wu04FactorJPrimitive.c1,Wu04FactorJPrimitive.cubic,
    Wu04FactorJPrimitive.h2,Wu04FactorJPrimitive.h3,Wu04FactorLPrimitive.rationalPart,
    Wu04RemainingEnvelope.costCap,Wu04RemainingEnvelope.tripleCap,Wu04RemainingEnvelope.fourCap,
    Wu04RemainingEnvelope.highCap,Wu04RemainingEnvelope.lx,Wu04RemainingEnvelope.ux,
    Wu04RemainingEnvelope.ly,Wu04RemainingEnvelope.uy,Wu04RemainingEnvelope.lz,Wu04RemainingEnvelope.uz,
    Wu04RemainingEnvelope.lw,Wu04RemainingEnvelope.uw,Wu04RemainingStrongThird.gain,
    Wu04RemainingStrongThird.massLower,Wu04MainTail.cap,Wu04ThreeTail.cap,Wu04RecoverGamma.d,
    lower,upper,leftFactor,rightFactor,lowerLog,V,upperLog,
    SecondFunctionalParameters.row2,SecondFunctionalParameters.row3,SecondFunctionalParameters.row4]

theorem slack_two : 0<slack (Fin.succ (Fin.succ (0 : Fin 1))) := by
  simp only [slack,costCap,Wu04RemainingStrongPrefixCost.costCap,
    Wu04RemainingStrongGammaMass.gain,Wu04RemainingStrongGammaMass.massLower,
    Wu04RemainingStrongGamma.lo,Wu04RemainingStrongGamma.hi,Wu04RemainingStrongGamma.cut,
    Wu04RemainingStrongFourthMass.gain,Wu04RemainingStrongFourthMass.rectLower,
    Wu04RemainingStrongFourthMass.curveLower,Wu04RemainingStrongFourthVolume.area,
    Wu04RemainingStrongFourth.a,Wu04RemainingStrongFourth.b,Wu04RemainingStrongFourth.c,
    Wu04RemainingStrongFourth.f,Wu04RemainingStrongFourth.r,Wu04RemainingStrongFourth.rc,
    Wu04RemainingStrongFourth.v,publication,row,ActualNineFeedback.coupledRow,SecondFunctionalPositive.parameters,
    Matrix.cons_val_zero,Matrix.cons_val_succ]
  norm_num [min_def,certificate,jS,jK,lS,lK,chainLow,chainUp,Wu04RemainingClassical.lCertificate,
    Wu04WholePayment.paidJ,Wu04WholePayment.paidL,Wu04MainClassical.a,
    paid,signedLow,low,up,ratio,yl,yu,rest,pay,upperPay,
    Wu04MainPayment.pS,Wu04MainPayment.qS,Wu04MainPayment.pK,Wu04MainPayment.qK,
    Wu04MainPayment.lS,Wu04MainPayment.uS,Wu04MainPayment.lK,Wu04MainPayment.uK,
    Wu04FactorJPrimitive.c0,Wu04FactorJPrimitive.c1,Wu04FactorJPrimitive.cubic,
    Wu04FactorJPrimitive.h2,Wu04FactorJPrimitive.h3,Wu04FactorLPrimitive.rationalPart,
    Wu04RemainingEnvelope.costCap,Wu04RemainingEnvelope.tripleCap,Wu04RemainingEnvelope.fourCap,
    Wu04RemainingEnvelope.highCap,Wu04RemainingEnvelope.lx,Wu04RemainingEnvelope.ux,
    Wu04RemainingEnvelope.ly,Wu04RemainingEnvelope.uy,Wu04RemainingEnvelope.lz,Wu04RemainingEnvelope.uz,
    Wu04RemainingEnvelope.lw,Wu04RemainingEnvelope.uw,Wu04RemainingStrongThird.gain,
    Wu04RemainingStrongThird.massLower,Wu04MainTail.cap,Wu04ThreeTail.cap,Wu04RecoverGamma.d,
    lower,upper,leftFactor,rightFactor,lowerLog,V,upperLog,
    SecondFunctionalParameters.row2,SecondFunctionalParameters.row3,SecondFunctionalParameters.row4]

theorem slack_pos (i : Fin 3) : 0<slack i := by
  have h : ∀ i : Fin 3,0<slack i := by
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    exact ⟨slack_zero,slack_one,slack_two⟩
  exact h i

end

end Wu04RemainingStrongPublication

end

section

-- Source: Wu04RemainingStrongPaid

namespace Wu04RemainingStrongPaid

open Wu2008DoubleSieve ActualNineFeedback NodeExtension Wu08OriginalPsiRecovery

open Wu04RemainingCore Wu04RemainingStrongCompleteCost Wu04RemainingStrongPublication

noncomputable section

def deltaDebit (i : Fin 3) (δ : ℝ) : ℝ := 4*δ*costCap i/(5*(1-2*δ))

theorem actual_with_slack (i : Fin 3) {δ : ℝ} (hd : 0<δ) (hh : δ≤1/10) :
    publication i+slack i/5-deltaDebit i δ+coupledFeedback (row i) (actualNine δ)≤
      wuImprovementLimit true δ (row i).s := by
  have he : publication i+slack i/5-deltaDebit i δ=
      Wu04RemainingStrongClassical.certificate (row i)/5-2*costCap i/(5*(1-2*δ)) := by
    unfold slack deltaDebit
    have hn : 1-2*δ≠0 := by linarith only [hh]
    field_simp
    ring
  rw [he]
  exact actual_remaining i hd hh

def deltaRadius (i : Fin 3) : ℝ := min (1/10) (slack i/(8*(|costCap i|+slack i)))

set_option maxHeartbeats 1000000 in

theorem deltaRadius_pos (i : Fin 3) : 0<deltaRadius i := by
  unfold deltaRadius
  have hcap : (0 : ℝ) < 1 / 10 := by norm_num
  have hsum : 0 < |costCap i| + slack i := by
    exact add_pos_of_nonneg_of_pos (abs_nonneg (costCap i)) (slack_pos i)
  have hden : 0 < 8 * (|costCap i| + slack i) :=
    mul_pos (by norm_num : (0 : ℝ) < 8) hsum
  exact lt_min hcap (div_pos (slack_pos i) hden)

theorem deltaDebit_le_slack (i : Fin 3) {δ : ℝ} (hd : 0<δ) (hr : δ≤ deltaRadius i) :
    deltaDebit i δ≤ slack i/5 := by
  have hh : δ≤1/10 := hr.trans (min_le_left _ _)
  have hs := slack_pos i
  have hab : 0<8*(|costCap i|+slack i) :=
    mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (abs_nonneg _) hs)
  have hsmall := (le_div_iff₀ hab).mp (hr.trans (min_le_right _ _))
  have hcost := mul_le_mul_of_nonneg_left (le_abs_self (costCap i)) hd.le
  unfold deltaDebit
  apply (div_le_iff₀ (show 0<5*(1-2*δ) by linarith only [hh])).mpr
  nlinarith only [hsmall,hcost,mul_nonneg hd.le hs.le,mul_nonneg hd.le (abs_nonneg (costCap i))]

theorem actual_small_delta (i : Fin 3) {δ : ℝ} (hd : 0<δ) (hr : δ≤ deltaRadius i) :
    publication i+coupledFeedback (row i) (actualNine δ)≤ wuImprovementLimit true δ (row i).s := by
  have hh : δ≤1/10 := hr.trans (min_le_left _ _)
  linarith only [actual_with_slack i hd hh,deltaDebit_le_slack i hd hr]

end

end Wu04RemainingStrongPaid

end

section

-- Source: Wu04RemainingStrongFourRows

namespace Wu04RemainingStrongFourRows

open Wu2008DoubleSieve ActualNineFeedback NodeExtension Wu08OriginalPsiRecovery

noncomputable section

def firstRadius : ℝ := min (1/10)
  (Wu04CurvePaid.slack/(8*(|Wu04CurveCost.costCap|+Wu04CurvePaid.slack)))

theorem firstRadius_pos : 0<firstRadius := by
  apply lt_min (by norm_num)
  exact div_pos Wu04CurvePaid.slack_pos
    (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (abs_nonneg _) Wu04CurvePaid.slack_pos))

theorem first_small {δ : ℝ} (hd : 0<δ) (hr : δ≤firstRadius) :
    Wu04CurvePaid.publication+coupledFeedback SecondFunctionalParameters.row1 (actualNine δ) ≤
      wuImprovementLimit true δ SecondFunctionalParameters.row1.s := by
  have hh : δ≤1/10 := hr.trans (min_le_left _ _)
  have hs := Wu04CurvePaid.slack_pos
  have hp : 0<8*(|Wu04CurveCost.costCap|+Wu04CurvePaid.slack) :=
    mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (abs_nonneg _) hs)
  have hsmall := (le_div_iff₀ hp).mp (hr.trans (min_le_right _ _))
  have hc := mul_le_mul_of_nonneg_left (le_abs_self Wu04CurveCost.costCap) hd.le
  have hdebit : Wu04CurvePaid.deltaDebit δ≤Wu04CurvePaid.slack/5 := by
    unfold Wu04CurvePaid.deltaDebit
    apply (div_le_iff₀ (show 0<5*(1-2*δ) by linarith only [hh])).mpr
    nlinarith only [hsmall,hc,mul_nonneg hd.le hs.le,
      mul_nonneg hd.le (abs_nonneg Wu04CurveCost.costCap)]
  linarith only [Wu04CurvePaid.actual_with_slack hd hh,hdebit]

def commonRadius : ℝ := min firstRadius
  (min (Wu04RemainingStrongPaid.deltaRadius 0)
    (min (Wu04RemainingStrongPaid.deltaRadius 1) (Wu04RemainingStrongPaid.deltaRadius 2)))

theorem commonRadius_pos : 0<commonRadius :=
  lt_min firstRadius_pos (lt_min (Wu04RemainingStrongPaid.deltaRadius_pos 0)
    (lt_min (Wu04RemainingStrongPaid.deltaRadius_pos 1) (Wu04RemainingStrongPaid.deltaRadius_pos 2)))

theorem commonRadius_le (i : Fin 3) : commonRadius≤Wu04RemainingStrongPaid.deltaRadius i := by
  have h := min_le_right firstRadius
    (min (Wu04RemainingStrongPaid.deltaRadius 0)
      (min (Wu04RemainingStrongPaid.deltaRadius 1) (Wu04RemainingStrongPaid.deltaRadius 2)))
  change commonRadius≤_ at h
  have h0 := h.trans (min_le_left _ _)
  have h12 := h.trans (min_le_right _ _)
  have h1 := h12.trans (min_le_left _ _)
  have h2 := h12.trans (min_le_right _ _)
  have hall : ∀ i : Fin 3,commonRadius≤Wu04RemainingStrongPaid.deltaRadius i := by
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    exact ⟨h0,h1,h2⟩
  exact hall i

theorem four_actual_same_delta : ∃ d : ℝ,0<d ∧ d≤1/10 ∧
    ∀ δ : ℝ,0<δ → δ≤d →
      (Wu04CurvePaid.publication+coupledFeedback SecondFunctionalParameters.row1 (actualNine δ)≤
        wuImprovementLimit true δ SecondFunctionalParameters.row1.s) ∧
      (∀ i : Fin 3,Wu04RemainingCore.publication i+
        coupledFeedback (Wu04RemainingCore.row i) (actualNine δ)≤
          wuImprovementLimit true δ (Wu04RemainingCore.row i).s) := by
  have hf : commonRadius≤firstRadius := min_le_left _ _
  refine ⟨commonRadius,commonRadius_pos,hf.trans (min_le_left _ _),?_⟩
  intro δ hd hr
  exact ⟨first_small hd (hr.trans hf),fun i =>
    Wu04RemainingStrongPaid.actual_small_delta i hd (hr.trans (commonRadius_le i))⟩

end

end Wu04RemainingStrongFourRows

end

section

-- Source: Wu04FirstCore

namespace Wu04FirstCore

open Wu2008DoubleSieve ActualNineFeedback NodeExtension Real Set MeasureTheory

noncomputable section

theorem psi_identity (s S : ℝ) : firstFunctionalGainPsiOne s S =
    fourthRowClassicalJ s S / 2 - fourthRowClassicalL S - omega3XIntegralEnvelope s S := by
  unfold firstFunctionalGainPsiOne fourthRowClassicalJ fourthRowClassicalL
  ring

def publication : Fin 5 → ℝ := ![9405211/1000000000,6558950/1000000000,
  3536751/1000000000,1056651/1000000000,0]

theorem terminal_cost : omega3XIntegralEnvelope (firstNode 4) (firstS 4)=0 := by
  rw [show firstS (4:Fin 5)=3 from rfl,show firstNode (4:Fin 5)=3 by norm_num [firstNode]]
  exact omega3XIntegralEnvelope_self _

theorem terminal_psi : firstFunctionalGainPsiOne (firstNode 4) (firstS 4)=publication 4 := by
  rw [psi_identity,terminal_cost,show firstS (4:Fin 5)=3 from rfl,
    show firstNode (4:Fin 5)=3 by norm_num [firstNode],show publication (4:Fin 5)=0 from rfl]
  norm_num [fourthRowClassicalJ,fourthRowClassicalL]

theorem terminal_actual {δ : ℝ} (hd : 0<δ) (hh : δ≤1/10) :
    publication 4+firstFeedback (actualNine δ) (firstNode 4) (firstS 4) ≤
      wuImprovementLimit true δ (firstNode 4) := by
  have g := first_geometry 4
  have h := first_actual hd hh g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2
  rwa [terminal_cost,terminal_psi,mul_zero,sub_zero] at h

theorem cost_geometry (i : Fin 5) :
    1/10≤1/firstS i ∧ 1/firstS i≤1/firstNode i ∧
      (3+1/Wu04MainTail.cap)*(1/firstNode i)≤2 := by
  revert i
  simp only [firstNode,firstS,Fin.forall_fin_succ,Fin.forall_fin_zero,and_true,
    Matrix.cons_val_zero,Matrix.cons_val_succ]
  norm_num [Wu04MainTail.cap]

end

end Wu04FirstCore

end

section

-- Source: Wu04FirstClassical

namespace Wu04FirstClassical

open Wu2008DoubleSieve ActualNineFeedback Real

open Wu04RemainingStrongClassical Wu04WholePayment Wu04WholeCollection Wu04FactorJPrimitive

noncomputable section

def jPaid (i : Fin 4) : ℝ :=
  paidJ (firstNode i.castSucc) (firstS i.castSucc)
    (chainLow Wu04MainPayment.pK (firstS i.castSucc/firstNode i.castSucc))
    (chainLow Wu04MainPayment.qK ((firstS i.castSucc-1)/(firstNode i.castSucc-1)))

def lPaid (i : Fin 4) : ℝ :=
  paidL (firstS i.castSucc)
    (chainLow Wu04MainPayment.lK (firstS i.castSucc-2))
    (chainUp Wu04MainPayment.uK ((firstS i.castSucc-1)/2))

def classicalPaid (i : Fin 4) : ℝ := jPaid i/2-lPaid i

theorem geometry (i : Fin 4) :
    2<firstNode i.castSucc ∧ firstNode i.castSucc≤ firstS i.castSucc ∧
    1<Wu04MainClassical.a (firstNode i.castSucc) (firstS i.castSucc) ∧
    Wu04MainClassical.a (firstNode i.castSucc) (firstS i.castSucc)≠3 := by
  revert i
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true,
    firstS,Fin.castSucc_zero,Fin.castSucc_succ,Matrix.cons_val_zero,Matrix.cons_val_succ]
  norm_num [firstNode,Wu04MainClassical.a]

theorem j_paid (i : Fin 4) : jPaid i≤ fourthRowClassicalJ (firstNode i.castSucc) (firstS i.castSucc) := by
  have g := geometry i
  apply le_trans _ (actual_lower g.1 g.2.1 g.2.2.1 g.2.2.2)
  have hgen {B A : ℝ} (hB : 1<B) (hA : 1<A) (ha : 1≤ Wu04MainClassical.a B A)
      (hl1 : 0<yl B A (3*Wu04MainClassical.a B A-1))
      (hu1 : 0<yu A A (3*Wu04MainClassical.a B A-1))
      (hl2 : 0<yl B (3*A) (Wu04MainClassical.a B A-3))
      (hu2 : 0<yu A (3*A) (Wu04MainClassical.a B A-3))
      (hc1 : 0≤ c1 1 (-4*Wu04MainClassical.a B A) A (3*Wu04MainClassical.a B A-1))
      (hc2 : 0≤ c1 (1/3) (-4*Wu04MainClassical.a B A/3) (3*A) (Wu04MainClassical.a B A-3))
      (hq : 0≤ chainLow Wu04MainPayment.qK ((A-1)/(B-1))) :
      paidJ B A (chainLow Wu04MainPayment.pK (A/B))
        (chainLow Wu04MainPayment.qK ((A-1)/(B-1)))≤ lowerJ B A :=
    pay_j hB hA ha hl1 hu1 hl2 hu2 hc1 hc2
      (chain_bounds _ (by norm_num [Wu04MainPayment.pK]) (div_pos (by linarith) (by linarith))).1
      (chain_bounds _ (by norm_num [Wu04MainPayment.qK]) (div_pos (by linarith) (by linarith))).1 hq
  clear g
  revert i
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals unfold jPaid
  all_goals apply hgen
  all_goals simp only [firstS,Fin.castSucc_zero,Fin.castSucc_succ,
    Matrix.cons_val_zero,Matrix.cons_val_succ]
  all_goals norm_num [firstNode,Wu04MainClassical.a,
    yl,yu,c1,cubic,chainLow,Wu04MainPayment.qK,Wu04WholeCollection.pay,
    low,Wu04FactorEnvelopes.lower,Wu04FactorEnvelopes.upper,
    Wu04FactorEnvelopes.leftFactor,Wu04FactorEnvelopes.rightFactor,
    SharpLogRecurrence.lowerLog,SharpLogRecurrence.upperLog,JointLogTotalComparison.V]

theorem l_paid (i : Fin 4) : fourthRowClassicalL (firstS i.castSucc)≤ lPaid i := by
  have g := first_geometry i.castSucc
  apply (Wu04FactorLPrimitive.actual_upper g.2.2.1).trans
  exact pay_l g.2.2.1
    (chain_bounds _ (by norm_num [Wu04MainPayment.lK]) (by linarith only [g.2.2.1])).1
    (chain_bounds _ (by norm_num [Wu04MainPayment.uK]) (by linarith only [g.2.2.1])).2

theorem classical_paid (i : Fin 4) : classicalPaid i≤
    fourthRowClassicalJ (firstNode i.castSucc) (firstS i.castSucc)/2-
      fourthRowClassicalL (firstS i.castSucc) := by
  unfold classicalPaid
  linarith only [j_paid i,l_paid i]

end

end Wu04FirstClassical

end

section

-- Source: Wu04FirstIntegration

namespace Wu04FirstIntegration

open Wu2008DoubleSieve Set MeasureTheory

noncomputable section

theorem inner_cont {F : ℝ→ℝ→ℝ→ℝ}
    (hF : Continuous (fun p : ℝ×ℝ×ℝ => F p.1 p.2.1 p.2.2))
    {v : ℝ×ℝ→ℝ} (hv : Continuous v) (h : ℝ) :
    Continuous (fun p : ℝ×ℝ => ∫ c in v p..h,F p.1 p.2 c) :=
  Omega3ElementaryRegularity.continuous_moving
    (hF.comp (show Continuous (fun p : (ℝ×ℝ)×ℝ => (p.1.1,p.1.2,p.2)) by fun_prop))
    hv continuous_const

theorem outer_cont {F : ℝ→ℝ→ℝ→ℝ}
    (hF : Continuous (fun p : ℝ×ℝ×ℝ => F p.1 p.2.1 p.2.2))
    {v : ℝ×ℝ→ℝ} (hv : Continuous v) (r h : ℝ) :
    Continuous (fun a => ∫ b in a..r,∫ c in v (a,b)..h,F a b c) :=
  Omega3ElementaryRegularity.continuous_moving (inner_cont hF hv h) continuous_id continuous_const

theorem ordered_sub {F G : ℝ→ℝ→ℝ→ℝ}
    (hF : Continuous (fun p : ℝ×ℝ×ℝ => F p.1 p.2.1 p.2.2))
    (hG : Continuous (fun p : ℝ×ℝ×ℝ => G p.1 p.2.1 p.2.2)) (l h : ℝ) :
    (∫ a in l..h,∫ b in a..h,∫ c in b..h,F a b c-G a b c)=
    (∫ a in l..h,∫ b in a..h,∫ c in b..h,F a b c)-
    (∫ a in l..h,∫ b in a..h,∫ c in b..h,G a b c) := by
  have hi (a b : ℝ) : (∫ c in b..h,F a b c-G a b c)=
      (∫ c in b..h,F a b c)-(∫ c in b..h,G a b c) :=
    intervalIntegral.integral_sub
      ((hF.comp (show Continuous (fun c : ℝ => (a,b,c)) by fun_prop)).intervalIntegrable _ _)
      ((hG.comp (show Continuous (fun c : ℝ => (a,b,c)) by fun_prop)).intervalIntegrable _ _)
  have hm (a : ℝ) : (∫ b in a..h,(∫ c in b..h,F a b c)-(∫ c in b..h,G a b c))=
      (∫ b in a..h,∫ c in b..h,F a b c)-(∫ b in a..h,∫ c in b..h,G a b c) :=
    intervalIntegral.integral_sub
      (((inner_cont hF continuous_snd h).comp (show Continuous (fun b : ℝ => (a,b)) by fun_prop)).intervalIntegrable _ _)
      (((inner_cont hG continuous_snd h).comp (show Continuous (fun b : ℝ => (a,b)) by fun_prop)).intervalIntegrable _ _)
  simp_rw [hi,hm]
  exact intervalIntegral.integral_sub
    ((outer_cont hF continuous_snd h h).intervalIntegrable _ _)
    ((outer_cont hG continuous_snd h h).intervalIntegrable _ _)

theorem block_mono {F G : ℝ→ℝ→ℝ→ℝ}
    (hF : Continuous (fun p : ℝ×ℝ×ℝ => F p.1 p.2.1 p.2.2))
    (hG : Continuous (fun p : ℝ×ℝ×ℝ => G p.1 p.2.1 p.2.2))
    {l r h : ℝ} (hlr : l≤ r) (hrh : r≤ h)
    (hp : ∀ a∈Icc l r,∀ b∈Icc a r,∀ c∈Icc r h,F a b c≤ G a b c) :
    (∫ a in l..r,∫ b in a..r,∫ c in r..h,F a b c)≤
      ∫ a in l..r,∫ b in a..r,∫ c in r..h,G a b c := by
  apply intervalIntegral.integral_mono_on hlr
    ((outer_cont hF (continuous_const (y:=r)) r h).intervalIntegrable _ _)
    ((outer_cont hG (continuous_const (y:=r)) r h).intervalIntegrable _ _)
  intro a ha
  apply intervalIntegral.integral_mono_on ha.2
    (((inner_cont hF (continuous_const (y:=r)) h).comp (show Continuous (fun b : ℝ => (a,b)) by fun_prop)).intervalIntegrable _ _)
    (((inner_cont hG (continuous_const (y:=r)) h).comp (show Continuous (fun b : ℝ => (a,b)) by fun_prop)).intervalIntegrable _ _)
  intro b hb
  exact intervalIntegral.integral_mono_on hrh
    ((hF.comp (show Continuous (fun c : ℝ => (a,b,c)) by fun_prop)).intervalIntegrable _ _)
    ((hG.comp (show Continuous (fun c : ℝ => (a,b,c)) by fun_prop)).intervalIntegrable _ _)
    (fun c hc => hp a ha b hb c hc)

end

end Wu04FirstIntegration

end

section

-- Source: Wu04FirstCost

namespace Wu04FirstCost

open Wu2008DoubleSieve ActualNineFeedback Set MeasureTheory Real

open Wu04RecoverGamma Wu04FirstIntegration

open SecondFunctionalGeometricMass

noncomputable section

def lo (i : Fin 5) : ℝ := 1/firstS i

def hi (i : Fin 5) : ℝ := 1/firstNode i

def cut (i : Fin 5) : ℝ := (2-hi i)/5

theorem geometry (i : Fin 5) : 1/10≤ lo i ∧ 0<lo i ∧ lo i≤ cut i ∧ cut i≤ hi i := by
  revert i
  simp only [lo,hi,cut,firstNode,firstS,Fin.forall_fin_succ,Fin.forall_fin_zero,
    and_true,Matrix.cons_val_zero,Matrix.cons_val_succ]
  norm_num

theorem deficit_nonneg (i : Fin 5) {φ a b c : ℝ} (hφ : 2≤φ)
    (ha : a∈Icc (lo i) (hi i)) (hb : b∈Icc a (hi i)) (hc : c∈Icc b (hi i)) :
    0≤ D φ a b c := by
  have g := geometry i
  have ha0 := g.2.1.trans_le ha.1
  have hb0 := ha0.trans_le hb.1
  have hc0 := hb0.trans_le hc.1
  have ha1 := g.1.trans ha.1
  have hb1 := ha1.trans hb.1
  have hc1 := hb1.trans hc.1
  have paid := Wu04RemainingGamma.kernel_paid hφ (Wu04FirstCore.cost_geometry i).2.2
    ha0 hb0 hc0 ha.2 hb.2 hc.2
  unfold D W
  rw [Omega3ElementaryRegularity.extension_eq ha1 hb1 hc1,
    omega3XIntegralKernelExtension_eq ha1 hb1 hc1]
  linarith only [paid]

theorem deficit_small (i : Fin 5) {φ a b c : ℝ} (hφ : 2≤φ)
    (ha : a∈Icc (lo i) (cut i)) (hb : b∈Icc a (cut i)) (hc : c∈Icc (cut i) (hi i)) :
    d*W a b c≤ D φ a b c := by
  have g := geometry i
  have ha0 := g.2.1.trans_le ha.1
  have hb0 := ha0.trans_le hb.1
  have hc0 := (g.2.1.trans_le g.2.2.1).trans_le hc.1
  have arg : 3≤(φ-a-b-c)/b := by
    apply (le_div_iff₀ hb0).mpr
    have hh := hb.2
    unfold cut at hh
    linarith only [hφ,hb.1,hh,hc.2]
  have paid := div_le_div_of_nonneg_right (Wu04ThreeTail.buchstab_le arg)
    (show 0≤ a*b^2*c by positivity)
  have ha1 := g.1.trans ha.1
  have hb1 := ha1.trans hb.1
  have hc1 := (g.1.trans g.2.2.1).trans hc.1
  unfold D W d
  rw [Omega3ElementaryRegularity.extension_eq ha1 hb1 hc1,
    omega3XIntegralKernelExtension_eq ha1 hb1 hc1]
  unfold omega3XIntegralKernel
  simp only [div_eq_mul_inv] at paid ⊢
  nlinarith only [paid]

theorem deficit_paid (i : Fin 5) {φ : ℝ} (hφ : 2≤φ) :
    d*(∫ a in lo i..cut i,∫ b in a..cut i,∫ c in cut i..hi i,W a b c)≤
      ∫ a in lo i..hi i,∫ b in a..hi i,∫ c in b..hi i,D φ a b c := by
  have g := geometry i
  have subpaid := block_mono (F:=fun a b c => d*W a b c) (G:=D φ)
    (W_cont.const_mul d) (D_cont φ) g.2.2.1 g.2.2.2
    (fun a ha b hb c hc => deficit_small i hφ ha hb hc)
  simp only [intervalIntegral.integral_const_mul] at subpaid
  exact subpaid.trans (Wu04RemainingStrongGamma.ordered_restrict (F:=D φ) g.2.2.1 g.2.2.2
    (D_cont φ) (fun a ha b hb c hc => deficit_nonneg i hφ ha hb hc))

theorem weight_integral (i : Fin 5) :
    (∫ a in lo i..hi i,∫ b in a..hi i,∫ c in b..hi i,W a b c)=
      Elementary.elementaryMomentOne 1 (lo i) (hi i) := by
  have g := geometry i
  have hlh := g.2.2.1.trans g.2.2.2
  calc
    _ = ∫ a in lo i..hi i,∫ b in a..hi i,∫ c in b..hi i,(1:ℝ)/(a*b^2*c) := by
      apply intervalIntegral.integral_congr
      intro a ha
      rw [uIcc_of_le hlh] at ha
      exact Omega3ElementaryRegularity.middle_eq (g.1.trans ha.1) ha.2
    _ = _ := Omega3ElementaryMass.nested_eq_elementary g.2.1 hlh

theorem kernel_integral (i : Fin 5) (φ : ℝ) :
    (∫ a in lo i..hi i,∫ b in a..hi i,∫ c in b..hi i,omega3XIntegralKernelExtension φ a b c)=
      omega3XIntegral (firstNode i) (firstS i) φ := by
  have g := geometry i
  exact omega3XIntegralExtension_eq g.1 (g.2.2.1.trans g.2.2.2)

theorem deficit_identity (i : Fin 5) (φ : ℝ) :
    (∫ a in lo i..hi i,∫ b in a..hi i,∫ c in b..hi i,D φ a b c)=
      Wu04MainTail.cap*Elementary.elementaryMomentOne 1 (lo i) (hi i)-
      omega3XIntegral (firstNode i) (firstS i) φ := by
  have hk : Continuous (fun p : ℝ×ℝ×ℝ => omega3XIntegralKernelExtension φ p.1 p.2.1 p.2.2) :=
    omega3XIntegralKernelExtension_continuous.comp
      (f:=fun p : ℝ×ℝ×ℝ => (φ,p.1,p.2.1,p.2.2))
      (show Continuous (fun p : ℝ×ℝ×ℝ => (φ,p.1,p.2.1,p.2.2)) by fun_prop)
  have h := ordered_sub (F:=fun a b c => Wu04MainTail.cap*W a b c)
    (G:=fun a b c => omega3XIntegralKernelExtension φ a b c)
    (W_cont.const_mul Wu04MainTail.cap) hk (lo i) (hi i)
  simp only [intervalIntegral.integral_const_mul,weight_integral,kernel_integral] at h
  exact h

end

end Wu04FirstCost

end

section

-- Source: Wu04FirstMass

namespace Wu04FirstMass

open Wu2008DoubleSieve ActualNineFeedback Set MeasureTheory Real

open Wu04FirstCost

open Wu04RecoverGamma (W d d_pos)

open SecondFunctionalGeometricMass

noncomputable section

theorem selected_square_exact {l r h : ℝ} (hl : 1/10≤ l) (hlr : l≤ r) (hrh : r≤ h) :
    (∫ a in l..r,∫ b in a..r,∫ c in r..h,W a b c)=
      log (h/r)*(1/l-(1+log (r/l))/r) := by
  have lpos : 0<l := lt_of_lt_of_le (by norm_num) hl
  have rpos := lpos.trans_le hlr
  have hpos := rpos.trans_le hrh
  have inner (a b : ℝ) (ha : l≤ a) (hb : l≤ b) :
      (∫ c in r..h,W a b c)=(log (h/r)/a)*(1/b^2) := by
    calc
      _ = ∫ c in r..h,(1/(a*b^2))*(1/c) := by
        apply intervalIntegral.integral_congr
        intro c hc
        rw [uIcc_of_le hrh] at hc
        rw [show W a b c=1/(a*b^2*c) from Omega3ElementaryRegularity.extension_eq
          (hl.trans ha) (hl.trans hb) ((hl.trans hlr).trans hc.1)]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          integral_one_div_of_pos rpos hpos]
        ring
  have middle (a : ℝ) (ha : a∈Icc l r) :
      (∫ b in a..r,∫ c in r..h,W a b c)=log (h/r)*(1/a^2-(1/r)*(1/a)) := by
    calc
      _ = ∫ b in a..r,(log (h/r)/a)*(1/b^2) := by
        apply intervalIntegral.integral_congr
        intro b hb
        rw [uIcc_of_le ha.2] at hb
        exact inner a b ha.1 (ha.1.trans hb.1)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,Wu04RecoverGammaMass.invsq_integral (lpos.trans_le ha.1) ha.2]
        ring
  have recInt : IntervalIntegrable (fun a : ℝ => 1/a) volume l r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hlr]
    exact continuousOn_const.div continuousOn_id (fun a ha => (lpos.trans_le ha.1).ne')
  calc
    _ = ∫ a in l..r,log (h/r)*(1/a^2-(1/r)*(1/a)) := by
      apply intervalIntegral.integral_congr
      intro a ha
      rw [uIcc_of_le hlr] at ha
      exact middle a ha
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (Wu04RecoverGammaMass.invsq_integrable lpos hlr) (recInt.const_mul _),
        intervalIntegral.integral_const_mul,Wu04RecoverGammaMass.invsq_integral lpos hlr,
        integral_one_div_of_pos lpos rpos]
      ring

def massLower (i : Fin 5) : ℝ := Wu04FactorEnvelopes.lower (hi i/cut i)*
  (1/lo i-(1+Wu04FactorEnvelopes.upper (cut i/lo i))/cut i)

def gain (i : Fin 5) : ℝ := d*massLower i

theorem factors_nonneg (i : Fin 5) : 0≤ Wu04FactorEnvelopes.lower (hi i/cut i) ∧
    0≤1/lo i-(1+Wu04FactorEnvelopes.upper (cut i/lo i))/cut i := by
  revert i
  simp only [lo,hi,cut,firstNode,firstS,Fin.forall_fin_succ,Fin.forall_fin_zero,
    and_true,Matrix.cons_val_zero,Matrix.cons_val_succ]
  norm_num [Wu04FactorEnvelopes.lower,Wu04FactorEnvelopes.upper,
    Wu04FactorEnvelopes.leftFactor,Wu04FactorEnvelopes.rightFactor,
    SharpLogRecurrence.lowerLog,SharpLogRecurrence.upperLog,JointLogTotalComparison.V]

theorem mass_paid (i : Fin 5) : massLower i≤
    ∫ a in lo i..cut i,∫ b in a..cut i,∫ c in cut i..hi i,W a b c := by
  have g := geometry i
  have rpos := g.2.1.trans_le g.2.2.1
  rw [selected_square_exact g.1 g.2.2.1 g.2.2.2]
  have lower := Wu04FactorEnvelopes.lower_le_log ((one_le_div rpos).mpr g.2.2.2)
  have upper := Wu04FactorEnvelopes.log_le_upper ((one_le_div g.2.1).mpr g.2.2.1)
  have fact := div_le_div_of_nonneg_right (add_le_add_right upper 1) rpos.le
  exact mul_le_mul lower (by linarith only [fact]) (factors_nonneg i).2
    ((factors_nonneg i).1.trans lower)

theorem integral_paid (i : Fin 5) {φ : ℝ} (hφ : 2≤φ) :
    omega3XIntegral (firstNode i) (firstS i) φ≤
      Wu04MainTail.cap*Elementary.elementaryMomentOne 1 (lo i) (hi i)-gain i := by
  have hd := deficit_paid i hφ
  rw [deficit_identity] at hd
  have hm := mul_le_mul_of_nonneg_left (mass_paid i) d_pos.le
  unfold gain
  linarith only [hd,hm]

theorem envelope_paid (i : Fin 5) : omega3XIntegralEnvelope (firstNode i) (firstS i)≤
    Wu04MainTail.cap*Elementary.elementaryMomentOne 1 (lo i) (hi i)-gain i := by
  apply csSup_le
  · exact ⟨omega3XIntegral (firstNode i) (firstS i) 2,mem_image_of_mem _ (show (2:ℝ)∈Ici 2 by simp)⟩
  · rintro y ⟨φ,hφ,rfl⟩
    exact integral_paid i hφ

end

end Wu04FirstMass

end

section

-- Source: Wu04FirstCertificate

namespace Wu04FirstCertificate

open Wu2008DoubleSieve ActualNineFeedback NodeExtension Real

open Wu04FirstCost Wu04FirstClassical

open SecondFunctionalGeometricMass.Elementary

noncomputable section

theorem moment_exact (l h : ℝ) : elementaryMomentOne 1 l h =
    (1/l+1/h)*log (h/l)-2/l+2/h := by
  norm_num [elementaryMomentOne,elementaryMomentZero,momentPolynomial]
  ring

def massCap (i : Fin 5) : ℝ :=
  (1/lo i+1/hi i)*Wu04FactorEnvelopes.upper (hi i/lo i)-2/lo i+2/hi i

def costCap (i : Fin 5) : ℝ := Wu04MainTail.cap*massCap i-Wu04FirstMass.gain i

theorem mass_paid (i : Fin 5) : elementaryMomentOne 1 (lo i) (hi i)≤ massCap i := by
  have g := Wu04FirstCost.geometry i
  have hh := g.2.1.trans_le (g.2.2.1.trans g.2.2.2)
  have hl := Wu04FactorEnvelopes.log_le_upper ((one_le_div g.2.1).mpr (g.2.2.1.trans g.2.2.2))
  have hm := mul_le_mul_of_nonneg_left hl (add_nonneg (one_div_nonneg.mpr g.2.1.le) (one_div_nonneg.mpr hh.le))
  rw [moment_exact]
  unfold massCap
  linarith only [hm]

theorem cost_paid (i : Fin 5) : omega3XIntegralEnvelope (firstNode i) (firstS i)≤ costCap i := by
  have he := Wu04FirstMass.envelope_paid i
  have hm := mul_le_mul_of_nonneg_left (mass_paid i)
    (show 0≤ Wu04MainTail.cap by norm_num [Wu04MainTail.cap])
  unfold costCap
  linarith only [he,hm]

def base (i : Fin 4) : ℝ := classicalPaid i-costCap i.castSucc

theorem base_paid (i : Fin 4) : base i≤ firstFunctionalGainPsiOne (firstNode i.castSucc) (firstS i.castSucc) := by
  rw [Wu04FirstCore.psi_identity]
  unfold base
  linarith only [classical_paid i,cost_paid i.castSucc]

theorem actual (i : Fin 4) {δ : ℝ} (hd : 0<δ) (hh : δ≤1/10) :
    base i-deltaLoss δ*costCap i.castSucc+
      firstFeedback (actualNine δ) (firstNode i.castSucc) (firstS i.castSucc)≤
      wuImprovementLimit true δ (firstNode i.castSucc) := by
  have g := first_geometry i.castSucc
  have ha := first_actual hd hh g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2
  have hl : 0≤ deltaLoss δ := by
    unfold deltaLoss
    exact div_nonneg (mul_nonneg (by norm_num) hd.le) (by linarith only [hh])
  have hc := mul_le_mul_of_nonneg_left (cost_paid i.castSucc) hl
  linarith only [ha,hc,base_paid i]

end

end Wu04FirstCertificate

end

section

-- Source: Wu04FirstPublication

namespace Wu04FirstPublication

open Wu2008DoubleSieve ActualNineFeedback Real

open Wu04FirstCore Wu04FirstClassical Wu04FirstCertificate Wu04FirstCost

open Wu04RemainingStrongClassical Wu04WholeCollection Wu04FactorEnvelopes

open SharpLogRecurrence JointLogTotalComparison

noncomputable section

def slack (i : Fin 4) : ℝ := Wu04FirstCertificate.base i-publication i.castSucc

theorem slack_zero : 0<slack (0 : Fin 4) := by
  simp only [slack,Wu04FirstCertificate.base,Wu04FirstCertificate.costCap,massCap,
    Wu04FirstMass.gain,Wu04FirstMass.massLower,Wu04FirstCost.lo,Wu04FirstCost.hi,Wu04FirstCost.cut,
    classicalPaid,jPaid,lPaid,firstNode,firstS,publication,
    Fin.castSucc_zero,Matrix.cons_val_zero]
  norm_num [slack,Wu04FirstCertificate.base,Wu04FirstCertificate.costCap,massCap,
    Wu04FirstMass.gain,Wu04FirstMass.massLower,Wu04RecoverGamma.d,
    lo,hi,cut,firstNode,firstS,publication,classicalPaid,jPaid,lPaid,
    Wu04WholePayment.paidJ,Wu04WholePayment.paidL,Wu04MainClassical.a,
    chainLow,chainUp,paid,signedLow,low,up,ratio,yl,yu,rest,pay,upperPay,
    Wu04MainPayment.pK,Wu04MainPayment.qK,Wu04MainPayment.lK,Wu04MainPayment.uK,
    Wu04FactorJPrimitive.c0,Wu04FactorJPrimitive.c1,Wu04FactorJPrimitive.cubic,
    Wu04FactorJPrimitive.h2,Wu04FactorJPrimitive.h3,Wu04FactorLPrimitive.rationalPart,
    Wu04MainTail.cap,Wu04ThreeTail.cap,lower,upper,leftFactor,rightFactor,lowerLog,V,upperLog]

theorem slack_one : 0<slack (1 : Fin 4) := by
  simp only [slack,Wu04FirstCertificate.base,Wu04FirstCertificate.costCap,massCap,
    Wu04FirstMass.gain,Wu04FirstMass.massLower,Wu04FirstCost.lo,Wu04FirstCost.hi,Wu04FirstCost.cut,
    classicalPaid,jPaid,lPaid,firstNode,firstS,publication]
  norm_num [slack,Wu04FirstCertificate.base,Wu04FirstCertificate.costCap,massCap,
    Wu04FirstMass.gain,Wu04FirstMass.massLower,Wu04RecoverGamma.d,
    lo,hi,cut,firstNode,firstS,publication,classicalPaid,jPaid,lPaid,
    Wu04WholePayment.paidJ,Wu04WholePayment.paidL,Wu04MainClassical.a,
    chainLow,chainUp,paid,signedLow,low,up,ratio,yl,yu,rest,pay,upperPay,
    Wu04MainPayment.pK,Wu04MainPayment.qK,Wu04MainPayment.lK,Wu04MainPayment.uK,
    Wu04FactorJPrimitive.c0,Wu04FactorJPrimitive.c1,Wu04FactorJPrimitive.cubic,
    Wu04FactorJPrimitive.h2,Wu04FactorJPrimitive.h3,Wu04FactorLPrimitive.rationalPart,
    Wu04MainTail.cap,Wu04ThreeTail.cap,lower,upper,leftFactor,rightFactor,lowerLog,V,upperLog]

theorem slack_two : 0<slack (Fin.succ (Fin.succ (0 : Fin 2))) := by
  simp only [slack,Wu04FirstCertificate.base,Wu04FirstCertificate.costCap,massCap,
    Wu04FirstMass.gain,Wu04FirstMass.massLower,Wu04FirstCost.lo,Wu04FirstCost.hi,Wu04FirstCost.cut,
    classicalPaid,jPaid,lPaid,firstNode,firstS,publication,
    Fin.castSucc_zero,Fin.castSucc_succ,Matrix.cons_val_zero,Matrix.cons_val_succ]
  norm_num [slack,Wu04FirstCertificate.base,Wu04FirstCertificate.costCap,massCap,
    Wu04FirstMass.gain,Wu04FirstMass.massLower,Wu04RecoverGamma.d,
    lo,hi,cut,firstNode,firstS,publication,classicalPaid,jPaid,lPaid,
    Wu04WholePayment.paidJ,Wu04WholePayment.paidL,Wu04MainClassical.a,
    chainLow,chainUp,paid,signedLow,low,up,ratio,yl,yu,rest,pay,upperPay,
    Wu04MainPayment.pK,Wu04MainPayment.qK,Wu04MainPayment.lK,Wu04MainPayment.uK,
    Wu04FactorJPrimitive.c0,Wu04FactorJPrimitive.c1,Wu04FactorJPrimitive.cubic,
    Wu04FactorJPrimitive.h2,Wu04FactorJPrimitive.h3,Wu04FactorLPrimitive.rationalPart,
    Wu04MainTail.cap,Wu04ThreeTail.cap,lower,upper,leftFactor,rightFactor,lowerLog,V,upperLog]

theorem slack_three : 0<slack (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1)))) := by
  simp only [slack,Wu04FirstCertificate.base,Wu04FirstCertificate.costCap,massCap,
    Wu04FirstMass.gain,Wu04FirstMass.massLower,Wu04FirstCost.lo,Wu04FirstCost.hi,Wu04FirstCost.cut,
    classicalPaid,jPaid,lPaid,firstNode,firstS,publication,
    Fin.castSucc_zero,Fin.castSucc_succ,Matrix.cons_val_zero,Matrix.cons_val_succ]
  norm_num [slack,Wu04FirstCertificate.base,Wu04FirstCertificate.costCap,massCap,
    Wu04FirstMass.gain,Wu04FirstMass.massLower,Wu04RecoverGamma.d,
    lo,hi,cut,firstNode,firstS,publication,classicalPaid,jPaid,lPaid,
    Wu04WholePayment.paidJ,Wu04WholePayment.paidL,Wu04MainClassical.a,
    chainLow,chainUp,paid,signedLow,low,up,ratio,yl,yu,rest,pay,upperPay,
    Wu04MainPayment.pK,Wu04MainPayment.qK,Wu04MainPayment.lK,Wu04MainPayment.uK,
    Wu04FactorJPrimitive.c0,Wu04FactorJPrimitive.c1,Wu04FactorJPrimitive.cubic,
    Wu04FactorJPrimitive.h2,Wu04FactorJPrimitive.h3,Wu04FactorLPrimitive.rationalPart,
    Wu04MainTail.cap,Wu04ThreeTail.cap,lower,upper,leftFactor,rightFactor,lowerLog,V,upperLog]

end

end Wu04FirstPublication

end

section

-- Source: Wu04FirstPaid

namespace Wu04FirstPaid

open Wu2008DoubleSieve ActualNineFeedback NodeExtension Real

open Wu04FirstCore Wu04FirstPublication

noncomputable section

theorem slack_pos (i : Fin 4) : 0<slack i := by
  have h : ∀ i : Fin 4,0<slack i := by
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    exact ⟨slack_zero,slack_one,slack_two,slack_three⟩
  exact h i

def radius (i : Fin 4) : ℝ := min (1/10)
  (slack i/(8*(|Wu04FirstCertificate.costCap i.castSucc|+slack i)))

theorem radius_pos (i : Fin 4) : 0<radius i := by
  apply lt_min (by norm_num)
  exact div_pos (slack_pos i)
    (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (abs_nonneg _) (slack_pos i)))

theorem actual_with_slack (i : Fin 4) {δ : ℝ} (hd : 0<δ) (hh : δ≤1/10) :
    publication i.castSucc+slack i-deltaLoss δ*Wu04FirstCertificate.costCap i.castSucc+
      firstFeedback (actualNine δ) (firstNode i.castSucc) (firstS i.castSucc)≤
      wuImprovementLimit true δ (firstNode i.castSucc) := by
  have h := Wu04FirstCertificate.actual i hd hh
  unfold slack
  linarith only [h]

theorem debit_le_slack (i : Fin 4) {δ : ℝ} (hd : 0<δ) (hr : δ≤ radius i) :
    deltaLoss δ*Wu04FirstCertificate.costCap i.castSucc≤ slack i := by
  have hh : δ≤1/10 := hr.trans (min_le_left _ _)
  have hs := slack_pos i
  have hp : 0<8*(|Wu04FirstCertificate.costCap i.castSucc|+slack i) :=
    mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (abs_nonneg _) hs)
  have hm := (le_div_iff₀ hp).mp (hr.trans (min_le_right _ _))
  have hc := mul_le_mul_of_nonneg_left (le_abs_self (Wu04FirstCertificate.costCap i.castSucc)) hd.le
  rw [deltaLoss,div_mul_eq_mul_div]
  apply (div_le_iff₀ (show 0<1-2*δ by linarith only [hh])).mpr
  nlinarith only [hm,hc,mul_nonneg hd.le hs.le,
    mul_nonneg hd.le (abs_nonneg (Wu04FirstCertificate.costCap i.castSucc))]

theorem actual_small (i : Fin 4) {δ : ℝ} (hd : 0<δ) (hr : δ≤ radius i) :
    publication i.castSucc+firstFeedback (actualNine δ) (firstNode i.castSucc) (firstS i.castSucc)≤
      wuImprovementLimit true δ (firstNode i.castSucc) := by
  have hh : δ≤1/10 := hr.trans (min_le_left _ _)
  linarith only [actual_with_slack i hd hh,debit_le_slack i hd hr]

def commonRadius : ℝ := min (radius 0) (min (radius 1) (min (radius 2) (radius 3)))

theorem commonRadius_pos : 0<commonRadius :=
  lt_min (radius_pos 0) (lt_min (radius_pos 1) (lt_min (radius_pos 2) (radius_pos 3)))

theorem commonRadius_le (i : Fin 4) : commonRadius≤ radius i := by
  have h0 : commonRadius≤ radius 0 := min_le_left _ _
  have h123 : commonRadius≤ min (radius 1) (min (radius 2) (radius 3)) := min_le_right _ _
  have h1 := h123.trans (min_le_left _ _)
  have h23 := h123.trans (min_le_right _ _)
  have h2 := h23.trans (min_le_left _ _)
  have h3 := h23.trans (min_le_right _ _)
  have hall : ∀ i : Fin 4,commonRadius≤ radius i := by
    simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
    exact ⟨h0,h1,h2,h3⟩
  exact hall i

theorem five_actual {δ : ℝ} (hd : 0<δ) (hh : δ≤1/10) (hr : δ≤ commonRadius) (i : Fin 5) :
    publication i+firstFeedback (actualNine δ) (firstNode i) (firstS i)≤
      wuImprovementLimit true δ (firstNode i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact terminal_actual hd hh
  · exact actual_small j hd (hr.trans (commonRadius_le j))

theorem nine_actual_same_delta : ∃ d : ℝ,0<d ∧ d≤1/10 ∧
    ∀ δ : ℝ,0<δ → δ≤ d →
      (Wu04CurvePaid.publication+coupledFeedback SecondFunctionalParameters.row1 (actualNine δ)≤
        wuImprovementLimit true δ SecondFunctionalParameters.row1.s) ∧
      (∀ i : Fin 3,Wu04RemainingCore.publication i+
        coupledFeedback (Wu04RemainingCore.row i) (actualNine δ)≤
          wuImprovementLimit true δ (Wu04RemainingCore.row i).s) ∧
      (∀ i : Fin 5,publication i+firstFeedback (actualNine δ) (firstNode i) (firstS i)≤
        wuImprovementLimit true δ (firstNode i)) := by
  obtain ⟨d,hd,hdcap,hfour⟩ := Wu04RemainingStrongFourRows.four_actual_same_delta
  refine ⟨min d commonRadius,lt_min hd commonRadius_pos,(min_le_left _ _).trans hdcap,?_⟩
  intro δ hδ hr
  have hδd := hr.trans (min_le_left d commonRadius)
  have h4 := hfour δ hδ hδd
  exact ⟨h4.1,h4.2,fun i => five_actual hδ (hδd.trans hdcap) (hr.trans (min_le_right _ _)) i⟩

end

end Wu04FirstPaid

end

section

-- Source: NineBaseline

namespace NineFeedbackStrength

open Wu2008DoubleSieve ActualNineFeedback NodeExtension

open scoped BigOperators

noncomputable section

def publication (i : Fin 9) : ℝ :=
  Fin.addCases (m := 4) (n := 5) (motive := fun _ => ℝ)
    (fun j => Fin.cases (motive := fun _ => ℝ) Wu04CurvePaid.publication Wu04RemainingCore.publication j)
    Wu04FirstCore.publication i

theorem publication_coupled_succ (i : Fin 3) :
    publication (i.succ.castAdd 5) = Wu04RemainingCore.publication i := by
  simp [publication]

theorem publication_first (i : Fin 5) :
    publication (Fin.natAdd 4 i) = Wu04FirstCore.publication i := by
  simp [publication]

theorem coupled_feedback_index (z : Fin 9 → ℝ) (i : Fin 4) :
    feedback z (i.castAdd 5) = coupledFeedback (coupledRow i) z := by
  simp [feedback, i.isLt]

theorem first_feedback_index (z : Fin 9 → ℝ) (i : Fin 5) :
    feedback z (Fin.natAdd 4 i) = firstFeedback z (firstNode i) (firstS i) := by
  simp [feedback, show ¬ 4+i.val<4 by omega]

theorem first_node_index (i : Fin 5) : firstNode i = upperNode (Fin.natAdd 4 i) := by
  simp only [firstNode, upperNode, Fin.val_natAdd, Nat.cast_add]
  norm_num
  ring

theorem actual_same_delta : ∃ d : ℝ, 0<d ∧ d≤1/10 ∧
    ∀ δ : ℝ, 0<δ → δ≤d → ∀ i : Fin 9,
      publication i + matrixApply feedbackMatrix (actualNine δ) i ≤ actualNine δ i := by
  obtain ⟨d,hd,hcap,hrows⟩ := Wu04FirstPaid.nine_actual_same_delta
  refine ⟨d,hd,hcap,?_⟩
  intro δ hδ hr i
  have h := hrows δ hδ hr
  change publication i + (∑ k, feedbackMatrix i k * actualNine δ k) ≤ actualNine δ i
  rw [← feedback_expansion]
  refine Fin.addCases (m := 4) (n := 5) (fun j => ?_) (fun j => ?_) i
  · rw [coupled_feedback_index]
    change publication (j.castAdd 5) + coupledFeedback (coupledRow j) (actualNine δ) ≤
      wuImprovementLimit true δ (upperNode (j.castAdd 5))
    have hn : (coupledRow j).s = upperNode (j.castAdd 5) := by
      simpa only [upperNode, Fin.val_castAdd] using coupledRow_node j
    rw [← hn]
    refine Fin.cases ?_ (fun k => ?_) j
    · exact h.1
    · rw [publication_coupled_succ]
      exact h.2.1 k
  · rw [publication_first,first_feedback_index]
    change _ ≤ wuImprovementLimit true δ (upperNode (Fin.natAdd 4 j))
    rw [← first_node_index]
    exact h.2.2 j

end

end NineFeedbackStrength

end

section

-- Source: CoupledCMCollectedJ

namespace CoupledCMCollectedJ

open Real FiniteEndpointPayment Wu04WholeCollection

noncomputable section

def cell (S A a b : ℝ) : ℝ :=
  (pa (1+A) (2*A)-pa (-(2*S-A-1)) (-2*(S-A)))*log (b/a)+
  pb (1+A) (2*A)*log ((b+(1+A))/(a+(1+A)))-
  pb (-(2*S-A-1)) (-2*(S-A))*log ((b-(2*S-A-1))/(a-(2*S-A-1)))-
  pc (1+A) (2*A)*(1/(b+(1+A))-1/(a+(1+A)))+
  pc (-(2*S-A-1)) (-2*(S-A))*(1/(b-(2*S-A-1))-1/(a-(2*S-A-1)))-
  pd (1+A) (2*A)/2*(1/(b+(1+A))^2-1/(a+(1+A))^2)+
  pd (-(2*S-A-1)) (-2*(S-A))/2*
    (1/(b-(2*S-A-1))^2-1/(a-(2*S-A-1))^2)

end

end CoupledCMCollectedJ

end

section

-- Source: SigmaExistingInner

namespace SigmaExistingLogError

open Real Set MeasureTheory NodeExtension

open Wu2008DoubleSieve SharpLogRecurrence JointLogTotalComparison

open scoped Interval

noncomputable section

def enhanced (x : ℝ) : ℝ := lowerLog x+(4/7)*(upperLog x-lowerLog x)

end

end SigmaExistingLogError

end

section

-- Source: Wu04BypassCells

noncomputable section

namespace Wu04Bypass

open Real Set MeasureTheory NodeExtension ActualNineFeedback FirstFeedbackIntegrals

open scoped Interval BigOperators

def cell (S a b : ℝ) : ℝ :=
  (b - a) * (a + b - 2 * (S - 2)) / (2 * b * (b + 1))

theorem log_lower {S t : ℝ} (hS : 3 ≤ S) (ht : S - 2 ≤ t) :
    (t - (S - 2)) / (t + 1) ≤ log ((t + 1) / (S - 1)) := by
  have hs : 0 < S - 1 := by linarith
  have ht1 : 0 < t + 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hs ht1)
  rw [Real.log_div hs.ne' ht1.ne'] at h
  rw [Real.log_div ht1.ne' hs.ne']
  have he : (t - (S - 2)) / (t + 1) = 1 - (S - 1) / (t + 1) := by
    field_simp
    ring
  rw [he]
  linarith only [h]

theorem cell_le_integral {S a b : ℝ} (hS : 3 ≤ S) (ha : S - 2 ≤ a) (hab : a ≤ b) :
    cell S a b ≤ ∫ t in a..b, log ((t + 1) / (S - 1)) / t := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans_le hab
  have hi : IntervalIntegrable (fun t : ℝ => (t - (S - 2)) / (b * (b + 1))) volume a b :=
    (by fun_prop : Continuous (fun t : ℝ => (t - (S - 2)) / (b * (b + 1)))).intervalIntegrable a b
  have hj : IntervalIntegrable (fun t : ℝ => log ((t + 1) / (S - 1)) / t) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc (h := hab)
    intro t ht
    have ht0 : 0 < t := ha0.trans_le ht.1
    have ht1 : 0 < t + 1 := by linarith
    have hs : 0 < S - 1 := by linarith
    fun_prop (disch := positivity)
  have he : (∫ t in a..b, (t - (S - 2)) / (b * (b + 1))) = cell S a b := by
    have hd (t : ℝ) : HasDerivAt
        (fun x : ℝ => (x ^ 2 / 2 - (S - 2) * x) / (b * (b + 1)))
        ((t - (S - 2)) / (b * (b + 1))) t := by
      convert ((((hasDerivAt_id t).pow 2).div_const (2 : ℝ)).sub
        ((hasDerivAt_id t).const_mul (S - 2))).div_const (b * (b + 1)) using 1 <;> norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi]
    unfold cell
    field_simp
    ring
  rw [← he]
  apply intervalIntegral.integral_mono_on hab hi hj
  intro t ht
  have ht0 : 0 < t := ha0.trans_le ht.1
  have ht1 : 0 < t + 1 := by linarith
  have hn : 0 ≤ t - (S - 2) := by linarith [ht.1]
  have hden : t * (t + 1) ≤ b * (b + 1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (by linarith : 0 ≤ b + t + 1)]
  have hd := div_le_div_of_nonneg_left hn (mul_pos ht0 ht1) hden
  have hl := div_le_div_of_nonneg_right (log_lower hS (ha.trans ht.1)) ht0.le
  exact hd.trans (by simpa only [div_div, mul_comm] using hl)

def cells (z : Fin 9 → ℝ) (S : ℝ) : ℝ :=
  ∑ k : Fin 9, z k * cell S (cellLeft (S - 2) k) (upperNode k)

theorem cells_le_eProfile {z : Fin 9 → ℝ} (hz : ∀ k, 0 ≤ z k) {S : ℝ}
    (hS : 3 ≤ S) (hS2 : S - 2 ≤ upperNode 0) :
    cells z S ≤ eProfile (nineProfile z) S := by
  have hS5 : S ≤ 5 := by have h := (upperNode_bounds 0).2; linarith
  have hw : ContinuousOn (fun t => log ((t + 1) / (S - 1)) / t) (uIcc (S - 2) 3) := by
    apply ContinuousOn.div (log_weight_continuous hS hS5) continuousOn_id
    intro t ht
    rw [uIcc_of_le (by linarith : S - 2 ≤ 3)] at ht
    dsimp
    linarith [ht.1]
  have he := profile_integral_cells z (by linarith : 1 ≤ S - 2) hS2 hw
  have hm : cells z S ≤ ∫ t in (S - 2)..3, nineProfile z t * (log ((t + 1) / (S - 1)) / t) := by
    rw [he]
    exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
      (cell_le_integral hS (cell_bounds (by linarith : 1 ≤ S - 2) hS2 k).1
        (cell_bounds (by linarith : 1 ≤ S - 2) hS2 k).2.1) (hz k))
  have hp := (profiles_nonneg (fun t _ => nineProfile_nonneg hz t)).1
  have hl : 0 ≤ log (4 / (S - 1)) :=
    log_nonneg ((one_le_div (by linarith : 0 < S - 1)).mpr (by linarith))
  unfold eProfile
  have hn := mul_nonneg hp hl
  simpa only [div_mul_eq_mul_div, mul_div_assoc] using hm.trans (le_add_of_nonneg_left hn)

theorem cells_basis (S : ℝ) (k : Fin 9) :
    cells (nodeBasis k) S = cell S (cellLeft (S - 2) k) (upperNode k) := by
  classical
  simp [cells, nodeBasis]

end Wu04Bypass

end

end

section

-- Source: Wu04BypassMatrix

noncomputable section

namespace Wu04Bypass

open ActualNineFeedback NodeExtension Wu2008DoubleSieve FirstFeedbackIntegrals

open scoped BigOperators

theorem cells_le_first {z : Fin 9 → ℝ} (hz : ∀ k, 0 ≤ z k) {s S : ℝ}
    (hs : 2 ≤ s) (hS : 3 ≤ S) (hS5 : S ≤ 5) (hsS : s ≤ S)
    (hr : 2 ≤ S - S / s) (hcell : S - 2 ≤ upperNode 0) :
    cells z S ≤ firstFeedback z s S := by
  have he := cells_le_eProfile hz hS hcell
  have hj := profileJ_nonneg hz hs hS hS5 hsS hr
  unfold firstFeedback
  linarith only [he, hj]

theorem cells_le_coupled {p : SecondFunctionalParameters} (hp : CoupledGeometry p)
    (hc : p.kappa1 - 2 ≤ upperNode 0) {z : Fin 9 → ℝ} (hz : ∀ k, 0 ≤ z k) :
    cells z p.kappa1 / 5 ≤ coupledFeedback p z := by
  have hg := coupled_geometry_bounds hp
  have he := (profiles_nonneg (fun t _ => nineProfile_nonneg hz t)).2.2
  have h0 := he p.S ⟨hp.1.three_le_S, hp.1.S_le_five⟩
  have h1 := cells_le_eProfile hz hp.2.1 hc
  have hj0 := profileJ_nonneg hz hg.1 hp.1.three_le_S hp.1.S_le_five hg.2.1 hp.2.2.1
  have hj2 := profileJ_nonneg hz hg.2.2.1 hp.1.three_le_S hp.1.S_le_five hg.2.2.2.1 hp.2.2.2.1
  have hj3 := profileJ_nonneg hz hg.2.2.2.2.1 hp.1.three_le_S hp.1.S_le_five
    hg.2.2.2.2.2.1 hp.2.2.2.2
  have hd := densityMoment_nonneg p hp.1 hz
  unfold coupledFeedback
  linarith only [h0, h1, hj0, hj2, hj3, hd]

theorem coupled_kappa_cell (i : Fin 4) : (coupledRow i).kappa1 - 2 ≤ upperNode 0 := by
  fin_cases i <;>
    norm_num [coupledRow, SecondFunctionalPositive.parameters, SecondFunctionalParameters.row1,
      SecondFunctionalParameters.row2, SecondFunctionalParameters.row3,
      SecondFunctionalParameters.row4, upperNode]

theorem first_cell (i : Fin 5) : firstS i - 2 ≤ upperNode 0 := by
  fin_cases i <;> norm_num [firstS, upperNode]

def elementaryMatrix (i k : Fin 9) : ℝ :=
  if h : i.val < 4 then
    cell (coupledRow ⟨i.val, h⟩).kappa1
      (cellLeft ((coupledRow ⟨i.val, h⟩).kappa1 - 2) k) (upperNode k) / 5
  else
    cell (firstS ⟨i.val - 4, by omega⟩)
      (cellLeft (firstS ⟨i.val - 4, by omega⟩ - 2) k) (upperNode k)

theorem elementaryMatrix_le (i k : Fin 9) : elementaryMatrix i k ≤ feedbackMatrix i k := by
  unfold elementaryMatrix feedbackMatrix feedback
  split_ifs with h
  · have hh := cells_le_coupled (coupledRow_geometry ⟨i.val, h⟩)
      (coupled_kappa_cell ⟨i.val, h⟩) (nodeBasis_nonneg k)
    simpa only [cells_basis] using hh
  · let j : Fin 5 := ⟨i.val - 4, by omega⟩
    have hg := first_geometry j
    have hh := cells_le_first (nodeBasis_nonneg k) hg.1 hg.2.2.1 hg.2.2.2.1
      (hg.2.1.trans hg.2.2.1) hg.2.2.2.2 (first_cell j)
    simpa only [cells_basis] using hh

end Wu04Bypass

end

end

section

-- Source: Wu04BypassData

noncomputable section

namespace Wu04Bypass

open ActualNineFeedback NodeExtension Wu2008DoubleSieve FirstFeedbackIntegrals

open scoped BigOperators

def M : Fin 9 → Fin 9 → ℝ :=
  ![![(797/125000),(1897/1000000),(2009/1000000),(1051/500000),(2179/1000000),(1121/500000),(2293/1000000),(1167/500000),(1183/500000)],
    ![(6187/1000000),(187/100000),(397/200000),(13/6250),(1079/500000),(1111/500000),(1137/500000),(579/250000),(47/20000)],
    ![(5637/1000000),(1791/1000000),(1911/1000000),(2011/1000000),(1047/500000),(1081/500000),(1109/500000),(2263/1000000),(23/10000)],
    ![(2909/500000),(909/500000),(121/62500),(1017/500000),(423/200000),(1091/500000),(559/250000),(2281/1000000),(579/250000)],
    ![(27301/1000000),(8827/1000000),(2359/250000),(4971/500000),(10363/1000000),(1071/100000),(2749/250000),(11229/1000000),(1427/125000)],
    ![(4731/125000),(2569/250000),(337/31250),(7/625),(5769/500000),(11811/1000000),(1203/100000),(12201/1000000),(12333/1000000)],
    ![(3283/62500),(11989/1000000),(12377/1000000),(2537/200000),(12927/1000000),(13113/1000000),(13251/1000000),(13351/1000000),(1677/125000)],
    ![(1449/20000),(2793/200000),(2843/200000),(9/625),(14529/1000000),(7307/500000),(14661/1000000),(14677/1000000),(7333/500000)],
    ![(1598/15625),(16469/1000000),(517/31250),(16571/1000000),(16559/1000000),(4129/250000),(16447/1000000),(16357/1000000),(13/800)]]

def v0 : Fin 9 → ℝ := ![(15826357/1000000000),(15247971/1000000000),(13898757/1000000000),(11776059/1000000000),(9405211/1000000000),(131179/20000000),(3536751/1000000000),(1056651/1000000000),0]

def v1 : Fin 9 → ℝ := ![(8027321/500000000),(3094369/200000000),(220463/15625000),(299781/25000000),(5219287/500000000),(3918917/500000000),(5140851/1000000000),(192701/62500000),(526863/200000000)]

def v2 : Fin 9 → ℝ := ![(8038579/500000000),(7747073/500000000),(14131287/1000000000),(12013107/1000000000),(2109157/200000000),(7956999/1000000000),(5274649/1000000000),(3234577/1000000000),(175561/62500000)]

def v3 : Fin 9 → ℝ := ![(16079007/1000000000),(15495977/1000000000),(7066531/500000000),(12014901/1000000000),(10554571/1000000000),(3983407/500000000),(528573/100000000),(3247187/1000000000),(352953/125000000)]

def v4 : Fin 9 → ℝ := ![(16079161/1000000000),(15496129/1000000000),(14133209/1000000000),(240301/20000000),(10555299/1000000000),(7967627/1000000000),(660831/125000000),(3248231/1000000000),(2824837/1000000000)]

def v5 : Fin 9 → ℝ := ![(16079173/1000000000),(15496141/1000000000),(7066611/500000000),(6007531/500000000),(10555359/1000000000),(3983847/500000000),(1321681/250000000),(3248317/1000000000),(2824937/1000000000)]

def v6 : Fin 9 → ℝ := ![(8039587/500000000),(7748071/500000000),(14133223/1000000000),(12015063/1000000000),(2638841/250000000),(79677/10000000),(528673/100000000),(812081/250000000),(1412473/500000000)]

def v7 : Fin 9 → ℝ := ![(8039587/500000000),(7748071/500000000),(14133223/1000000000),(12015063/1000000000),(2111073/200000000),(79677/10000000),(5286731/1000000000),(129933/40000000),(1412473/500000000)]

def v8 : Fin 9 → ℝ := ![(8039587/500000000),(7748071/500000000),(14133223/1000000000),(12015063/1000000000),(2111073/200000000),(79677/10000000),(5286731/1000000000),(129933/40000000),(1412473/500000000)]

private theorem wu1889_v0_publication_0 :
    v0 ⟨0, by decide⟩ = NineFeedbackStrength.publication ⟨0, by decide⟩ := by
  change v0 ⟨0, by decide⟩ = Wu04CurvePaid.publication
  norm_num [v0, Wu04CurvePaid.publication, Wu04RemainingCore.publication, Wu04FirstCore.publication]

private theorem wu1889_v0_publication_1 :
    v0 ⟨1, by decide⟩ = NineFeedbackStrength.publication ⟨1, by decide⟩ := by
  change v0 ⟨1, by decide⟩ = Wu04RemainingCore.publication ⟨0, by decide⟩
  norm_num [v0, Wu04CurvePaid.publication, Wu04RemainingCore.publication, Wu04FirstCore.publication]

private theorem wu1889_v0_publication_2 :
    v0 ⟨2, by decide⟩ = NineFeedbackStrength.publication ⟨2, by decide⟩ := by
  change v0 ⟨2, by decide⟩ = Wu04RemainingCore.publication ⟨1, by decide⟩
  rfl

private theorem wu1889_v0_publication_3 :
    v0 ⟨3, by decide⟩ = NineFeedbackStrength.publication ⟨3, by decide⟩ := by
  change v0 ⟨3, by decide⟩ = Wu04RemainingCore.publication ⟨2, by decide⟩
  rfl

private theorem wu1889_v0_publication_4 :
    v0 ⟨4, by decide⟩ = NineFeedbackStrength.publication ⟨4, by decide⟩ := by
  change v0 ⟨4, by decide⟩ = Wu04FirstCore.publication ⟨0, by decide⟩
  norm_num [v0, Wu04CurvePaid.publication, Wu04RemainingCore.publication, Wu04FirstCore.publication]

private theorem wu1889_v0_publication_5 :
    v0 ⟨5, by decide⟩ = NineFeedbackStrength.publication ⟨5, by decide⟩ := by
  change v0 ⟨5, by decide⟩ = Wu04FirstCore.publication ⟨1, by decide⟩
  norm_num [v0, Wu04CurvePaid.publication, Wu04RemainingCore.publication, Wu04FirstCore.publication]

private theorem wu1889_v0_publication_6 :
    v0 ⟨6, by decide⟩ = NineFeedbackStrength.publication ⟨6, by decide⟩ := by
  change v0 ⟨6, by decide⟩ = Wu04FirstCore.publication ⟨2, by decide⟩
  norm_num [v0, Wu04CurvePaid.publication, Wu04RemainingCore.publication, Wu04FirstCore.publication]

private theorem wu1889_v0_publication_7 :
    v0 ⟨7, by decide⟩ = NineFeedbackStrength.publication ⟨7, by decide⟩ := by
  change v0 ⟨7, by decide⟩ = Wu04FirstCore.publication ⟨3, by decide⟩
  norm_num [v0, Wu04CurvePaid.publication, Wu04RemainingCore.publication, Wu04FirstCore.publication]

private theorem wu1889_v0_publication_8 :
    v0 ⟨8, by decide⟩ = NineFeedbackStrength.publication ⟨8, by decide⟩ := by
  change v0 ⟨8, by decide⟩ = Wu04FirstCore.publication ⟨4, by decide⟩
  norm_num [v0, Wu04CurvePaid.publication, Wu04RemainingCore.publication, Wu04FirstCore.publication]

theorem v0_eq_publication : v0 = NineFeedbackStrength.publication := by
  funext i
  fin_cases i
  · exact wu1889_v0_publication_0
  · exact wu1889_v0_publication_1
  · exact wu1889_v0_publication_2
  · exact wu1889_v0_publication_3
  · exact wu1889_v0_publication_4
  · exact wu1889_v0_publication_5
  · exact wu1889_v0_publication_6
  · exact wu1889_v0_publication_7
  · exact wu1889_v0_publication_8

theorem v0_nonneg : ∀ k, 0 ≤ v0 k := by
  intro k
  fin_cases k <;> norm_num [v0]

theorem v1_nonneg : ∀ k, 0 ≤ v1 k := by
  intro k
  fin_cases k <;> norm_num [v1]

theorem v2_nonneg : ∀ k, 0 ≤ v2 k := by
  intro k
  fin_cases k <;> norm_num [v2]

theorem v3_nonneg : ∀ k, 0 ≤ v3 k := by
  intro k
  fin_cases k <;> norm_num [v3]

theorem v4_nonneg : ∀ k, 0 ≤ v4 k := by
  intro k
  fin_cases k <;> norm_num [v4]

theorem v5_nonneg : ∀ k, 0 ≤ v5 k := by
  intro k
  fin_cases k <;> norm_num [v5]

theorem v6_nonneg : ∀ k, 0 ≤ v6 k := by
  intro k
  fin_cases k <;> norm_num [v6]

theorem v7_nonneg : ∀ k, 0 ≤ v7 k := by
  intro k
  fin_cases k <;> norm_num [v7]

theorem v8_nonneg : ∀ k, 0 ≤ v8 k := by
  intro k
  fin_cases k <;> norm_num [v8]

end Wu04Bypass

end

end

section

-- Source: Wu04BypassRow7

namespace Wu04Bypass

open ActualNineFeedback NodeExtension Wu2008DoubleSieve FirstFeedbackIntegrals

theorem matrix_row7 (k : Fin 9) : M ⟨7, by decide⟩ k ≤ elementaryMatrix ⟨7, by decide⟩ k := by
  fin_cases k <;> norm_num [M, elementaryMatrix, cell, cellLeft, upperNode, upperLeft, coupledRow, SecondFunctionalPositive.parameters, SecondFunctionalParameters.row1, SecondFunctionalParameters.row2, SecondFunctionalParameters.row3, SecondFunctionalParameters.row4, firstS]

end Wu04Bypass

end

section

-- Source: Wu04BypassRound4

namespace Wu04Bypass

open scoped BigOperators

theorem round4 (i : Fin 9) : v5 i ≤ v0 i + ∑ k : Fin 9, M i k * v4 k := by
  fin_cases i <;> norm_num [v0, v4, v5, M, Fin.sum_univ_succ]

end Wu04Bypass

end

section

-- Source: Wu04BypassRow6

namespace Wu04Bypass

open ActualNineFeedback NodeExtension Wu2008DoubleSieve FirstFeedbackIntegrals

theorem matrix_row6 (k : Fin 9) : M ⟨6, by decide⟩ k ≤ elementaryMatrix ⟨6, by decide⟩ k := by
  fin_cases k <;> norm_num [M, elementaryMatrix, cell, cellLeft, upperNode, upperLeft, coupledRow, SecondFunctionalPositive.parameters, SecondFunctionalParameters.row1, SecondFunctionalParameters.row2, SecondFunctionalParameters.row3, SecondFunctionalParameters.row4, firstS]

end Wu04Bypass

end

section

-- Source: Wu04BypassRound7

namespace Wu04Bypass

open scoped BigOperators

theorem round7 (i : Fin 9) : v8 i ≤ v0 i + ∑ k : Fin 9, M i k * v7 k := by
  fin_cases i <;> norm_num [v0, v7, v8, M, Fin.sum_univ_succ]

end Wu04Bypass

end

section

-- Source: Wu04BypassRow3

namespace Wu04Bypass

open ActualNineFeedback NodeExtension Wu2008DoubleSieve FirstFeedbackIntegrals

theorem matrix_row3 (k : Fin 9) : M ⟨3, by decide⟩ k ≤ elementaryMatrix ⟨3, by decide⟩ k := by
  fin_cases k <;> norm_num [M, elementaryMatrix, cell, cellLeft, upperNode, upperLeft, coupledRow, SecondFunctionalPositive.parameters, SecondFunctionalParameters.row1, SecondFunctionalParameters.row2, SecondFunctionalParameters.row3, SecondFunctionalParameters.row4, firstS]

end Wu04Bypass

end
