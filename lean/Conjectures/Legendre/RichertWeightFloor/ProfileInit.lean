import Conjectures.Legendre.RichertWeightFloor.ProfileCenter
import Conjectures.Legendre.RichertWeightFloor.ProfileCenterNumber
import Conjectures.Legendre.RichertWeightFloor.ProfilePrice
import Conjectures.Legendre.RichertWeightFloor.RegionGrid

section ProfileInitUpperPart

open Set MeasureTheory
namespace LegendreFloor.Sieve
noncomputable section

/-- The Taylor majorant at 1 used for the fifth sieve value. -/
private def fifthDeriv (x : ℝ) : ℝ :=
    (30936103 / 129169687500) +
    (10965354697109 / 22044960000000) * x +
    (-1342246101059 / 2755620000000) * x^2 +
    (33006184133 / 87480000000) * x^3 +
    (-98618394683 / 393660000000) * x^4 +
    (216645935833 / 1574640000000) * x^5 +
    (-23051208691 / 393660000000) * x^6 +
    (97854928907 / 5511240000000) * x^7 +
    (-9289134443 / 2755620000000) * x^8 +
    (19774284511 / 66134880000000) * x^9

private def fifthPrimitive (x : ℝ) : ℝ :=
    1 +
    (30936103 / 129169687500) * x +
    (10965354697109 / 44089920000000) * x^2 +
    (-1342246101059 / 8266860000000) * x^3 +
    (33006184133 / 349920000000) * x^4 +
    (-98618394683 / 1968300000000) * x^5 +
    (216645935833 / 9447840000000) * x^6 +
    (-3293029813 / 393660000000) * x^7 +
    (97854928907 / 44089920000000) * x^8 +
    (-9289134443 / 24800580000000) * x^9 +
    (19774284511 / 661348800000000) * x^10

/-- Multiplying the polynomial by the denominator reduces the error estimate
to the sign of an odd power with a positive multiplier. -/
private def fifthError (x : ℝ) : ℝ :=
  (2 + x) * fifthDeriv x - Real.log (1 + x)

private def fifthSlope (x : ℝ) : ℝ :=
  (x - 1)^9 * (1/512 + ((19774284511 / 6613488000000)) * (1+x)) / (1+x)

set_option maxHeartbeats 800000 in
private theorem hasDerivAt_fifthError (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt fifthError (fifthSlope x) x := by
  have hx₀ : 0 < 1 + x := by positivity
  have h₁ := hasDerivAt_id' x
  have hP := (hasDerivAt_const x ((30936103 / 129169687500) : ℝ))
    |>.add (h₁.const_mul (10965354697109 / 22044960000000))
    |>.add ((h₁.pow 2).const_mul (-1342246101059 / 2755620000000))
    |>.add ((h₁.pow 3).const_mul (33006184133 / 87480000000))
    |>.add ((h₁.pow 4).const_mul (-98618394683 / 393660000000))
    |>.add ((h₁.pow 5).const_mul (216645935833 / 1574640000000))
    |>.add ((h₁.pow 6).const_mul (-23051208691 / 393660000000))
    |>.add ((h₁.pow 7).const_mul (97854928907 / 5511240000000))
    |>.add ((h₁.pow 8).const_mul (-9289134443 / 2755620000000))
    |>.add ((h₁.pow 9).const_mul (19774284511 / 66134880000000))
  have h := ((h₁.const_add 2).mul hP).sub ((h₁.const_add 1).log hx₀.ne')
  unfold fifthError fifthSlope fifthDeriv
  convert h using 1
  norm_num
  field_simp
  ring

private theorem fifthError_min {x : ℝ} (hx : 0 ≤ x) : fifthError (1) ≤ fifthError x := by
  have hc : ContinuousOn fifthError (Ici 0) :=
    fun t ht => (hasDerivAt_fifthError t ht).continuousAt.continuousWithinAt
  by_cases h : x ≤ 1
  · have hanti : AntitoneOn fifthError (Icc 0 (1)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hc.mono (fun _ ht => ht.1))
      · intro y hy
        rw [interior_Icc] at hy
        exact (hasDerivAt_fifthError y hy.1.le).differentiableAt.differentiableWithinAt
      intro y hy
      rw [interior_Icc] at hy
      rw [(hasDerivAt_fifthError y hy.1.le).deriv]
      have hy₀ := hy.1.le
      have h₀ : (y-1)^9 ≤ 0 := by
        rw [show (9:ℕ) = 8+1 by norm_num, pow_succ]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hy.2.le)
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg h₀ (by positivity)) (by positivity)
    exact hanti ⟨hx, h⟩ ⟨by norm_num, le_rfl⟩ h
  · have hmono : MonotoneOn fifthError (Ici (1)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _) (hc.mono (Ici_subset_Ici.mpr (by norm_num)))
      · intro y hy
        rw [interior_Ici, mem_Ioi] at hy
        exact (hasDerivAt_fifthError y (by linarith)).differentiableAt.differentiableWithinAt
      intro y hy
      rw [interior_Ici, mem_Ioi] at hy
      have hy₀ : 0 < y := by linarith
      have hy₁ : 0 < y-1 := by linarith
      rw [(hasDerivAt_fifthError y hy₀.le).deriv, fifthSlope]
      positivity
    exact hmono (mem_Ici.mpr le_rfl) (le_of_not_ge h) (le_of_not_ge h)

private theorem fifth_major (hlog : Real.log (2) ≤ 6931472/10000000)
    (x : ℝ) (hx : 0 ≤ x) : Real.log (1+x) / (2+x) ≤ fifthDeriv x := by
  have hm := fifthError_min hx
  have h₀ : 0 ≤ fifthError (1) := by
    unfold fifthError fifthDeriv
    rw [show (1:ℝ) + 1 = 2 by norm_num]
    norm_num
    linarith only [hlog]
  have he := h₀.trans hm
  unfold fifthError at he
  rw [div_le_iff₀ (by positivity)]
  linarith only [he]

private theorem fifth_primitive (x : ℝ) :
    HasDerivAt fifthPrimitive (fifthDeriv x) x := by
  have h₁ := hasDerivAt_id' x
  have h := (hasDerivAt_const x (1 : ℝ))
    |>.add (h₁.const_mul (30936103 / 129169687500))
    |>.add ((h₁.pow 2).const_mul (10965354697109 / 44089920000000))
    |>.add ((h₁.pow 3).const_mul (-1342246101059 / 8266860000000))
    |>.add ((h₁.pow 4).const_mul (33006184133 / 349920000000))
    |>.add ((h₁.pow 5).const_mul (-98618394683 / 1968300000000))
    |>.add ((h₁.pow 6).const_mul (216645935833 / 9447840000000))
    |>.add ((h₁.pow 7).const_mul (-3293029813 / 393660000000))
    |>.add ((h₁.pow 8).const_mul (97854928907 / 44089920000000))
    |>.add ((h₁.pow 9).const_mul (-9289134443 / 24800580000000))
    |>.add ((h₁.pow 10).const_mul (19774284511 / 661348800000000))
  exact h.congr_deriv (by norm_num [fifthDeriv]; ring)

theorem init_upper_five : leafUpperProfile 5 ≤ 140613/100000 := by
  have hlog : Real.log 2 ≤ 6931472/10000000 := by
    refine (profileLog_bounds 2 (by norm_num)).2.trans ?_
    norm_num [profileLogHigh, profileLogLow, Finset.sum_range_succ]
  have hx : (0:ℝ) ≤ 2 := by norm_num
  have hint : IntervalIntegrable (fun u : ℝ => Real.log (1 + u) / (2 + u)) volume 0 2 := by
    apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [Set.uIcc_of_le hx] at hu
    have hnum : ContinuousAt (fun t : ℝ => Real.log (1 + t)) u :=
      (Real.continuousAt_log (show 1 + u ≠ 0 by linarith [hu.1])).comp
        (continuousAt_const.add continuousAt_id)
    have hden : ContinuousAt (fun t : ℝ => 2 + t) u := continuousAt_const.add continuousAt_id
    exact (hnum.div hden (by linarith [hu.1])).continuousWithinAt

  have hi : IntervalIntegrable fifthDeriv volume 0 2 := by
    have hg : Continuous fifthDeriv := by unfold fifthDeriv; fun_prop
    exact hg.intervalIntegrable _ _
  have hu := intervalIntegral.integral_mono_on hx hint hi (fun u hu => fifth_major hlog u hu.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => fifth_primitive u) hi] at hu
  have hf := leafUpperProfile_eq_integral hx le_rfl
  rw [show (3:ℝ) + 2 = 5 by norm_num] at hf
  rw [hf]
  refine (add_le_add le_rfl hu).trans ?_
  norm_num [fifthPrimitive]

end
end LegendreFloor.Sieve

end ProfileInitUpperPart

section ProfileInitLowerPart

open Finset MeasureTheory
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

namespace LegendreFloor.Sieve

noncomputable section

private def fiveKernel (t : ℝ) : ℝ :=
  Real.log (1 + max t 0) / (2 + max t 0)

private theorem continuous_fiveKernel : Continuous fiveKernel := by
  have h : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
  unfold fiveKernel
  exact ((continuous_const.add h).log (fun t =>
    show (1 + max t 0 : ℝ) ≠ 0 by positivity)).div
    (continuous_const.add h) (fun t => show (2 + max t 0 : ℝ) ≠ 0 by positivity)

private def fiveKernelIntegral (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, fiveKernel u

private theorem leafUpperProfile_eq_fiveKernel {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    leafUpperProfile (3 + x) = 1 + fiveKernelIntegral x := by
  rw [leafUpperProfile_eq_integral hx (hx₁.trans (by norm_num))]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le hx] at hu
  simp only [fiveKernel, max_eq_left hu.1]

private theorem leafLowerProfile_five_recurrence :
    leafLowerProfile 5 = ∫ v in (1 : ℝ)..4, leafUpperProfile v / v := by
  have hrec := jr1965f_integral_recurrence (v := (2 : ℝ)) (u := (5 : ℝ)) le_rfl (by norm_num)
  rw [jr1965f_initial le_rfl, mul_zero, zero_add] at hrec
  unfold leafLowerProfile
  rw [hrec, ← intervalIntegral.integral_div]
  have hs := intervalIntegral.integral_comp_add_right (a := (2 : ℝ)) (b := (5 : ℝ))
    (fun v : ℝ => jr1965F v / jr1965DelayConstant) (-1)
  norm_num only [show (2 : ℝ) + -1 = 1 by norm_num,
    show (5 : ℝ) + -1 = 4 by norm_num] at hs
  simp only [sub_eq_add_neg] at hs ⊢
  rw [hs]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 4)] at hv
  change jr1965F v / jr1965DelayConstant = leafUpperProfile v / v
  unfold leafUpperProfile
  field_simp [show v ≠ 0 by linarith only [hv.1], profileConstant_pos.ne']

private theorem fiveKernel_weighted :
    (∫ t in (0 : ℝ)..1, fiveKernelIntegral t / (3 + t)) =
      ∫ t in (0 : ℝ)..1, fiveKernel t * (Real.log 4 - Real.log (3 + t)) := by
  let W := fun t : ℝ => Real.log (3 + t) - Real.log 4
  have hG (t : ℝ) : HasDerivAt fiveKernelIntegral (fiveKernel t) t :=
    (continuous_fiveKernel.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hW (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt W ((3 + t)⁻¹) t := by
    simpa only [W, one_mul, one_div] using (((hasDerivAt_id' t).const_add 3).log
      (show (3 + t : ℝ) ≠ 0 by linarith only [ht.1])).sub_const (Real.log 4)
  have hW' : ContinuousOn (fun t : ℝ => (3 + t)⁻¹) (Set.Icc 0 1) :=
    (continuous_const.add continuous_id).continuousOn.inv₀
      (fun t ht => show 3 + t ≠ 0 by linarith only [ht.1])
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (u := fiveKernelIntegral) (v := W)
    (fun t _ => (hG t).continuousAt.continuousWithinAt)
    (fun t ht => (hW t (by rwa [Set.uIcc_of_le h01] at ht)).continuousAt.continuousWithinAt)
    (fun t _ => hG t)
    (fun t ht => hW t (by simpa only [min_eq_left h01, max_eq_right h01]
      using Set.Ioo_subset_Icc_self ht))
    (continuous_fiveKernel.intervalIntegrable 0 1)
    (hW'.intervalIntegrable_of_Icc zero_le_one (μ := volume))
  have hw1 : W 1 = 0 := by norm_num [W]
  have hg0 : fiveKernelIntegral 0 = 0 := by simp [fiveKernelIntegral]
  rw [hw1, hg0, mul_zero, zero_mul, sub_zero, zero_sub, ← intervalIntegral.integral_neg] at hi
  simpa only [W, div_eq_mul_inv, ← mul_neg, neg_sub] using hi

private theorem leafLowerProfile_five_formula :
    leafLowerProfile 5 = Real.log 4 +
      ∫ t in (0 : ℝ)..1, fiveKernel t * (Real.log 4 - Real.log (3 + t)) := by
  have hcont : ContinuousOn (fun v : ℝ => leafUpperProfile v / v) (Set.Ioi 0) := by
    have h : ContinuousOn leafUpperProfile (Set.Ioi 0) := by
      unfold leafUpperProfile
      exact (continuousOn_id.mul continuousOn_jr1965F).div_const _
    exact h.div continuousOn_id (fun v hv => (show 0 < v from hv).ne')
  have hi (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      IntervalIntegrable (fun v : ℝ => leafUpperProfile v / v) volume a b :=
    (hcont.mono (fun _ (h : _ ∈ Set.Icc a b) => ha.trans_le h.1)).intervalIntegrable_of_Icc hab
  rw [leafLowerProfile_five_recurrence, ← intervalIntegral.integral_add_adjacent_intervals
    (hi 1 3 (by norm_num) (by norm_num)) (hi 3 4 (by norm_num) (by norm_num))]
  have hinit : (∫ v in (1 : ℝ)..3, leafUpperProfile v / v) = Real.log 3 := by
    calc
      _ = ∫ v in (1 : ℝ)..3, 1 / v := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at ht
        change leafUpperProfile t / t = _
        rw [leafUpperProfile_initial (by linarith only [ht.1]) ht.2]
      _ = _ := by rw [integral_one_div_of_pos (by norm_num) (by norm_num), div_one]
  have htail : (∫ v in (3 : ℝ)..4, leafUpperProfile v / v) =
      ∫ t in (0 : ℝ)..1, (1 + fiveKernelIntegral t) / (3 + t) := by
    have hs := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := (1 : ℝ))
      (fun v : ℝ => leafUpperProfile v / v) 3
    norm_num at hs
    rw [← hs]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    change leafUpperProfile (t + 3) / (t + 3) = (1 + fiveKernelIntegral t) / (3 + t)
    rw [add_comm t, leafUpperProfile_eq_fiveKernel ht.1 ht.2]
  have hGc : Continuous fiveKernelIntegral := by
    unfold fiveKernelIntegral
    exact intervalIntegral.continuous_primitive (fun a b => continuous_fiveKernel.intervalIntegrable a b) 0
  have hGc' : ContinuousOn (fun t : ℝ => fiveKernelIntegral t / (3 + t)) (Set.Icc 0 1) :=
    hGc.continuousOn.div (continuous_const.add continuous_id).continuousOn
      (fun t ht => show 3 + t ≠ 0 by linarith only [ht.1])
  have hone : ContinuousOn (fun t : ℝ => (1 : ℝ) / (3 + t)) (Set.Icc 0 1) :=
    continuousOn_const.div (continuous_const.add continuous_id).continuousOn
      (fun t ht => show 3 + t ≠ 0 by linarith only [ht.1])
  rw [hinit, htail]
  simp_rw [add_div]
  rw [intervalIntegral.integral_add (hone.intervalIntegrable_of_Icc zero_le_one)
    (hGc'.intervalIntegrable_of_Icc zero_le_one), fiveKernel_weighted]
  have hs : (∫ t in (0 : ℝ)..1, 1 / (3 + t)) = ∫ v in (3 : ℝ)..4, 1 / v := by
    simpa only [add_comm (3 : ℝ), zero_add, show (1 : ℝ) + 3 = 4 by norm_num] using
      intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := (1 : ℝ)) (fun v : ℝ => 1 / v) 3
  rw [hs, integral_one_div_of_pos (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num)]
  ring

private def geoLow (a : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ range n, z ^ i / a ^ (i + 1)

private def logLow (a : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ range n, z ^ (i + 1) / (((i : ℝ) + 1) * a ^ (i + 1))

private theorem geoLow_nonneg {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) (n : ℕ) :
    0 ≤ geoLow a n z := by
  unfold geoLow
  exact sum_nonneg fun _ _ => by positivity

private theorem geoLow_le {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) (hza : z < a) (n : ℕ) :
    geoLow a n z ≤ 1 / (a - z) := by
  apply (le_div_iff₀ (sub_pos.mpr hza)).mpr
  unfold geoLow
  rw [sum_mul]
  calc
    _ = ∑ i ∈ range n, (z / a) ^ i * (1 - z / a) := by
      apply sum_congr rfl
      intro i _
      rw [div_pow, pow_succ a i]
      have hp := pow_ne_zero i ha.ne'
      field_simp
    _ = 1 - (z / a) ^ n := by rw [← sum_mul, geom_sum_mul_neg]
    _ ≤ 1 := sub_le_self _ (by positivity)

private theorem hasDerivAt_logLow {a : ℝ} (ha : 0 < a) (n : ℕ) (z : ℝ) :
    HasDerivAt (logLow a n) (geoLow a n z) z := by
  have hd (i : ℕ) (_hi : i ∈ range n) :
      HasDerivAt (fun t : ℝ => t ^ (i + 1) / (((i : ℝ) + 1) * a ^ (i + 1)))
        (z ^ i / a ^ (i + 1)) z := by
    apply ((hasDerivAt_pow (i + 1) z).div_const _).congr_deriv
    simp only [Nat.cast_succ, Nat.add_sub_cancel]
    field_simp
  exact HasDerivAt.fun_sum hd

private theorem logLow_nonneg {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) (n : ℕ) :
    0 ≤ logLow a n z := sum_nonneg fun _ _ => by positivity

private theorem logLow_gap_le {a x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hya : y < a) (n : ℕ) :
    logLow a n y - logLow a n x ≤ Real.log (a - x) - Real.log (a - y) := by
  have ha : 0 < a := hx.trans_lt (hxy.trans_lt hya)
  let Q := fun t => -Real.log (a - t) - logLow a n t
  have hd (t : ℝ) (ht : t ∈ Set.Icc x y) :
      HasDerivAt Q (1 / (a - t) - geoLow a n t) t := by
    have hden := sub_pos.mpr (ht.2.trans_lt hya)
    have h := (((hasDerivAt_id' t).const_sub a).log hden.ne').neg.fun_sub (hasDerivAt_logLow ha n t)
    dsimp [Q]
    simpa only [Pi.neg_apply, neg_div, neg_neg] using h
  have hm : MonotoneOn Q (Set.Icc x y) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have ht' : t ∈ Set.Icc x y := interior_subset ht
    exact sub_nonneg.mpr (geoLow_le ha (hx.trans ht'.1) (ht'.2.trans_lt hya) n)
  have h := hm ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
  dsimp [Q] at h
  linarith only [h]

private def fiveKernelPoly (z : ℝ) : ℝ :=
  (logLow 2 8 1 - logLow 2 8 z) * geoLow 3 5 z * logLow 4 4 z

private theorem continuous_fiveKernelPoly : Continuous fiveKernelPoly := by
  unfold fiveKernelPoly logLow geoLow
  fun_prop

private theorem fiveKernelPoly_le {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    fiveKernelPoly z ≤ fiveKernel (1 - z) * (Real.log 4 - Real.log (3 + (1 - z))) := by
  have h₁ := logLow_gap_le hz.1 hz.2 (by norm_num : (1 : ℝ) < 2) 8
  have h₂ := geoLow_le (by norm_num : (0 : ℝ) < 3) hz.1 (by linarith only [hz.2]) 5
  have h₃ := logLow_gap_le (le_refl (0 : ℝ)) hz.1
    (show z < (4 : ℝ) by linarith only [hz.2]) 4
  have hz₀ : 0 ≤ 1 - z := sub_nonneg.mpr hz.2
  have hlog0 : logLow 4 4 0 = 0 := by norm_num [logLow, Finset.sum_range_succ]
  rw [hlog0, sub_zero, sub_zero] at h₃
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, sub_zero] at h₁
  unfold fiveKernel fiveKernelPoly
  rw [max_eq_left hz₀, show (1 : ℝ) + (1 - z) = 2 - z by ring,
    show (2 : ℝ) + (1 - z) = 3 - z by ring, show (3 : ℝ) + (1 - z) = 4 - z by ring,
    div_eq_mul_one_div]
  exact mul_le_mul
    (mul_le_mul h₁ h₂ (geoLow_nonneg (by norm_num) hz.1 5)
      (Real.log_nonneg (by linarith only [hz.2]))) h₃
    (logLow_nonneg (by norm_num) hz.1 4)
    (mul_nonneg (Real.log_nonneg (by linarith only [hz.2]))
      (div_nonneg zero_le_one (by linarith only [hz.2])))

private theorem fiveKernelPoly_integral : (14855 / 1000000 : ℝ) ≤
    ∫ z in (0 : ℝ)..1, fiveKernelPoly z := by
  let Q (z : ℝ) : ℝ :=
    (148969 / 5160960) * z ^ 2 +
    (-941821 / 185794560) * z ^ 3 +
    (-1448563 / 297271296) * z ^ 4 +
    (-30357371 / 12740198400) * z ^ 5 +
    (-46531451 / 45864714240) * z ^ 6 +
    (-54637237 / 124853944320) * z ^ 7 +
    (-192972863 / 1284211998720) * z ^ 8 +
    (-8515517 / 160526499840) * z ^ 9 +
    (-327277 / 16721510400) * z ^ 10 +
    (-646169 / 110361968640) * z ^ 11 +
    (-9269 / 5733089280) * z ^ 12 +
    (-623 / 1528823808) * z ^ 13 +
    (-193577 / 2247370997760) * z ^ 14 +
    (-1709 / 160526499840) * z ^ 15 +
    (-223 / 171228266496) * z ^ 16 +
    (-1 / 8663334912) * z ^ 17
  have hd (z : ℝ) : HasDerivAt Q (fiveKernelPoly z) z := by
    have h1 := (hasDerivAt_pow 2 z).const_mul (148969 / 5160960 : ℝ)
    have h2 := (hasDerivAt_pow 3 z).const_mul (-941821 / 185794560 : ℝ)
    have h3 := (hasDerivAt_pow 4 z).const_mul (-1448563 / 297271296 : ℝ)
    have h4 := (hasDerivAt_pow 5 z).const_mul (-30357371 / 12740198400 : ℝ)
    have h5 := (hasDerivAt_pow 6 z).const_mul (-46531451 / 45864714240 : ℝ)
    have h6 := (hasDerivAt_pow 7 z).const_mul (-54637237 / 124853944320 : ℝ)
    have h7 := (hasDerivAt_pow 8 z).const_mul (-192972863 / 1284211998720 : ℝ)
    have h8 := (hasDerivAt_pow 9 z).const_mul (-8515517 / 160526499840 : ℝ)
    have h9 := (hasDerivAt_pow 10 z).const_mul (-327277 / 16721510400 : ℝ)
    have h10 := (hasDerivAt_pow 11 z).const_mul (-646169 / 110361968640 : ℝ)
    have h11 := (hasDerivAt_pow 12 z).const_mul (-9269 / 5733089280 : ℝ)
    have h12 := (hasDerivAt_pow 13 z).const_mul (-623 / 1528823808 : ℝ)
    have h13 := (hasDerivAt_pow 14 z).const_mul (-193577 / 2247370997760 : ℝ)
    have h14 := (hasDerivAt_pow 15 z).const_mul (-1709 / 160526499840 : ℝ)
    have h15 := (hasDerivAt_pow 16 z).const_mul (-223 / 171228266496 : ℝ)
    have h16 := (hasDerivAt_pow 17 z).const_mul (-1 / 8663334912 : ℝ)
    have h := h1
      |>.fun_add h2  |>.fun_add h3  |>.fun_add h4  |>.fun_add h5  |>.fun_add h6
      |>.fun_add h7  |>.fun_add h8  |>.fun_add h9  |>.fun_add h10  |>.fun_add h11
      |>.fun_add h12  |>.fun_add h13  |>.fun_add h14  |>.fun_add h15  |>.fun_add h16
    apply h.congr_deriv
    norm_num [fiveKernelPoly, logLow, geoLow, Finset.sum_range_succ]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
    (continuous_fiveKernelPoly.intervalIntegrable 0 1)]
  norm_num [Q]

theorem init_lower_five : (140113 : ℝ) / 100000 ≤ leafLowerProfile 5 := by
  have hlog : (1386294361 / 1000000000 : ℝ) ≤ Real.log 4 := by
    have h := (profileLog_bounds 2 (by norm_num)).1
    have hh : (6931471805 / 10000000000 : ℝ) ≤ profileLogLow ((2 - 1) / (2 + 1)) := by
      norm_num [profileLogLow, Finset.sum_range_succ]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith only [hh.trans h]
  let f (t : ℝ) := fiveKernel t * (Real.log 4 - Real.log (3 + t))
  have hf : ContinuousOn f (Set.Icc 0 1) := by
    apply continuous_fiveKernel.continuousOn.mul
    exact continuousOn_const.sub ((continuous_const.add continuous_id).continuousOn.log
      (fun t ht => show 3 + t ≠ 0 by linarith only [ht.1]))
  have hfl : ContinuousOn (fun z : ℝ => f (1 - z)) (Set.Icc 0 1) :=
    hf.comp (continuous_const.sub continuous_id).continuousOn
      (fun z hz => ⟨by linarith only [hz.2], by linarith only [hz.1]⟩)
  have h := intervalIntegral.integral_mono_on zero_le_one
    (continuous_fiveKernelPoly.intervalIntegrable 0 1)
    (hfl.intervalIntegrable_of_Icc zero_le_one (μ := volume))
    (fun _ hz => fiveKernelPoly_le hz)
  have hsubst := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := (1 : ℝ)) f 1
  norm_num only [sub_self, sub_zero] at hsubst
  rw [hsubst] at h
  rw [leafLowerProfile_five_formula]
  change _ ≤ _ + ∫ t in (0 : ℝ)..1, f t
  linarith only [fiveKernelPoly_integral.trans h, hlog]

end

end LegendreFloor.Sieve

end ProfileInitLowerPart

section ProfileInitPart

namespace LegendreFloor.Sieve
noncomputable section

variable {ι : Type} [Fintype ι] {P : ι → ℝ} {z σ : ℝ}

theorem error_init_twelve (hr : Ready P (12*z)) (hz : 0 < z) (hz' : z < 1)
    (hs : σ = 1 ∨ σ = -1) :
    ErrorBound P z σ (1 / 10^10 / z) :=
  (hr z hz hz' (by linarith) σ hs).mono (center_leaf_cost hs hz le_rfl)

theorem error_init_five
    (hr : Ready P (5*z)) (hz : 0 < z) (hz' : z < 1) (hs : σ = 1 ∨ σ = -1) :
    ErrorBound P z σ (9 / 5000 / z) := by
  apply (hr z hz hz' (by linarith) σ hs).mono
  have h : 5*z/z = 5 := mul_div_cancel_right₀ _ hz.ne'
  rcases hs with rfl | rfl
  · rw [signedMain_upper, upperMain, h]
    field_simp
    linarith only [init_upper_five, center_lower]
  · rw [signedMain_lower, lowerMain, h]
    field_simp
    linarith only [init_lower_five, center_upper]

end
end LegendreFloor.Sieve

end ProfileInitPart
