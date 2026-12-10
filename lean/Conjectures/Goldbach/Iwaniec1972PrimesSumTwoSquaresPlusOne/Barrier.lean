import Mathlib

open MeasureTheory Set Real
namespace IwaniecShift

private noncomputable def R (u : ℝ) := Real.sqrt (1+u^2)
private noncomputable def tailDensity (v : ℝ) := 1/(v^2*R v)
private noncomputable def clippedDensity (v : ℝ) := 1/(max 2 (v^2) * R v)

private theorem rpos (v : ℝ) : 0 < R v := by unfold R; positivity
private theorem rsq (v : ℝ) : (R v)^2 = 1+v^2 := Real.sq_sqrt (by positivity)

private theorem rderiv (v : ℝ) : HasDerivAt R (v/R v) v := by
  have h : HasDerivAt (fun v : ℝ => 1+v^2) (0+2*v^(2-1)*1) v :=
    (hasDerivAt_const v 1).add ((hasDerivAt_id v).pow 2)
  have e : v/R v = (0+2*v^(2-1)*1)/(2*Real.sqrt (1+v^2)) := by
    unfold R; ring
  rw [e]; exact h.sqrt (by positivity)

private theorem tail_integral {u b : ℝ} (hu : 0 < u) (hb : u ≤ b) :
    ∫ v in u..b, tailDensity v ≤ R u/u - 1 := by
  have hder (x : ℝ) (hx : 0 < x) : HasDerivAt (fun v => -(R v/v)) (tailDensity x) x := by
    have H := ((rderiv x).div (hasDerivAt_id x) hx.ne').neg
    have eq : tailDensity x = -((x / R x * x - R x * 1)/x^2) := by
      unfold tailDensity
      field_simp [hx.ne',(rpos x).ne']
      nlinarith only [rsq x]
    rw [eq]; exact H
  have hcont : ContinuousOn tailDensity (Icc u b) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hx' := hu.trans_le hx.1
    unfold tailDensity R; fun_prop (disch := positivity)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hder x (hu.trans_le ((uIcc_of_le hb ▸ hx).1)))
    (hcont.intervalIntegrable_of_Icc hb)
  have hb1 : 1 ≤ R b/b := (le_div_iff₀ (hu.trans_le hb)).mpr (by
    rw [one_mul]; unfold R; exact Real.le_sqrt_of_sq_le (by linarith))
  linarith only [h,hb1]

private theorem tail_ratio {u : ℝ} (hu : 1 ≤ u) :
    R u/u - 1 ≤ (9/10:ℝ)/(1+u^2) := by
  have hu0 : 0 < u := by linarith
  have hp : 0 < 1+u^2 := by positivity
  have hru := rpos u
  rw [le_div_iff₀ hp]
  have hs : (R u/u - 1) * (1+u^2) = (1+u^2)/(u*(R u+u)) := by
    rw [div_sub_one hu0.ne',div_mul_eq_mul_div,eq_div_iff (by positivity),div_mul_eq_mul_div,div_eq_iff hu0.ne']
    linear_combination (1+u^2)*u*(rsq u)
  rw [hs,div_le_iff₀ (by positivity)]
  have hsq : 1 ≤ u^2 := by nlinarith
  have hratio : (10+u^2)^2 ≤ (9*u*R u)^2 := by
    rw [mul_pow,rsq,mul_pow]
    nlinarith [sq_nonneg (u^2-1),mul_nonneg (sub_nonneg.mpr hsq) (show 0 ≤ u^2+2 by positivity)]
  nlinarith only [(abs_le_of_sq_le_sq' hratio (by positivity)).2]

set_option maxHeartbeats 800000 in
/-- A common contraction factor for the two half-dimensional iteration kernels.
The argument u is the square root of s-1. -/
theorem kernel_contraction {u b : ℝ} (hu : 0 ≤ u) (hb : u ≤ b) :
    (1 ≤ u → (∫ v in u..b, tailDensity v) ≤ (19/20:ℝ)/(1+u^2)) ∧
    (∫ v in u..b, clippedDensity v) ≤ (19/20:ℝ)/(1+u^2) := by
  have htail {x t : ℝ} (hx : 1 ≤ x) (ht : x ≤ t) :=
    (tail_integral (by linarith : 0<x) ht).trans (tail_ratio hx)
  have hweak (x : ℝ) : (9/10:ℝ)/(1+x^2) ≤ (19/20:ℝ)/(1+x^2) := by
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  refine ⟨fun h => (htail h hb).trans (hweak u),?_⟩
  have hclip : Continuous clippedDensity := by
    have hn (v : ℝ) : max 2 (v^2) * Real.sqrt (1+v^2) ≠ 0 :=
      (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left ..)) (rpos v)).ne'
    unfold clippedDensity R; fun_prop (disch := exact hn _)
  let w := Real.sqrt 2
  have hw : w^2=2 := Real.sq_sqrt (by norm_num)
  have hw1 : 1 ≤ w := by dsimp [w]; norm_num
  have heq {x t : ℝ} (hx : w ≤ x) (ht : x ≤ t) :
      (∫ v in x..t, clippedDensity v) = ∫ v in x..t, tailDensity v := by
    apply intervalIntegral.integral_congr
    intro v hv
    have h := hx.trans ((uIcc_of_le ht ▸ hv).1)
    have hs : 2 ≤ v^2 := by nlinarith only [hw,mul_self_le_mul_self (by linarith : 0 ≤ w) h]
    simp [clippedDensity,tailDensity,max_eq_right hs]
  by_cases h : w ≤ u
  · rw [heq h hb]
    exact (htail (hw1.trans h) hb).trans (hweak u)
  have hwu := le_of_not_ge h
  let t := max w b
  have hbt : b ≤ t := le_max_right _ _
  have hwt : w ≤ t := le_max_left _ _
  have hupp : (∫ v in u..b, clippedDensity v) ≤ ∫ v in u..t, clippedDensity v := by
    apply intervalIntegral.integral_mono_interval le_rfl hb hbt
    · exact Filter.Eventually.of_forall fun x => by
        change 0 ≤ 1/(max 2 (x^2)*R x)
        exact div_nonneg zero_le_one (mul_nonneg ((by norm_num : (0:ℝ)≤2).trans (le_max_left ..)) (rpos x).le)
    · exact hclip.intervalIntegrable _ _
  apply hupp.trans
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=w) (hclip.intervalIntegrable _ _) (hclip.intervalIntegrable _ _),
    heq le_rfl hwt]
  have hfirst : (∫ v in u..w, clippedDensity v) ≤ (w-u)/2 := by
    have H := intervalIntegral.integral_mono_on hwu (hclip.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _ : IntervalIntegrable (fun _ : ℝ => (1/2:ℝ)) volume u w)
      (fun v _ => by
        have hr : 1 ≤ R v := by unfold R; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg v])
        dsimp [clippedDensity]
        apply one_div_le_one_div_of_le (by norm_num)
        nlinarith only [mul_le_mul (le_max_left (2:ℝ) (v^2)) hr (by norm_num) (by positivity)])
    simpa [intervalIntegral.integral_const,smul_eq_mul,div_eq_mul_inv] using H
  have hlast := tail_integral (by linarith : 0<w) hwt
  have hr : R w/w -1 ≤ (23/100:ℝ) := by
    have h1 : R w ≤ 123/100*w := by
      have hs := rsq w
      exact (abs_le_of_sq_le_sq' (show (R w)^2 ≤ (123/100*w)^2 by nlinarith only [hs,hw]) (by linarith)).2
    rw [sub_le_iff_le_add,div_le_iff₀ (by linarith)]
    linarith only [h1]
  have hw' : w ≤ (142/100:ℝ) := by nlinarith [sq_nonneg (w-142/100)]
  apply le_trans (add_le_add hfirst (hlast.trans hr))
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [mul_nonneg hu (sq_nonneg (u-94/100)),mul_le_mul_of_nonneg_right hw' (by positivity : 0≤1+u^2),hu]

end IwaniecShift
