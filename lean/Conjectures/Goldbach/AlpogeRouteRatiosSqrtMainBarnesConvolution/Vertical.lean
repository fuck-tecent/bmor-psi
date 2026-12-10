import Mathlib

open Complex MeasureTheory Set
namespace SqrtBarnes

private theorem norm_gamma {a : ℂ} (ha : 0 < a.re) : ‖Gamma a‖ ≤ Real.Gamma a.re := by
  rw [Complex.Gamma_eq_integral ha]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [Real.Gamma_eq_integral ha]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx,Complex.sub_re,Complex.one_re]

private theorem gamma_cont {a : ℂ} (h : 0 < a.re) : ContinuousAt Gamma a := by
  apply DifferentiableAt.continuousAt (𝕜:=ℂ)
  apply Complex.differentiableAt_Gamma
  intro n hn
  have hh := congrArg Complex.re hn
  simp only [Complex.neg_re,Complex.natCast_re] at hh
  linarith only [h,hh,Nat.cast_nonneg (α:=ℝ) n]

private theorem decay (a : ℂ) (ha : 1 ≤ a.re) :
    (1+a.im^2)*‖Gamma a‖ ≤ Real.Gamma (a.re+2) := by
  have hnorm := Complex.sq_norm_sub_sq_re a
  have hnorm' := Complex.sq_norm_sub_sq_re (a+1)
  simp only [Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,add_zero] at hnorm'
  have hle : ‖a‖ ≤ ‖a+1‖ := by nlinarith only [hnorm,hnorm',ha,norm_nonneg (a+1)]
  have hs : 1+a.im^2 ≤ ‖a‖^2 := by nlinarith only [hnorm,ha,sq_nonneg (a.re-1)]
  have hne : a ≠ 0 := by intro H; rw [H,Complex.zero_re] at ha; linarith
  have hne' : a+1 ≠ 0 := by intro H; have HH := congrArg Complex.re H; simp at HH; linarith
  calc
    _ ≤ (‖a‖*‖a+1‖)*‖Gamma a‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact hs.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_left hle (norm_nonneg _))
    _ = ‖Gamma ((a+1)+1)‖ := by rw [Gamma_add_one (a+1) hne',Gamma_add_one a hne,norm_mul,norm_mul]; ring
    _ ≤ _ := by
      have hh := norm_gamma (a:=(a+1)+1) (by simp; linarith)
      simpa only [Complex.add_re,Complex.one_re,show a.re+1+1=a.re+2 by ring] using hh

noncomputable def line (σ y : ℝ) : ℂ := (σ:ℂ)+(y:ℂ)*I
@[simp] theorem line_re (σ y : ℝ) : (line σ y).re = σ := by simp [line]
@[simp] theorem line_im (σ y : ℝ) : (line σ y).im = y := by simp [line]

theorem pair_integrable {σ : ℝ} (hσ : 1 ≤ σ) (hσ' : σ < 3/2) :
    Integrable (fun y : ℝ => Gamma (line σ y)*Gamma (3/2-line σ y)) := by
  have hyre (y : ℝ) : ((3/2:ℂ)-line σ y).re = 3/2-σ := by simp
  let K := Real.Gamma (σ+2)*Real.Gamma (3/2-σ)
  apply (integrable_inv_one_add_sq.const_mul K).mono'
  · apply Continuous.aestronglyMeasurable
    apply continuous_iff_continuousAt.mpr
    intro y
    exact ((gamma_cont (a:=line σ y) (by simp; linarith)).comp (f:=fun x : ℝ => line σ x) (by unfold line; fun_prop)).mul
      ((gamma_cont (a:=3/2-line σ y) (by rw [hyre]; linarith)).comp (f:=fun x : ℝ => 3/2-line σ x) (by unfold line; fun_prop))
  · apply Filter.Eventually.of_forall
    intro y
    have h1 := decay (line σ y) (by simpa using hσ)
    simp only [line_re,line_im] at h1
    have h2 := norm_gamma (a:=3/2-line σ y) (by rw [hyre]; linarith)
    rw [hyre] at h2
    have h := mul_le_mul h1 h2 (norm_nonneg _) (Real.Gamma_pos_of_pos (by linarith)).le
    change ‖Gamma (line σ y)*Gamma (3/2-line σ y)‖ ≤ K*(1+y^2)⁻¹
    rw [norm_mul,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    dsimp only [K]
    nlinarith only [h]
end SqrtBarnes

