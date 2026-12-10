import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

open scoped Topology Real Complex
open Set Filter MeasureTheory Complex

noncomputable section

namespace AlpogeRouteParityResidueFreeSignedTransferZetaResidueAux

private def sinc (u : ℝ) : ℝ :=
  if u = 1 then 1 else Real.sin (Real.pi * (u - 1)) / (Real.pi * (u - 1))

private def sinc1 (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, -(Real.pi * t) * Real.sin (Real.pi * t * (u - 1))

private def sinc2 (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, -(Real.pi * t) ^ 2 * Real.cos (Real.pi * t * (u - 1))

private def wR (u : ℝ) : ℝ :=
  Real.exp (20 * (1 - u)) * (sinc u) ^ 2

private def wR1 (u : ℝ) : ℝ :=
  Real.exp (20 * (1 - u)) * (-20 * (sinc u) ^ 2 + 2 * sinc u * sinc1 u)

private def wR2 (u : ℝ) : ℝ :=
  Real.exp (20 * (1 - u)) *
    (400 * (sinc u) ^ 2 - 80 * sinc u * sinc1 u + 2 * (sinc1 u) ^ 2 + 2 * sinc u * sinc2 u)

private def wC (u : ℝ) : ℂ := ((wR u : ℝ) : ℂ)
private def wC1 (u : ℝ) : ℂ := ((wR1 u : ℝ) : ℂ)
private def wC2 (u : ℝ) : ℂ := ((wR2 u : ℝ) : ℂ)

private def W (v : ℝ) : ℂ := ∫ u in Ioi v, wC u

private def aFn (n : ℕ) : ℝ := ∑ d ∈ n.divisors, (d : ℝ)⁻¹

private def fractInv (u : ℝ) : ℂ :=
  Set.indicator (Ioo (0 : ℝ) 1) (fun t => ((t⁻¹ - (⌊t⁻¹⌋₊ : ℝ) : ℝ) : ℂ)) u

private lemma sinc_eq_integral (u : ℝ) :
    sinc u = ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t * (u - 1)) := by
  unfold sinc
  by_cases hu : u = 1
  · subst hu
    simp
  · rw [ite_eq_right hu]
    set a : ℝ := Real.pi * (u - 1)
    have ha : a ≠ 0 := mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hu)
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Real.sin (a * x) / a) (Real.cos (a * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => a * x) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      have h2 : HasDerivAt (fun x : ℝ => Real.sin (a * x)) (Real.cos (a * t) * a) t := h1.sin
      have h3 : HasDerivAt (fun x : ℝ => Real.sin (a * x) / a) (Real.cos (a * t) * a / a) t :=
        h2.div_const a
      rwa [mul_div_cancel_right₀ _ ha] at h3
    have hcont : Continuous (fun t : ℝ => Real.cos (a * t)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
    have heq : (∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t * (u - 1))) =
        ∫ t in (0 : ℝ)..1, Real.cos (a * t) :=
      intervalIntegral.integral_congr fun t _ => by congr 1; ring
    rw [heq, hftc]
    simp [a]

private lemma hasDerivAt_sinc (u : ℝ) : HasDerivAt sinc (sinc1 u) u := by
  have hfun : sinc = fun x => ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * t * (x - 1)) :=
    funext sinc_eq_integral
  rw [hfun]
  unfold sinc1
  have hF_meas : ∀ᶠ x in 𝓝 u,
      AEStronglyMeasurable (fun t : ℝ => Real.cos (Real.pi * t * (x - 1)))
        (volume.restrict (uIoc 0 1)) :=
    Filter.Eventually.of_forall fun x =>
      (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).mul continuous_const)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (fun t : ℝ => Real.cos (Real.pi * t * (u - 1))) volume 0 1 :=
    (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).mul continuous_const)).intervalIntegrable 0 1
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ => -(Real.pi * t) * Real.sin (Real.pi * t * (u - 1)))
      (volume.restrict (uIoc 0 1)) :=
    ((continuous_const.mul continuous_id).neg.mul
      (Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).mul continuous_const))).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      ∀ x ∈ Metric.ball u 1,
        ‖-(Real.pi * t) * Real.sin (Real.pi * t * (x - 1))‖ ≤ Real.pi := by
    refine Filter.Eventually.of_forall fun t ht x _ => ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg Real.pi_pos.le ht.1.le)]
    calc
      Real.pi * t * |Real.sin (Real.pi * t * (x - 1))| ≤ Real.pi * t * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (mul_nonneg Real.pi_pos.le ht.1.le)
      _ = Real.pi * t := mul_one _
      _ ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le
      _ = Real.pi := mul_one _
  have h_diff : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      ∀ x ∈ Metric.ball u 1,
        HasDerivAt (fun y : ℝ => Real.cos (Real.pi * t * (y - 1)))
          (-(Real.pi * t) * Real.sin (Real.pi * t * (x - 1))) x := by
    refine Filter.Eventually.of_forall fun t _ x _ => ?_
    have hlin : HasDerivAt (fun y : ℝ => Real.pi * t * (y - 1)) (Real.pi * t) x := by
      simpa using ((hasDerivAt_id x).sub_const 1).const_mul (Real.pi * t)
    have hcos := hlin.cos
    refine hcos.congr_deriv ?_; ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds u zero_lt_one) hF_meas hF_int hF'_meas h_bound
    (intervalIntegrable_const) h_diff).2

private lemma hasDerivAt_sinc1 (u : ℝ) : HasDerivAt sinc1 (sinc2 u) u := by
  unfold sinc1 sinc2
  have hF_meas : ∀ᶠ x in 𝓝 u,
      AEStronglyMeasurable (fun t : ℝ => -(Real.pi * t) * Real.sin (Real.pi * t * (x - 1)))
        (volume.restrict (uIoc 0 1)) :=
    Filter.Eventually.of_forall fun x =>
      ((continuous_const.mul continuous_id).neg.mul
        (Real.continuous_sin.comp
          ((continuous_const.mul continuous_id).mul continuous_const))).aestronglyMeasurable
  have hF_int : IntervalIntegrable
      (fun t : ℝ => -(Real.pi * t) * Real.sin (Real.pi * t * (u - 1))) volume 0 1 :=
    ((continuous_const.mul continuous_id).neg.mul
      (Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).mul continuous_const))).intervalIntegrable 0 1
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ => -(Real.pi * t) ^ 2 * Real.cos (Real.pi * t * (u - 1)))
      (volume.restrict (uIoc 0 1)) :=
    (((continuous_const.mul continuous_id).pow 2).neg.mul
      (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).mul continuous_const))).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      ∀ x ∈ Metric.ball u 1,
        ‖-(Real.pi * t) ^ 2 * Real.cos (Real.pi * t * (x - 1))‖ ≤ Real.pi ^ 2 := by
    refine Filter.Eventually.of_forall fun t ht x _ => ?_
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
    have hpt : (Real.pi * t) ^ 2 ≤ Real.pi ^ 2 := by
      have h1 : 0 ≤ Real.pi * t := mul_nonneg Real.pi_pos.le ht.1.le
      have h2 : Real.pi * t ≤ Real.pi := by nlinarith [ht.2, Real.pi_pos]
      nlinarith
    calc
      (Real.pi * t) ^ 2 * |Real.cos (Real.pi * t * (x - 1))| ≤ (Real.pi * t) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (sq_nonneg _)
      _ = (Real.pi * t) ^ 2 := mul_one _
      _ ≤ Real.pi ^ 2 := hpt
  have h_diff : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      ∀ x ∈ Metric.ball u 1,
        HasDerivAt (fun y : ℝ => -(Real.pi * t) * Real.sin (Real.pi * t * (y - 1)))
          (-(Real.pi * t) ^ 2 * Real.cos (Real.pi * t * (x - 1))) x := by
    refine Filter.Eventually.of_forall fun t _ x _ => ?_
    have hlin : HasDerivAt (fun y : ℝ => Real.pi * t * (y - 1)) (Real.pi * t) x := by
      simpa using ((hasDerivAt_id x).sub_const 1).const_mul (Real.pi * t)
    have hsin := hlin.sin.const_mul (-(Real.pi * t))
    refine hsin.congr_deriv ?_; ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds u zero_lt_one) hF_meas hF_int hF'_meas h_bound
    (intervalIntegrable_const) h_diff).2

private lemma continuous_sinc2 : Continuous sinc2 := by
  unfold sinc2
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  exact ((continuous_const.mul continuous_snd).pow 2).neg.mul
    (Real.continuous_cos.comp
      ((continuous_const.mul continuous_snd).mul (continuous_fst.sub continuous_const)))

private lemma abs_sinc_le_one (u : ℝ) : |sinc u| ≤ 1 := by
  rw [sinc_eq_integral, ← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
    (f := fun t : ℝ => Real.cos (Real.pi * t * (u - 1)))
    (fun t _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  simpa using h

private lemma abs_sinc1_le (u : ℝ) : |sinc1 u| ≤ Real.pi := by
  unfold sinc1
  rw [← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := Real.pi)
    (f := fun t : ℝ => -(Real.pi * t) * Real.sin (Real.pi * t * (u - 1)))
    (fun t ht => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg Real.pi_pos.le ht.1.le)]
      calc
        Real.pi * t * |Real.sin (Real.pi * t * (u - 1))| ≤ Real.pi * t * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (mul_nonneg Real.pi_pos.le ht.1.le)
        _ = Real.pi * t := mul_one _
        _ ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le
        _ = Real.pi := mul_one _)
  simpa using h

private lemma abs_sinc2_le (u : ℝ) : |sinc2 u| ≤ Real.pi ^ 2 := by
  unfold sinc2
  rw [← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := Real.pi ^ 2)
    (f := fun t : ℝ => -(Real.pi * t) ^ 2 * Real.cos (Real.pi * t * (u - 1)))
    (fun t ht => by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
      have hpt1 : 0 ≤ Real.pi * t := mul_nonneg Real.pi_pos.le ht.1.le
      have hpt2 : Real.pi * t ≤ Real.pi := by nlinarith [ht.2, Real.pi_pos]
      have hpt : (Real.pi * t) ^ 2 ≤ Real.pi ^ 2 := by nlinarith
      calc
        (Real.pi * t) ^ 2 * |Real.cos (Real.pi * t * (u - 1))| ≤ (Real.pi * t) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (sq_nonneg _)
        _ = (Real.pi * t) ^ 2 := mul_one _
        _ ≤ Real.pi ^ 2 := hpt)
  simpa using h

private lemma hasDerivAt_wR (u : ℝ) : HasDerivAt wR (wR1 u) u := by
  unfold wR wR1
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (20 * (1 - x)))
      (Real.exp (20 * (1 - u)) * (-20)) u := by
    have hlin : HasDerivAt (fun x : ℝ => 20 * (1 - x)) (-20) u := by
      have := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul 20
      refine this.congr_deriv ?_; ring
    exact hlin.exp
  have hsq : HasDerivAt (fun x : ℝ => (sinc x) ^ 2) (2 * sinc u * sinc1 u) u := by
    have := (hasDerivAt_sinc u).pow 2
    refine this.congr_deriv ?_; ring
  refine (hexp.mul hsq).congr_deriv ?_; ring

private lemma hasDerivAt_wR1 (u : ℝ) : HasDerivAt wR1 (wR2 u) u := by
  unfold wR1 wR2
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (20 * (1 - x)))
      (Real.exp (20 * (1 - u)) * (-20)) u := by
    have hlin : HasDerivAt (fun x : ℝ => 20 * (1 - x)) (-20) u := by
      have := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul 20
      refine this.congr_deriv ?_; ring
    exact hlin.exp
  have h1 : HasDerivAt (fun x : ℝ => -20 * (sinc x) ^ 2) (-40 * sinc u * sinc1 u) u := by
    have := ((hasDerivAt_sinc u).pow 2).const_mul (-20)
    refine this.congr_deriv ?_; ring
  have h2 : HasDerivAt (fun x : ℝ => 2 * sinc x * sinc1 x)
      (2 * (sinc1 u) ^ 2 + 2 * sinc u * sinc2 u) u := by
    have := (((hasDerivAt_sinc u).const_mul 2).mul (hasDerivAt_sinc1 u))
    refine this.congr_deriv ?_; ring
  have h12 : HasDerivAt (fun x : ℝ => -20 * (sinc x) ^ 2 + 2 * sinc x * sinc1 x)
      (-40 * sinc u * sinc1 u + (2 * (sinc1 u) ^ 2 + 2 * sinc u * sinc2 u)) u := h1.add h2
  refine (hexp.mul h12).congr_deriv ?_; ring

private lemma hasDerivAt_wC (u : ℝ) : HasDerivAt wC (wC1 u) u :=
  (hasDerivAt_wR u).ofReal_comp

private lemma hasDerivAt_wC1 (u : ℝ) : HasDerivAt wC1 (wC2 u) u :=
  (hasDerivAt_wR1 u).ofReal_comp

private lemma continuous_wC : Continuous wC :=
  (fun u => (hasDerivAt_wC u).differentiableAt) |> Differentiable.continuous

private lemma continuous_wC1 : Continuous wC1 :=
  (fun u => (hasDerivAt_wC1 u).differentiableAt) |> Differentiable.continuous

private lemma continuous_wC2 : Continuous wC2 := by
  unfold wC2 wR2
  have hs0 : Continuous sinc :=
    (fun u => (hasDerivAt_sinc u).differentiableAt) |> Differentiable.continuous
  have hs1 : Continuous sinc1 :=
    (fun u => (hasDerivAt_sinc1 u).differentiableAt) |> Differentiable.continuous
  refine Complex.continuous_ofReal.comp ?_
  refine (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul ?_
  exact ((((continuous_const.mul (hs0.pow 2)).sub
    ((continuous_const.mul hs0).mul hs1)).add
    (continuous_const.mul (hs1.pow 2))).add
    ((continuous_const.mul hs0).mul continuous_sinc2))

private lemma exp_20_eq (u : ℝ) : Real.exp (20 * (1 - u)) = Real.exp 20 * Real.exp (-20 * u) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma norm_wC_le (u : ℝ) : ‖wC u‖ ≤ Real.exp 20 * Real.exp (-20 * u) := by
  unfold wC wR
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (sq_nonneg _), exp_20_eq]
  have hsq : (sinc u) ^ 2 ≤ 1 := by
    have := abs_sinc_le_one u
    nlinarith [abs_nonneg (sinc u), sq_abs (sinc u)]
  have hexp : 0 ≤ Real.exp 20 * Real.exp (-20 * u) := by positivity
  nlinarith

private lemma norm_wC1_le (u : ℝ) : ‖wC1 u‖ ≤ (20 + 2 * Real.pi) * Real.exp 20 * Real.exp (-20 * u) := by
  unfold wC1 wR1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), exp_20_eq]
  have hs0 : |sinc u| ≤ 1 := abs_sinc_le_one u
  have hs1 : |sinc1 u| ≤ Real.pi := abs_sinc1_le u
  have hpoly : |-20 * (sinc u) ^ 2 + 2 * sinc u * sinc1 u| ≤ 20 + 2 * Real.pi := by
    calc
      |-20 * (sinc u) ^ 2 + 2 * sinc u * sinc1 u|
          ≤ |-20 * (sinc u) ^ 2| + |2 * sinc u * sinc1 u| := abs_add_le _ _
      _ = 20 * |sinc u| ^ 2 + 2 * |sinc u| * |sinc1 u| := by
          rw [abs_mul, abs_mul, abs_mul, show |(-20 : ℝ)| = 20 by norm_num,
            show |(2 : ℝ)| = 2 by norm_num, abs_pow]
      _ ≤ 20 * 1 ^ 2 + 2 * 1 * Real.pi := by
          have h1 : |sinc u| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg (sinc u)]
          have h2 : |sinc u| * |sinc1 u| ≤ 1 * Real.pi :=
            mul_le_mul hs0 hs1 (abs_nonneg _) zero_le_one
          linarith
      _ = 20 + 2 * Real.pi := by ring
  have hexp : 0 ≤ Real.exp 20 * Real.exp (-20 * u) := by positivity
  nlinarith

private lemma norm_wC2_le (u : ℝ) :
    ‖wC2 u‖ ≤ (400 + 80 * Real.pi + 4 * Real.pi ^ 2) * Real.exp 20 * Real.exp (-20 * u) := by
  unfold wC2 wR2
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), exp_20_eq]
  have hs0 : |sinc u| ≤ 1 := abs_sinc_le_one u
  have hs1 : |sinc1 u| ≤ Real.pi := abs_sinc1_le u
  have hs2 : |sinc2 u| ≤ Real.pi ^ 2 := abs_sinc2_le u
  have h00 : |sinc u| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (sinc u)]
  have h11 : |sinc1 u| ^ 2 ≤ Real.pi ^ 2 := by nlinarith [abs_nonneg (sinc1 u), Real.pi_pos]
  have h01 : |sinc u| * |sinc1 u| ≤ Real.pi := by nlinarith [abs_nonneg (sinc u), abs_nonneg (sinc1 u), Real.pi_pos]
  have h02 : |sinc u| * |sinc2 u| ≤ Real.pi ^ 2 := by nlinarith [abs_nonneg (sinc u), abs_nonneg (sinc2 u), Real.pi_pos]
  have hpoly :
      |400 * (sinc u) ^ 2 - 80 * sinc u * sinc1 u + 2 * (sinc1 u) ^ 2 + 2 * sinc u * sinc2 u| ≤
        400 + 80 * Real.pi + 4 * Real.pi ^ 2 := by
    have h1 := abs_add_le (400 * (sinc u) ^ 2 - 80 * sinc u * sinc1 u + 2 * (sinc1 u) ^ 2)
      (2 * sinc u * sinc2 u)
    have h2 := abs_add_le (400 * (sinc u) ^ 2 - 80 * sinc u * sinc1 u) (2 * (sinc1 u) ^ 2)
    have h3 := abs_sub (400 * (sinc u) ^ 2) (80 * sinc u * sinc1 u)
    have ha1 : |400 * (sinc u) ^ 2| = 400 * |sinc u| ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 400), abs_pow]
    have ha2 : |80 * sinc u * sinc1 u| = 80 * (|sinc u| * |sinc1 u|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 80), mul_assoc]
    have ha3 : |2 * (sinc1 u) ^ 2| = 2 * |sinc1 u| ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
    have ha4 : |2 * sinc u * sinc2 u| = 2 * (|sinc u| * |sinc2 u|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
    linarith
  have hexp : 0 ≤ Real.exp 20 * Real.exp (-20 * u) := by positivity
  nlinarith

private lemma integrableOn_wC_Ioi (v : ℝ) : IntegrableOn wC (Ioi v) := by
  have hint : IntegrableOn (fun u : ℝ => Real.exp 20 * Real.exp (-20 * u)) (Ioi v) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-20 : ℝ) < 0) v).const_mul (Real.exp 20)
  exact hint.mono' continuous_wC.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => norm_wC_le u)

private lemma norm_W_le (v : ℝ) : ‖W v‖ ≤ (Real.exp 20 / 20) * Real.exp (-20 * v) := by
  unfold W
  have hint : IntegrableOn (fun u : ℝ => Real.exp 20 * Real.exp (-20 * u)) (Ioi v) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-20 : ℝ) < 0) v).const_mul (Real.exp 20)
  calc
    ‖∫ u in Ioi v, wC u‖ ≤ ∫ u in Ioi v, ‖wC u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioi v, Real.exp 20 * Real.exp (-20 * u) :=
      setIntegral_mono_on (integrableOn_wC_Ioi v).norm hint measurableSet_Ioi
        fun u _ => norm_wC_le u
    _ = Real.exp 20 * ∫ u in Ioi v, Real.exp (-20 * u) := integral_const_mul _ _
    _ = Real.exp 20 * (-Real.exp (-20 * v) / (-20)) := by
        rw [integral_exp_mul_Ioi (by norm_num : (-20 : ℝ) < 0) v]
    _ = (Real.exp 20 / 20) * Real.exp (-20 * v) := by ring

private lemma W_eq_sub_integral (v : ℝ) (hv : 0 ≤ v) :
    W v = W 0 - ∫ u in (0 : ℝ)..v, wC u := by
  unfold W
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) v ∪ Ioi v := (Ioc_union_Ioi_eq_Ioi hv).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) v) (Ioi v) := Set.disjoint_left.mpr fun x hx1 hx2 =>
    not_lt_of_ge hx1.2 hx2
  have h0 := integrableOn_wC_Ioi 0
  have h1 : IntegrableOn wC (Ioc (0 : ℝ) v) := h0.mono_set Ioc_subset_Ioi_self
  have h2 : IntegrableOn wC (Ioi v) := integrableOn_wC_Ioi v
  have hsum : (∫ u in Ioi (0 : ℝ), wC u) =
      (∫ u in Ioc (0 : ℝ) v, wC u) + ∫ u in Ioi v, wC u := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi h1 h2]
  rw [intervalIntegral.integral_of_le hv]
  exact eq_sub_of_add_eq' hsum.symm

private lemma hasDerivAt_W {v : ℝ} (hv : 0 < v) : HasDerivAt W (-wC v) v := by
  have h0 : HasDerivAt (fun x : ℝ => W 0 - ∫ u in (0 : ℝ)..x, wC u) (0 - wC v) v :=
    (hasDerivAt_const v (W 0)).sub
      (intervalIntegral.integral_hasDerivAt_right (continuous_wC.intervalIntegrable 0 v)
        (continuous_wC.stronglyMeasurableAtFilter volume (𝓝 v)) continuous_wC.continuousAt)
  rw [zero_sub] at h0
  refine h0.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hv] with x hx
  exact W_eq_sub_integral x (le_of_lt hx)

private lemma continuousAt_W {v : ℝ} (hv : 0 < v) : ContinuousAt W v :=
  (hasDerivAt_W hv).continuousAt

private lemma tendsto_intervalIntegral_Ioi_zero {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi (0 : ℝ))) :
    Tendsto (fun n : ℕ => ∫ u in ((n : ℝ) + 1)⁻¹..((n : ℝ) + 1), f u) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), f u)) := by
  let F : ℕ → ℝ → ℂ := fun n => Set.indicator (Ioc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1)) f
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioi (0 : ℝ))) :=
    fun n => hf.aestronglyMeasurable.indicator measurableSet_Ioc
  have hF_bound : ∀ n : ℕ, ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), ‖F n u‖ ≤ ‖f u‖ := fun n =>
    Filter.Eventually.of_forall fun u => by
      dsimp only [F]
      by_cases hu : u ∈ Ioc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1)
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu, norm_zero]; exact norm_nonneg _
  have hF_lim : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), Tendsto (fun n : ℕ => F n u) atTop (𝓝 (f u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    obtain ⟨N1, hN1⟩ := exists_nat_gt u⁻¹
    obtain ⟨N2, hN2⟩ := exists_nat_gt u
    refine tendsto_atTop_of_eventually_const (i₀ := max N1 N2) fun n hn => ?_
    have hn1 : u⁻¹ < (n : ℝ) + 1 := by
      have : (N1 : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
      linarith
    have hn2 : u ≤ (n : ℝ) + 1 := by
      have : (N2 : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
      linarith
    have hmem : u ∈ Ioc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1) := by
      refine ⟨?_, hn2⟩
      exact (inv_lt_comm₀ hu (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hn1
    exact Set.indicator_of_mem hmem f
  have ht := tendsto_integral_filter_of_dominated_convergence (fun u => ‖f u‖)
    (Filter.Eventually.of_forall hF_meas) (Filter.Eventually.of_forall hF_bound) hf.norm hF_lim
  refine ht.congr fun n => ?_
  have hab : ((n : ℝ) + 1)⁻¹ ≤ (n : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (inv_le_one_of_one_le₀ h1).trans h1
  have hsub : Ioc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1) ⊆ Ioi (0 : ℝ) := fun x hx =>
    lt_trans (inv_pos.mpr (by positivity)) hx.1
  rw [intervalIntegral.integral_of_le hab]
  dsimp only [F]
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left hsub]

private lemma integrableOn_rpow_exp_Ioi {α : ℝ} (hα : -1 < α) :
    IntegrableOn (fun u : ℝ => u ^ α * Real.exp (-20 * u)) (Ioi (0 : ℝ)) := by
  have hcont : Continuous (fun u : ℝ => (Real.exp (-20 * u) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hm := mellinConvergent_of_isBigO_rpow_exp (a := 20) (b := 0) (by norm_num)
    (f := fun u : ℝ => (Real.exp (-20 * u) : ℂ)) (s := ((α + 1 : ℝ) : ℂ))
    (hcont.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun t => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]))
    (Asymptotics.IsBigO.of_bound 1 (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, neg_zero, Real.rpow_zero,
        abs_one, mul_one, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith [ht.out])))
    (by simpa using (by linarith : (0 : ℝ) < α + 1))
  have hnorm : IntegrableOn (fun u : ℝ => ‖(u : ℂ) ^ (((α + 1 : ℝ) : ℂ) - 1) • (Real.exp (-20 * u) : ℂ)‖)
      (Ioi (0 : ℝ)) := hm.norm
  refine hnorm.congr_fun (fun u hu => ?_) measurableSet_Ioi
  have hu' : 0 < u := hu
  dsimp only
  rw [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu',
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp

private lemma mellinConvergent_of_exp_bound {f : ℝ → ℂ} {C : ℝ} {s : ℂ}
    (hfc : ContinuousOn f (Ioi 0)) (hbound : ∀ u ∈ Ioi (0 : ℝ), ‖f u‖ ≤ C * Real.exp (-20 * u))
    (hs : 0 < s.re) : MellinConvergent f s := by
  have hC : 0 ≤ C := by
    have := hbound 1 (by simp : (1 : ℝ) ∈ Ioi (0 : ℝ))
    have hexp : 0 < Real.exp (-20 * 1) := Real.exp_pos _
    nlinarith [norm_nonneg (f 1)]
  have hdom : IntegrableOn (fun u : ℝ => C * (u ^ (s.re - 1) * Real.exp (-20 * u))) (Ioi (0 : ℝ)) :=
    (integrableOn_rpow_exp_Ioi (by linarith : -1 < s.re - 1)).const_mul C
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.smul (f := fun u : ℝ => (u : ℂ) ^ (s - 1)) ?_ hfc
    intro u hu
    exact (Complex.continuousAt_ofReal_cpow_const u (s - 1) (Or.inr (ne_of_gt hu))).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hu, sub_re, one_re]
    calc
      u ^ (s.re - 1) * ‖f u‖ ≤ u ^ (s.re - 1) * (C * Real.exp (-20 * u)) :=
        mul_le_mul_of_nonneg_left (hbound u hu) (Real.rpow_nonneg hu.le _)
      _ = C * (u ^ (s.re - 1) * Real.exp (-20 * u)) := by ring

private lemma mellin_ibp {f f' : ℝ → ℂ} {C C' : ℝ} {s : ℂ}
    (hs : 0 < s.re)
    (hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt f (f' u) u)
    (hfc' : ContinuousOn f' (Ioi 0))
    (hbound : ∀ u ∈ Ioi (0 : ℝ), ‖f u‖ ≤ C * Real.exp (-20 * u))
    (hbound' : ∀ u ∈ Ioi (0 : ℝ), ‖f' u‖ ≤ C' * Real.exp (-20 * u)) :
    s * mellin f s + mellin f' (s + 1) = 0 := by
  have hfc : ContinuousOn f (Ioi 0) := fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
  have hm1 : MellinConvergent f s := mellinConvergent_of_exp_bound hfc hbound hs
  have hm2 : MellinConvergent f' (s + 1) :=
    mellinConvergent_of_exp_bound hfc' hbound' (by simp; linarith)
  have hI_eq : ∀ (a b : ℝ), 0 < a → a ≤ b →
      s * (∫ u in a..b, (u : ℂ) ^ (s - 1) * f u) + (∫ u in a..b, (u : ℂ) ^ s * f' u) =
      (b : ℂ) ^ s * f b - (a : ℂ) ^ s * f a := by
    intro a b ha hab
    have hprod_deriv : ∀ u ∈ uIcc a b,
        HasDerivAt (fun x : ℝ => (x : ℂ) ^ s * f x)
          (s * ((u : ℂ) ^ (s - 1) * f u) + (u : ℂ) ^ s * f' u) u := by
      intro u hu
      rw [Set.uIcc_of_le hab] at hu
      have hu0 : 0 < u := lt_of_lt_of_le ha hu.1
      have hs0 : s ≠ 0 := fun h => by simp [h] at hs
      have hcp : HasDerivAt (fun x : ℝ => (x : ℂ) ^ s) (s * (u : ℂ) ^ (s - 1)) u :=
        hasDerivAt_ofReal_cpow_const (ne_of_gt hu0) hs0
      have hmul := hcp.mul (hderiv u hu0)
      refine hmul.congr_deriv ?_; ring
    have hint1 : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ (s - 1) * f u) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      refine ContinuousOn.mul ?_ (hfc.mono fun u hu => lt_of_lt_of_le ha hu.1)
      intro u hu
      exact (Complex.continuousAt_ofReal_cpow_const u (s - 1)
        (Or.inr (ne_of_gt (lt_of_lt_of_le ha hu.1)))).continuousWithinAt
    have hint2 : IntervalIntegrable (fun u : ℝ => (u : ℂ) ^ s * f' u) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      refine ContinuousOn.mul ?_ (hfc'.mono fun u hu => lt_of_lt_of_le ha hu.1)
      intro u hu
      exact (Complex.continuousAt_ofReal_cpow_const u s
        (Or.inr (ne_of_gt (lt_of_lt_of_le ha hu.1)))).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv
      ((hint1.const_mul s).add hint2)
    rw [intervalIntegral.integral_add (hint1.const_mul s) hint2,
      intervalIntegral.integral_const_mul] at hftc
    exact hftc
  have h_tend_zero : Tendsto (fun a : ℝ => (a : ℂ) ^ s * f a) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun a : ℝ => max C 0 * a ^ s.re) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun a : ℝ => a ^ s.re) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc := (Real.continuous_rpow_const hs.le).continuousAt (x := (0 : ℝ))
        rw [ContinuousAt, Real.zero_rpow (ne_of_gt hs)] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      simpa using h0.const_mul (max C 0)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos ha]
    have hexp : Real.exp (-20 * a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ha.out])
    calc
      a ^ s.re * ‖f a‖ ≤ a ^ s.re * (C * Real.exp (-20 * a)) :=
        mul_le_mul_of_nonneg_left (hbound a ha) (Real.rpow_nonneg ha.le _)
      _ ≤ a ^ s.re * (max C 0 * 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ha.le _)
        have h1 : C * Real.exp (-20 * a) ≤ max C 0 * Real.exp (-20 * a) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        have h2 : max C 0 * Real.exp (-20 * a) ≤ max C 0 * 1 :=
          mul_le_mul_of_nonneg_left hexp (le_max_right _ _)
        linarith
      _ = max C 0 * a ^ s.re := by ring
  have h_tend_top : Tendsto (fun b : ℝ => (b : ℂ) ^ s * f b) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim0 : Tendsto (fun b : ℝ => b ^ s.re * Real.exp (-20 * b)) atTop (𝓝 0) := by
      have hlo := isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0 : ℝ) < 20) (-s.re)
      have h1 := hlo.tendsto_div_nhds_zero
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      rw [Real.rpow_neg hb.le, div_inv_eq_mul, mul_comm]
    have hlim : Tendsto (fun b : ℝ => max C 0 * (b ^ s.re * Real.exp (-20 * b))) atTop (𝓝 0) := by
      simpa using hlim0.const_mul (max C 0)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hb]
    calc
      b ^ s.re * ‖f b‖ ≤ b ^ s.re * (C * Real.exp (-20 * b)) :=
        mul_le_mul_of_nonneg_left (hbound b hb) (Real.rpow_nonneg hb.le _)
      _ ≤ b ^ s.re * (max C 0 * Real.exp (-20 * b)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
          (Real.rpow_nonneg hb.le _)
      _ = max C 0 * (b ^ s.re * Real.exp (-20 * b)) := by ring
  have hseq_a : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Filter.Eventually.of_forall fun n => inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)⟩
  have hseq_b : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hL1 : Tendsto (fun n : ℕ => ∫ u in ((n : ℝ) + 1)⁻¹..((n : ℝ) + 1), (u : ℂ) ^ (s - 1) * f u)
      atTop (𝓝 (mellin f s)) := by
    have hm1' : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * f u) (Ioi 0) := by
      simpa [MellinConvergent, smul_eq_mul] using hm1
    simpa [mellin, smul_eq_mul] using tendsto_intervalIntegral_Ioi_zero hm1'
  have hL2 : Tendsto (fun n : ℕ => ∫ u in ((n : ℝ) + 1)⁻¹..((n : ℝ) + 1), (u : ℂ) ^ s * f' u)
      atTop (𝓝 (mellin f' (s + 1))) := by
    have hm2' : IntegrableOn (fun u : ℝ => (u : ℂ) ^ s * f' u) (Ioi 0) := by
      simpa [MellinConvergent, smul_eq_mul, add_sub_cancel_right] using hm2
    simpa [mellin, smul_eq_mul, add_sub_cancel_right] using tendsto_intervalIntegral_Ioi_zero hm2'
  have hLHS : Tendsto
      (fun n : ℕ => s * (∫ u in ((n : ℝ) + 1)⁻¹..((n : ℝ) + 1), (u : ℂ) ^ (s - 1) * f u) +
        ∫ u in ((n : ℝ) + 1)⁻¹..((n : ℝ) + 1), (u : ℂ) ^ s * f' u)
      atTop (𝓝 (s * mellin f s + mellin f' (s + 1))) :=
    (hL1.const_mul s).add hL2
  have hRHS : Tendsto
      (fun n : ℕ => ((((n : ℝ) + 1 : ℝ) : ℂ) ^ s * f ((n : ℝ) + 1)) -
        (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) ^ s * f (((n : ℝ) + 1)⁻¹)))
      atTop (𝓝 0) := by
    simpa using (h_tend_top.comp hseq_b).sub (h_tend_zero.comp hseq_a)
  have heq : ∀ n : ℕ,
      s * (∫ u in ((n : ℝ) + 1)⁻¹..((n : ℝ) + 1), (u : ℂ) ^ (s - 1) * f u) +
        (∫ u in ((n : ℝ) + 1)⁻¹..((n : ℝ) + 1), (u : ℂ) ^ s * f' u) =
      ((((n : ℝ) + 1 : ℝ) : ℂ) ^ s * f ((n : ℝ) + 1)) -
        (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) ^ s * f (((n : ℝ) + 1)⁻¹)) := by
    intro n
    have ha : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    have hab : ((n : ℝ) + 1)⁻¹ ≤ (n : ℝ) + 1 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (inv_le_one_of_one_le₀ h1).trans h1
    exact hI_eq _ _ ha hab
  exact tendsto_nhds_unique (hLHS.congr heq) hRHS

private lemma mellin_W_eq {s : ℂ} (hs : 0 < s.re) :
    mellin W s = mellin wC (1 + s) / s := by
  have h0 : s * mellin W s + mellin (fun u => -wC u) (s + 1) = 0 :=
    mellin_ibp hs (fun u hu => hasDerivAt_W hu) continuous_wC.neg.continuousOn
      (fun u _ => norm_W_le u) (fun u _ => by simpa using norm_wC_le u)
  have hneg : mellin (fun u => -wC u) (s + 1) = -mellin wC (1 + s) := by
    rw [show s + 1 = 1 + s by ring]
    unfold mellin
    simp [integral_neg]
  rw [hneg] at h0
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have h1 : s * mellin W s = mellin wC (1 + s) := by linear_combination h0
  exact eq_div_of_mul_eq hs0 (by rw [mul_comm]; exact h1)

private lemma mellin_wC_ibp2 {s : ℂ} (hs : 0 < s.re) :
    mellin wC (1 + s) = ((s + 1) * (s + 2))⁻¹ * mellin wC2 (s + 3) := by
  have h1 : (s + 1) * mellin wC (s + 1) + mellin wC1 (s + 1 + 1) = 0 :=
    mellin_ibp (by simp; linarith) (fun u _ => hasDerivAt_wC u) continuous_wC1.continuousOn
      (fun u _ => norm_wC_le u) (fun u _ => norm_wC1_le u)
  have h2 : (s + 2) * mellin wC1 (s + 2) + mellin wC2 (s + 2 + 1) = 0 :=
    mellin_ibp (by simp; linarith) (fun u _ => hasDerivAt_wC1 u) continuous_wC2.continuousOn
      (fun u _ => norm_wC1_le u) (fun u _ => norm_wC2_le u)
  have hs1 : s + 1 ≠ 0 := fun h => by
    have := congr_arg Complex.re h; simp at this; linarith
  have hs2 : s + 2 ≠ 0 := fun h => by
    have := congr_arg Complex.re h; simp at this; linarith
  have h1' : (s + 1) * mellin wC (1 + s) = -mellin wC1 (s + 2) := by
    rw [show 1 + s = s + 1 by ring]
    rw [show s + 1 + 1 = s + 2 by ring] at h1
    linear_combination h1
  have h2' : (s + 2) * mellin wC1 (s + 2) = -mellin wC2 (s + 3) := by
    rw [show s + 2 + 1 = s + 3 by ring] at h2
    linear_combination h2
  have hprod : ((s + 1) * (s + 2)) * mellin wC (1 + s) = mellin wC2 (s + 3) := by
    calc
      ((s + 1) * (s + 2)) * mellin wC (1 + s) = (s + 2) * ((s + 1) * mellin wC (1 + s)) := by ring
      _ = (s + 2) * (-mellin wC1 (s + 2)) := by rw [h1']
      _ = -((s + 2) * mellin wC1 (s + 2)) := by ring
      _ = mellin wC2 (s + 3) := by rw [h2', neg_neg]
  have hne : (s + 1) * (s + 2) ≠ 0 := mul_ne_zero hs1 hs2
  calc
    mellin wC (1 + s) = ((s + 1) * (s + 2))⁻¹ * (((s + 1) * (s + 2)) * mellin wC (1 + s)) := by
      rw [inv_mul_cancel_left₀ hne]
    _ = ((s + 1) * (s + 2))⁻¹ * mellin wC2 (s + 3) := by rw [hprod]

private def CM : ℝ :=
  (400 + 80 * Real.pi + 4 * Real.pi ^ 2) * Real.exp 20 *
    ∫ u in Ioi (0 : ℝ), (1 + u ^ (4 : ℝ)) * Real.exp (-20 * u)

private lemma integrableOn_one_add_rpow4_exp :
    IntegrableOn (fun u : ℝ => (1 + u ^ (4 : ℝ)) * Real.exp (-20 * u)) (Ioi (0 : ℝ)) := by
  have h0 := integrableOn_rpow_exp_Ioi (α := 0) (by norm_num)
  have h4 := integrableOn_rpow_exp_Ioi (α := 4) (by norm_num)
  have hsum := h0.add h4
  refine hsum.congr_fun (fun u _ => ?_) measurableSet_Ioi
  dsimp only [Pi.add_apply]
  rw [Real.rpow_zero, one_mul]
  ring

private lemma CM_nonneg : 0 ≤ CM := by
  unfold CM
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun u hu => ?_)
  exact mul_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg hu.le _)) (Real.exp_pos _).le

private lemma norm_mellin_wC_le {s : ℂ} (hs0 : 0 < s.re) (hs2 : s.re ≤ 2) :
    ‖mellin wC (1 + s)‖ ≤ CM / (1 + s.im ^ 2) := by
  rw [mellin_wC_ibp2 hs0, norm_mul, norm_inv]
  have hden : 1 + s.im ^ 2 ≤ ‖(s + 1) * (s + 2)‖ := by
    rw [norm_mul]
    have h1 : 1 + s.im ^ 2 ≤ ‖s + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [add_re, one_re, add_im, one_im, add_zero]
      nlinarith
    have h12 : ‖s + 1‖ ≤ ‖s + 2‖ := by
      have hsq : ‖s + 1‖ ^ 2 ≤ ‖s + 2‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [add_re, one_re, add_im, one_im, add_zero, re_ofNat, im_ofNat]
        nlinarith
      nlinarith [norm_nonneg (s + 1), norm_nonneg (s + 2)]
    nlinarith [norm_nonneg (s + 1)]
  have hnum : ‖mellin wC2 (s + 3)‖ ≤ CM := by
    unfold mellin CM
    have hmc : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s + 3 - 1) • wC2 u) (Ioi (0 : ℝ)) :=
      mellinConvergent_of_exp_bound continuous_wC2.continuousOn (fun u _ => norm_wC2_le u)
        (by simp; linarith)
    calc
      ‖∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s + 3 - 1) • wC2 u‖
          ≤ ∫ u in Ioi (0 : ℝ), ‖(u : ℂ) ^ (s + 3 - 1) • wC2 u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioi (0 : ℝ), ((400 + 80 * Real.pi + 4 * Real.pi ^ 2) * Real.exp 20) *
            ((1 + u ^ (4 : ℝ)) * Real.exp (-20 * u)) := by
        refine setIntegral_mono_on hmc.norm (integrableOn_one_add_rpow4_exp.const_mul _)
          measurableSet_Ioi fun u hu => ?_
        have hu' : 0 < u := hu
        rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hu']
        have hre : (s + 3 - 1).re = s.re + 2 := by simp; ring
        rw [hre]
        have hrpow : u ^ (s.re + 2) ≤ 1 + u ^ (4 : ℝ) := by
          by_cases hu1 : u ≤ 1
          · have hle : u ^ (s.re + 2) ≤ 1 :=
              Real.rpow_le_one hu'.le hu1 (by linarith)
            linarith [Real.rpow_nonneg hu'.le (4 : ℝ)]
          · push Not at hu1
            have hle : u ^ (s.re + 2) ≤ u ^ (4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith)
            linarith
        calc
          u ^ (s.re + 2) * ‖wC2 u‖
              ≤ u ^ (s.re + 2) * ((400 + 80 * Real.pi + 4 * Real.pi ^ 2) * Real.exp 20 *
                  Real.exp (-20 * u)) :=
            mul_le_mul_of_nonneg_left (norm_wC2_le u) (Real.rpow_nonneg hu'.le _)
          _ ≤ (1 + u ^ (4 : ℝ)) * ((400 + 80 * Real.pi + 4 * Real.pi ^ 2) * Real.exp 20 *
                  Real.exp (-20 * u)) :=
            mul_le_mul_of_nonneg_right hrpow (by positivity)
          _ = (400 + 80 * Real.pi + 4 * Real.pi ^ 2) * Real.exp 20 *
                ((1 + u ^ (4 : ℝ)) * Real.exp (-20 * u)) := by ring
      _ = (400 + 80 * Real.pi + 4 * Real.pi ^ 2) * Real.exp 20 *
            ∫ u in Ioi (0 : ℝ), (1 + u ^ (4 : ℝ)) * Real.exp (-20 * u) :=
        integral_const_mul _ _
  have hpos : 0 < 1 + s.im ^ 2 := by positivity
  have hinv : ‖(s + 1) * (s + 2)‖⁻¹ ≤ (1 + s.im ^ 2)⁻¹ :=
    inv_anti₀ hpos hden
  rw [div_eq_inv_mul]
  exact mul_le_mul hinv hnum (norm_nonneg _) (inv_nonneg.mpr hpos.le)

private lemma differentiableAt_mellin_wC {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z => mellin wC (1 + z)) s := by
  have hd : DifferentiableAt ℂ (mellin wC) (1 + s) := by
    refine mellin_differentiableAt_of_isBigO_rpow_exp (a := 20) (b := 0) (by norm_num) ?_ ?_ ?_ ?_
    · exact continuous_wC.continuousOn.locallyIntegrableOn measurableSet_Ioi
    · refine Asymptotics.IsBigO.of_bound (Real.exp 20) (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact norm_wC_le t
    · refine Asymptotics.IsBigO.of_bound (Real.exp 20) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Real.norm_eq_abs, neg_zero, Real.rpow_zero, abs_one, mul_one]
      have hexp : Real.exp (-20 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.out])
      calc
        ‖wC t‖ ≤ Real.exp 20 * Real.exp (-20 * t) := norm_wC_le t
        _ ≤ Real.exp 20 * 1 := mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
        _ = Real.exp 20 := mul_one _
    · simp; linarith
  exact hd.comp s ((differentiableAt_const (1 : ℂ)).add differentiableAt_id)

/-! ### Analytic Representation & Vertical Bound for `riemannZeta` -/

private lemma measurable_fractInv : Measurable fractInv := by
  unfold fractInv
  refine Measurable.indicator ?_ measurableSet_Ioo
  refine Complex.continuous_ofReal.measurable.comp ?_
  have hfl : Measurable (fun t : ℝ => (⌊t⁻¹⌋₊ : ℝ)) :=
    (measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp (Nat.measurable_floor.comp measurable_inv)
  exact measurable_inv.sub hfl

private lemma norm_fractInv_le_one (u : ℝ) : ‖fractInv u‖ ≤ 1 := by
  unfold fractInv
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem hu, Complex.norm_real, Real.norm_eq_abs]
    have hu0 : 0 ≤ u⁻¹ := inv_nonneg.mpr hu.1.le
    have hlo : 0 ≤ u⁻¹ - (⌊u⁻¹⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le hu0)
    have hhi : u⁻¹ - (⌊u⁻¹⌋₊ : ℝ) < 1 := by linarith [Nat.lt_floor_add_one u⁻¹]
    rw [abs_of_nonneg hlo]
    exact hhi.le
  · rw [Set.indicator_of_notMem hu, norm_zero]; exact zero_le_one

private lemma differentiableAt_mellin_fractInv {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin fractInv) s := by
  refine mellin_differentiableAt_of_isBigO_rpow_exp (a := 1) (b := 0) zero_lt_one ?_ ?_ ?_ ?_
  · refine (LocallyIntegrableOn.mono_set ?_ subset_rfl)
    refine IntegrableOn.locallyIntegrableOn ?_
    have hdom : IntegrableOn (Set.indicator (Ioo (0 : ℝ) 1) (fun _ : ℝ => (1 : ℝ))) (Ioi (0 : ℝ)) := by
      have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (0 : ℝ) 1) :=
        MeasureTheory.integrableOn_const (hs := by simp)
      have hIoo : MeasurableSet (Ioo (0 : ℝ) 1) := measurableSet_Ioo
      rw [integrableOn_indicator_iff hIoo.nullMeasurableSet]
      exact h1.mono_set Set.inter_subset_left
    refine hdom.mono' measurable_fractInv.aestronglyMeasurable ?_
    filter_upwards with u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hu]; exact norm_fractInv_le_one u
    · rw [Set.indicator_of_notMem hu]; unfold fractInv; rw [Set.indicator_of_notMem hu, norm_zero]
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hnot : t ∉ Ioo (0 : ℝ) 1 := fun h => not_lt_of_ge ht h.2
    unfold fractInv
    rw [Set.indicator_of_notMem hnot, norm_zero, one_mul]
    exact norm_nonneg _
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [Real.norm_eq_abs, neg_zero, Real.rpow_zero, abs_one, mul_one]
    exact norm_fractInv_le_one t
  · exact hs

private lemma norm_mellin_fractInv_le {s : ℂ} (hs : 0 < s.re) :
    ‖mellin fractInv s‖ ≤ 1 / s.re := by
  have hint_rpow : IntegrableOn (fun u : ℝ => u ^ (s.re - 1)) (Ioo (0 : ℝ) 1) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re - 1)).1
  have hval : (∫ u in Ioo (0 : ℝ) 1, u ^ (s.re - 1)) = 1 / s.re := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith : -1 < s.re - 1))]
    rw [Real.one_rpow, Real.zero_rpow (by linarith : s.re - 1 + 1 ≠ 0)]
    have hsub : s.re - 1 + 1 = s.re := by ring
    rw [hsub, sub_zero]
  have heq : mellin fractInv s = ∫ u in Ioo (0 : ℝ) 1, (u : ℂ) ^ (s - 1) * fractInv u := by
    unfold mellin
    have hsub : Ioo (0 : ℝ) 1 ⊆ Ioi (0 : ℝ) := fun x hx => hx.1
    calc
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • fractInv t)
          = ∫ t in Ioi (0 : ℝ), Set.indicator (Ioo (0 : ℝ) 1)
              (fun u : ℝ => (u : ℂ) ^ (s - 1) * fractInv u) t := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        by_cases h : u ∈ Ioo (0 : ℝ) 1
        · rw [Set.indicator_of_mem h, smul_eq_mul]
        · rw [Set.indicator_of_notMem h]; unfold fractInv; rw [Set.indicator_of_notMem h, smul_zero]
      _ = ∫ u in Ioi (0 : ℝ) ∩ Ioo (0 : ℝ) 1, (u : ℂ) ^ (s - 1) * fractInv u :=
        setIntegral_indicator measurableSet_Ioo
      _ = ∫ u in Ioo (0 : ℝ) 1, (u : ℂ) ^ (s - 1) * fractInv u := by
        rw [Set.inter_eq_right.mpr hsub]
  rw [heq]
  have hint : IntegrableOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * fractInv u) (Ioo (0 : ℝ) 1) := by
    refine hint_rpow.mono' ?_ ?_
    · refine AEStronglyMeasurable.mul ?_ measurable_fractInv.aestronglyMeasurable
      refine ContinuousOn.aestronglyMeasurable (fun u hu => ?_) measurableSet_Ioo
      exact (Complex.continuousAt_ofReal_cpow_const u (s - 1) (Or.inr (ne_of_gt hu.1))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1, sub_re, one_re]
      calc
        u ^ (s.re - 1) * ‖fractInv u‖ ≤ u ^ (s.re - 1) * 1 :=
          mul_le_mul_of_nonneg_left (norm_fractInv_le_one u) (Real.rpow_nonneg hu.1.le _)
        _ = u ^ (s.re - 1) := mul_one _
  calc
    ‖∫ u in Ioo (0 : ℝ) 1, (u : ℂ) ^ (s - 1) * fractInv u‖
        ≤ ∫ u in Ioo (0 : ℝ) 1, ‖(u : ℂ) ^ (s - 1) * fractInv u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Ioo (0 : ℝ) 1, u ^ (s.re - 1) := by
      refine setIntegral_mono_on hint.norm hint_rpow measurableSet_Ioo fun u hu => ?_
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1, sub_re, one_re]
      calc
        u ^ (s.re - 1) * ‖fractInv u‖ ≤ u ^ (s.re - 1) * 1 :=
          mul_le_mul_of_nonneg_left (norm_fractInv_le_one u) (Real.rpow_nonneg hu.1.le _)
        _ = u ^ (s.re - 1) := mul_one _
    _ = 1 / s.re := hval

private lemma integral_Ioi_one_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s)) = 1 / (s - 1) := by
  have hint : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi (1 : ℝ)) := by
    have hr : IntegrableOn (fun t : ℝ => t ^ (-s.re)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) zero_lt_one
    refine hr.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
      have ht' : (1 : ℝ) < t := ht
      exact (Complex.continuousAt_ofReal_cpow_const t (-s)
        (Or.inr (ne_of_gt (zero_lt_one.trans ht')))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), neg_re]
  have hs1 : 1 - s ≠ 0 := fun h => by
    have := congr_arg Complex.re h; simp at this; linarith
  have hftc : ∀ R : ℝ, 1 ≤ R →
      (∫ t in (1 : ℝ)..R, (t : ℂ) ^ (-s)) = ((R : ℂ) ^ (1 - s) - 1) / (1 - s) := by
    intro R hR
    have hderiv : ∀ t ∈ uIcc (1 : ℝ) R,
        HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - s) / (1 - s)) ((t : ℂ) ^ (-s)) t := by
      intro t ht
      rw [Set.uIcc_of_le hR] at ht
      have ht0 : 0 < t := zero_lt_one.trans_le ht.1
      have hne : -s ≠ -1 := fun h => hs1 (by linear_combination h)
      have h3 := hasDerivAt_ofReal_cpow_const' (ne_of_gt ht0) hne
      simpa [show -s + 1 = 1 - s by ring] using h3
    have hcont : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (-s)) volume 1 R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hR]
      intro t ht
      exact (Complex.continuousAt_ofReal_cpow_const t (-s)
        (Or.inr (ne_of_gt (zero_lt_one.trans_le ht.1)))).continuousWithinAt
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont
    rw [h]
    simp [sub_div]
  have hlim1 := intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hint tendsto_id
  have hlim0 : Tendsto (fun R : ℝ => (R : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun R : ℝ => R ^ (1 - s.re)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - s.re))).congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
        congr 1; ring)
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hR, sub_re, one_re]
  have hlim2 : Tendsto (fun R : ℝ => ((R : ℂ) ^ (1 - s) - 1) / (1 - s)) atTop
      (𝓝 ((0 - 1) / (1 - s))) :=
    (hlim0.sub tendsto_const_nhds).div_const (1 - s)
  have heq : (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s)) = (0 - 1) / (1 - s) :=
    tendsto_nhds_unique hlim1 (hlim2.congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      exact (hftc R hR).symm))
  rw [heq]
  have hs1' : s - 1 ≠ 0 := fun h => hs1 (by linear_combination -h)
  field_simp [hs1, hs1']
  ring

private lemma riemannZeta_eq_euler_maclaurin_gt_one {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = 1 / (s - 1) + (1 - s * mellin fractInv s) := by
  have hL_eq : LSeries (fun _ : ℕ => ((1 : ℝ) : ℂ)) s = riemannZeta s := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs, LSeries]
    refine tsum_congr fun n => ?_
    unfold LSeries.term
    by_cases hn : n = 0
    · subst hn
      simp [Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs)]
    · simp [hn]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (1 : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n => ?_)
    simp [Nat.card_Icc]
  have hLS := LSeries_eq_mul_integral_of_nonneg (fun _ : ℕ => (1 : ℝ)) zero_le_one hs hO
    (fun _ => zero_le_one)
  rw [hL_eq] at hLS
  have hfloor_int :
      (∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((1 : ℝ) : ℂ)) * (t : ℂ) ^ (-(s + 1))) =
      ∫ t in Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp [Nat.card_Icc]
  rw [hfloor_int] at hLS
  have hfract_eq :
      mellin fractInv s =
        ∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    let g : ℝ → ℂ := Set.indicator (Ioi (1 : ℝ)) (fun t => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ))
    have hcomp : mellin (fun u => g u⁻¹) s = mellin g (-s) := mellin_comp_inv g s
    have hfeq : mellin fractInv s = mellin (fun u => g u⁻¹) s := by
      unfold mellin
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hu0 : 0 < u := hu
      congr 1
      unfold fractInv g
      dsimp only
      by_cases h : u ∈ Ioo (0 : ℝ) 1
      · have hinv : u⁻¹ ∈ Ioi (1 : ℝ) := (one_lt_inv₀ h.1).mpr h.2
        rw [Set.indicator_of_mem h, Set.indicator_of_mem hinv]
      · have hinv : u⁻¹ ∉ Ioi (1 : ℝ) := fun hi =>
          h ⟨hu0, (one_lt_inv₀ hu0).mp hi⟩
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem hinv]
    rw [hfeq, hcomp]
    unfold mellin g
    have hsub : Ioi (1 : ℝ) ⊆ Ioi (0 : ℝ) := fun t ht =>
      Set.mem_Ioi.mpr (zero_lt_one.trans (Set.mem_Ioi.mp ht))
    calc
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-s - 1) •
          (Ioi (1 : ℝ)).indicator (fun t => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)) t)
          = ∫ t in Ioi (0 : ℝ), (Ioi (1 : ℝ)).indicator
              (fun t => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) t := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        by_cases ht : t ∈ Ioi (1 : ℝ)
        · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul, mul_comm]
          congr 2; ring
        · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
      _ = ∫ t in Ioi (0 : ℝ) ∩ Ioi (1 : ℝ),
            ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) :=
        setIntegral_indicator measurableSet_Ioi
      _ = ∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
        rw [Set.inter_eq_right.mpr hsub]
  have hint1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi (1 : ℝ)) := by
    have hr : IntegrableOn (fun t : ℝ => t ^ (-s.re)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) zero_lt_one
    refine hr.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
      have ht' : (1 : ℝ) < t := ht
      exact (Complex.continuousAt_ofReal_cpow_const t (-s)
        (Or.inr (ne_of_gt (zero_lt_one.trans ht')))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), neg_re]
  have hint2 : IntegrableOn
      (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi (1 : ℝ)) := by
    have hr : IntegrableOn (fun t : ℝ => t ^ (-(s.re + 1))) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) zero_lt_one
    refine hr.mono' ?_ ?_
    · refine AEStronglyMeasurable.mul ?_ ?_
      · exact (Complex.continuous_ofReal.measurable.comp
          (measurable_id.sub (measurable_from_top.comp Nat.measurable_floor))).aestronglyMeasurable
      · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
        have ht' : (1 : ℝ) < t := ht
        exact (Complex.continuousAt_ofReal_cpow_const t (-(s + 1))
          (Or.inr (ne_of_gt (zero_lt_one.trans ht')))).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, neg_re, add_re, one_re,
        Complex.norm_real, Real.norm_eq_abs]
      have hlo : 0 ≤ t - (⌊t⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le ht0.le)
      have hhi : t - (⌊t⌋₊ : ℝ) < 1 := by linarith [Nat.lt_floor_add_one t]
      rw [abs_of_nonneg hlo]
      calc
        (t - (⌊t⌋₊ : ℝ)) * t ^ (-(s.re + 1)) ≤ 1 * t ^ (-(s.re + 1)) :=
          mul_le_mul_of_nonneg_right hhi.le (Real.rpow_nonneg ht0.le _)
        _ = t ^ (-(s.re + 1)) := one_mul _
  have hsub_int :
      (∫ t in Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) =
      (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s)) -
        ∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    rw [← integral_sub hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans ht))
    have hpow : (t : ℂ) ^ (-s) = (t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      conv_lhs => rw [show -s = 1 + (-(s + 1)) by ring]
      rw [cpow_add _ _ ht0, cpow_one]
    rw [hpow]
    push_cast
    ring
  rw [hsub_int, integral_Ioi_one_cpow_neg hs, ← hfract_eq] at hLS
  rw [hLS]
  have hs1 : s - 1 ≠ 0 := fun h => by
    have := congr_arg Complex.re h; simp at this; linarith
  field_simp [hs1]
  ring

private lemma riemannZeta_eq_euler_maclaurin {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = 1 / (s - 1) + (1 - s * mellin fractInv s) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let P : ℂ → ℂ := fun z => (z - 1) * (riemannZeta z - 1 / (z - 1) / Gammaℝ z) + (Gammaℝ z)⁻¹
  let Q : ℂ → ℂ := fun z => z - z * (z - 1) * mellin fractInv z
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hP_eq_ne : ∀ z : ℂ, z ≠ 1 → P z = (z - 1) * riemannZeta z := by
    intro z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    dsimp only [P]
    rw [mul_sub, div_eq_mul_inv (1 / (z - 1)), one_div, ← mul_assoc, mul_inv_cancel₀ hz1, one_mul,
      sub_add_cancel]
  have hP_diff : DifferentiableOn ℂ P U := by
    intro z hz
    by_cases h1 : z = 1
    · subst h1
      have hd1 : DifferentiableAt ℂ (fun w => riemannZeta w - 1 / (w - 1) / Gammaℝ w) 1 :=
        HurwitzZeta.differentiableAt_hurwitzZetaEven_sub_one_div 0
      have hd2 : DifferentiableAt ℂ (fun w => (Gammaℝ w)⁻¹) 1 :=
        Complex.differentiable_Gammaℝ_inv.differentiableAt
      exact (((differentiableAt_id.sub (differentiableAt_const 1)).mul hd1).add hd2).differentiableWithinAt
    · have hne : P =ᶠ[𝓝 z] fun w => (w - 1) * riemannZeta w := by
        filter_upwards [eventually_ne_nhds h1] with w hw
        exact hP_eq_ne w hw
      have hd : DifferentiableAt ℂ (fun w => (w - 1) * riemannZeta w) z :=
        (differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta h1)
      exact (hd.congr_of_eventuallyEq hne).differentiableWithinAt
  have hQ_diff : DifferentiableOn ℂ Q U := by
    intro z hz
    have hd : DifferentiableAt ℂ Q z :=
      differentiableAt_id.sub
        ((differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1))).mul
          (differentiableAt_mellin_fractInv hz))
    exact hd.differentiableWithinAt
  have hPQ_ev : P =ᶠ[𝓝 (2 : ℂ)] Q := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with z hz
    have hz1 : z ≠ 1 := fun h => by subst h; norm_num at hz
    rw [hP_eq_ne z hz1, riemannZeta_eq_euler_maclaurin_gt_one hz]
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    dsimp only [Q]
    field_simp [hz1']
    ring
  have hPQ : EqOn P Q U :=
    (hP_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
      (hQ_diff.analyticOnNhd hU_open) hU_conn (by show (0 : ℝ) < (2 : ℂ).re; norm_num) hPQ_ev
  have hEq := hPQ hs
  rw [hP_eq_ne s hs1] at hEq
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  dsimp only [Q] at hEq
  have hgoal : (s - 1) * riemannZeta s = (s - 1) * (1 / (s - 1) + (1 - s * mellin fractInv s)) := by
    rw [hEq]
    field_simp [hs1']
    ring
  exact mul_left_cancel₀ hs1' hgoal

private lemma norm_riemannZeta_div_le {δ : ℝ} (hδ : 0 < δ) {s : ℂ}
    (hre : δ ≤ s.re) (him : 1 ≤ |s.im|) :
    ‖riemannZeta s / s‖ ≤ 2 + 1 / δ := by
  have hs0 : 0 < s.re := lt_of_lt_of_le hδ hre
  have hs_ne : s ≠ 0 := fun h => by simp [h] at hs0
  have hs1 : s ≠ 1 := fun h => by subst h; simp at him; linarith
  have hsn : 1 ≤ ‖s‖ := le_trans him (Complex.abs_im_le_norm s)
  have hs1n : 1 ≤ ‖s - 1‖ := by
    have h : |(s - 1).im| ≤ ‖s - 1‖ := Complex.abs_im_le_norm (s - 1)
    rw [sub_im, one_im, sub_zero] at h
    exact le_trans him h
  rw [riemannZeta_eq_euler_maclaurin hs0 hs1, norm_div]
  have hz : ‖1 / (s - 1) + (1 - s * mellin fractInv s)‖ ≤ 2 + ‖s‖ / δ := by
    calc
      ‖1 / (s - 1) + (1 - s * mellin fractInv s)‖
          ≤ ‖1 / (s - 1)‖ + ‖1 - s * mellin fractInv s‖ := norm_add_le _ _
      _ ≤ ‖1 / (s - 1)‖ + (‖(1 : ℂ)‖ + ‖s * mellin fractInv s‖) := by
        linarith [norm_sub_le (1 : ℂ) (s * mellin fractInv s)]
      _ ≤ 1 + (1 + ‖s‖ * (1 / s.re)) := by
        have h1 : ‖1 / (s - 1)‖ ≤ 1 := by
          rw [norm_div, norm_one]; exact div_le_one_of_le₀ hs1n (norm_nonneg _)
        have h2 : ‖s * mellin fractInv s‖ ≤ ‖s‖ * (1 / s.re) := by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_mellin_fractInv_le hs0) (norm_nonneg _)
        rw [norm_one]; linarith
      _ ≤ 2 + ‖s‖ / δ := by
        have hinv : 1 / s.re ≤ 1 / δ := one_div_le_one_div_of_le hδ hre
        have hmul : ‖s‖ * (1 / s.re) ≤ ‖s‖ * (1 / δ) :=
          mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
        rw [mul_one_div (‖s‖) δ] at hmul
        linarith
  calc
    ‖1 / (s - 1) + (1 - s * mellin fractInv s)‖ / ‖s‖
        ≤ (2 + ‖s‖ / δ) / ‖s‖ := div_le_div_of_nonneg_right hz (norm_nonneg _)
    _ = 2 / ‖s‖ + 1 / δ := by
      have hsn0 : ‖s‖ ≠ 0 := by linarith
      have hδ0 : δ ≠ 0 := ne_of_gt hδ
      field_simp [hsn0, hδ0]
    _ ≤ 2 + 1 / δ := by
      have h2 : 2 / ‖s‖ ≤ 2 := div_le_self (by norm_num) hsn
      linarith

private lemma norm_riemannZeta_one_add_le {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hre : δ ≤ s.re) :
    ‖riemannZeta (1 + s)‖ ≤ ∑' n : ℕ, ((n : ℝ) ^ (1 + δ))⁻¹ := by
  have h1 : 1 < (1 + s).re := by simp; linarith
  rw [zeta_eq_tsum_one_div_nat_cpow h1]
  have hsum : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + δ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hle : ∀ n : ℕ, ‖(1 : ℂ) / (n : ℂ) ^ (1 + s)‖ ≤ ((n : ℝ) ^ (1 + δ))⁻¹ := by
    intro n
    by_cases hn : n = 0
    · subst hn
      rw [Nat.cast_zero, Complex.zero_cpow (Complex.ne_zero_of_one_lt_re h1), div_zero, norm_zero]
      exact inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
      rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        one_div, add_re, one_re]
      exact inv_anti₀ (Real.rpow_pos_of_pos hnpos _)
        (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  have hsum_c : Summable (fun n : ℕ => ‖(1 : ℂ) / (n : ℂ) ^ (1 + s)‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  exact (norm_tsum_le_tsum_norm hsum_c).trans (hsum_c.tsum_le_tsum hle hsum)

/-! ### Dirichlet Series & Mellin Inversion on `Re(s) = 3/2` -/

private lemma LSeries_aFn_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (aFn n : ℂ)) s = riemannZeta s * riemannZeta (1 + s) := by
  let f : ℕ → ℂ := fun _ => 1
  let g : ℕ → ℂ := fun n => ((n : ℂ))⁻¹
  have hf_sum : LSeriesSummable f s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun _ _ => by simp [f]) hs
  have hg_sum : LSeriesSummable g s := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => ?_) hs
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    simp only [g, norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ hn1
  have hconv : LSeries (LSeries.convolution f g) s = LSeries f s * LSeries g s :=
    LSeries_convolution' hf_sum hg_sum
  have hfg : ∀ {n : ℕ}, n ≠ 0 → (aFn n : ℂ) = LSeries.convolution f g n := by
    intro n _
    rw [LSeries.convolution_def, aFn]
    push_cast
    rw [Nat.sum_divisorsAntidiagonal' (f := fun d e => f d * g e)]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [f, g, one_mul]
  have hL_a : LSeries (fun n => (aFn n : ℂ)) s = LSeries (LSeries.convolution f g) s :=
    LSeries_congr (s := s) (fun hn => hfg hn)
  have hL_f : LSeries f s = riemannZeta s := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs, LSeries]
    refine tsum_congr fun n => ?_
    unfold LSeries.term
    by_cases hn : n = 0
    · subst hn; simp [Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs)]
    · simp [hn, f]
  have hL_g : LSeries g s = riemannZeta (1 + s) := by
    have h1 : 1 < (1 + s).re := by simp; linarith
    rw [zeta_eq_tsum_one_div_nat_cpow h1, LSeries]
    refine tsum_congr fun n => ?_
    unfold LSeries.term
    by_cases hn : n = 0
    · subst hn; simp [Complex.zero_cpow (Complex.ne_zero_of_one_lt_re h1)]
    · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      simp only [hn, ↓reduceIte, g]
      rw [cpow_add _ _ hn0, cpow_one, div_eq_mul_inv, one_div, mul_inv]
  rw [hL_a, hconv, hL_f, hL_g]

private lemma aFn_nonneg (n : ℕ) : 0 ≤ aFn n :=
  Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)

private lemma summable_aFn_rpow : Summable (fun n : ℕ => aFn n * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hs : (1 : ℝ) < ((3 / 2 : ℂ)).re := by norm_num
  have hf_sum : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) (3 / 2 : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun _ _ => by simp) hs
  have hg_sum : LSeriesSummable (fun n : ℕ => ((n : ℂ))⁻¹) (3 / 2 : ℂ) := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn => ?_) hs
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    simp only [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ hn1
  have hconv := (hf_sum.convolution hg_sum).norm
  refine hconv.congr fun n => ?_
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term, aFn]
  · have hfg : (aFn n : ℂ) = LSeries.convolution (fun _ => 1) (fun k => ((k : ℂ))⁻¹) n := by
      rw [LSeries.convolution_def, aFn]
      push_cast
      rw [Nat.sum_divisorsAntidiagonal' (f := fun d e => (1 : ℂ) * ((e : ℂ))⁻¹)]
      refine Finset.sum_congr rfl fun d _ => by simp
    rw [LSeries.term_of_ne_zero hn, ← hfg, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (aFn_nonneg n), Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    have hre : ((3 / 2 : ℂ)).re = (3 / 2 : ℝ) := by norm_num
    rw [hre, div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg n)]

private lemma W_eq_mellinInv_three_halves {v : ℝ} (hv : 0 < v) :
    W v = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ y : ℝ, (v : ℂ) ^ (-(((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) *
        (mellin wC (1 + (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) / (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
  let line : ℝ → ℂ := fun y => ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I
  have hline_cont : Continuous line :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hline_re : ∀ y : ℝ, (line y).re = (3 / 2 : ℝ) := fun y => by simp [line]
  have hline_ne : ∀ y : ℝ, line y ≠ 0 := fun y h => by
    have := congr_arg Complex.re h; rw [hline_re] at this; norm_num at this
  have hmc : MellinConvergent W ((3 / 2 : ℝ) : ℂ) := by
    refine mellinConvergent_of_exp_bound ?_ (fun u _ => norm_W_le u) (by norm_num)
    exact fun u hu => (continuousAt_W hu).continuousWithinAt
  have hvi : VerticalIntegrable (mellin W) (3 / 2 : ℝ) := by
    have hdom : Integrable (fun y : ℝ => CM / (1 + y ^ 2)) := by
      simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul CM
    refine hdom.mono' ?_ ?_
    · have hm_cont : Continuous (fun y : ℝ => mellin wC (1 + line y)) :=
        continuous_iff_continuousAt.mpr fun y =>
          ContinuousAt.comp (g := fun z => mellin wC (1 + z)) (f := line)
            (differentiableAt_mellin_wC (s := line y) (by rw [hline_re]; norm_num)).continuousAt
            hline_cont.continuousAt
      have hdiv_cont : Continuous (fun y : ℝ => mellin wC (1 + line y) / line y) :=
        hm_cont.div hline_cont hline_ne
      have heq : (fun y : ℝ => mellin W (line y)) =
          (fun y : ℝ => mellin wC (1 + line y) / line y) :=
        funext fun y => mellin_W_eq (by rw [hline_re]; norm_num)
      change AEStronglyMeasurable (fun y : ℝ => mellin W (line y)) volume
      rw [heq]
      exact hdiv_cont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y => ?_
      change ‖mellin W (line y)‖ ≤ CM / (1 + y ^ 2)
      rw [mellin_W_eq (by rw [hline_re]; norm_num), norm_div]
      have h1 : 1 ≤ ‖line y‖ := by
        have := Complex.abs_re_le_norm (line y); rw [hline_re] at this; linarith
      have hm := norm_mellin_wC_le (s := line y) (by rw [hline_re]; norm_num)
        (by rw [hline_re]; norm_num)
      have him : (line y).im = y := by simp [line]
      rw [him] at hm
      exact (div_le_self (norm_nonneg _) h1).trans hm
  have hinv := mellinInv_mellin_eq (3 / 2 : ℝ) W hv hmc hvi (continuousAt_W hv)
  rw [← hinv, mellinInv]
  simp only [one_div, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hmW : mellin W (line y) = mellin wC (1 + line y) / line y :=
    mellin_W_eq (by rw [hline_re]; norm_num)
  exact congr_arg _ hmW

private lemma sum_aFn_mul_W_eq_vertical_three_halves {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, if n = 0 then (0 : ℂ) else (aFn n : ℂ) * W ((n : ℝ) / x)) =
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ y : ℝ, (x : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) *
        (riemannZeta (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) *
          riemannZeta (1 + (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) /
          (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) *
        mellin wC (1 + (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
  let s : ℝ → ℂ := fun y => ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I
  let K : ℝ → ℂ := fun y => (x : ℂ) ^ (s y) * (mellin wC (1 + s y) / s y)
  let F : ℕ → ℝ → ℂ := fun n y =>
    if n = 0 then 0 else ((aFn n : ℂ) / (n : ℂ) ^ (s y)) * K y
  have hs_cont : Continuous s := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hs_re : ∀ y : ℝ, (s y).re = (3 / 2 : ℝ) := fun y => by simp [s]
  have hs_ne : ∀ y : ℝ, s y ≠ 0 := fun y h => by
    have := congr_arg Complex.re h; rw [hs_re] at this; norm_num at this
  have hK_cont : Continuous K := by
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hx)
    have hpow : Continuous (fun y : ℝ => (x : ℂ) ^ (s y)) :=
      continuous_iff_continuousAt.mpr fun y =>
        ContinuousAt.comp (g := fun z : ℂ => (x : ℂ) ^ z) (f := s)
          (differentiableAt_id.const_cpow (Or.inl hx0)).continuousAt hs_cont.continuousAt
    have hmw : Continuous (fun y : ℝ => mellin wC (1 + s y)) :=
      continuous_iff_continuousAt.mpr fun y =>
        ContinuousAt.comp (g := fun z : ℂ => mellin wC (1 + z)) (f := s)
          (differentiableAt_mellin_wC (s := s y) (by rw [hs_re]; norm_num)).continuousAt
          hs_cont.continuousAt
    exact hpow.mul (hmw.div hs_cont hs_ne)
  have hK_norm : ∀ y : ℝ, ‖K y‖ ≤ x ^ (3 / 2 : ℝ) * (CM / (1 + y ^ 2)) := by
    intro y
    dsimp only [K]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, norm_div]
    have hre : (s y).re = (3 / 2 : ℝ) := by simp [s]
    have him : (s y).im = y := by simp [s]
    rw [hre]
    have h1 : 1 ≤ ‖s y‖ := by
      have := Complex.abs_re_le_norm (s y); rw [hre] at this; linarith
    have hm := norm_mellin_wC_le (s := s y) (by rw [hre]; norm_num) (by rw [hre]; norm_num)
    rw [him] at hm
    exact mul_le_mul_of_nonneg_left ((div_le_self (norm_nonneg _) h1).trans hm)
      (Real.rpow_nonneg hx.le _)
  have hK_int : Integrable (fun y : ℝ => x ^ (3 / 2 : ℝ) * (CM / (1 + y ^ 2))) := by
    simpa [div_eq_mul_inv, mul_assoc] using
      (integrable_inv_one_add_sq.const_mul CM).const_mul (x ^ (3 / 2 : ℝ))
  have hF_int : ∀ n : ℕ, Integrable (F n) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [F]
    · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hFn_cont : Continuous (F n) := by
        have hcp : Continuous (fun y : ℝ => (n : ℂ) ^ (s y)) :=
          continuous_iff_continuousAt.mpr fun y =>
            ContinuousAt.comp (g := fun z : ℂ => (n : ℂ) ^ z) (f := s)
              (differentiableAt_id.const_cpow (Or.inl hn0)).continuousAt hs_cont.continuousAt
        have hne : ∀ y : ℝ, (n : ℂ) ^ (s y) ≠ 0 := fun y => by
          rw [Complex.cpow_def_of_ne_zero hn0]; exact Complex.exp_ne_zero _
        have heq : F n = fun y : ℝ => (aFn n : ℂ) / (n : ℂ) ^ (s y) * K y :=
          funext fun y => by simp [F, hn]
        rw [heq]
        exact (continuous_const.div hcp hne).mul hK_cont
      refine (hK_int.const_mul (aFn n * (n : ℝ) ^ (-(3 / 2 : ℝ)))).mono' hFn_cont.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun y => ?_
      simp only [F, hn, ↓reduceIte, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (aFn_nonneg n), Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have hre : (s y).re = (3 / 2 : ℝ) := by simp [s]
      rw [hre, div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg n)]
      exact mul_le_mul_of_nonneg_left (hK_norm y) (by positivity [aFn_nonneg n])
  have hF_sum_lint : (∑' n : ℕ, ∫⁻ y : ℝ, ‖F n y‖ₑ) ≠ ⊤ := by
    have hle : ∀ n : ℕ, (∫⁻ y : ℝ, ‖F n y‖ₑ) ≤
        ENNReal.ofReal ((aFn n * (n : ℝ) ^ (-(3 / 2 : ℝ))) *
          ∫ y : ℝ, x ^ (3 / 2 : ℝ) * (CM / (1 + y ^ 2))) := by
      intro n
      have hni := (hF_int n).norm
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int n)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← integral_const_mul]
      refine integral_mono hni (hK_int.const_mul _) fun y => ?_
      by_cases hn : n = 0
      · subst hn; simp [F, aFn]
      · simp only [F, hn, ↓reduceIte, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (aFn_nonneg n), Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        have hre : (s y).re = (3 / 2 : ℝ) := by simp [s]
        rw [hre, div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg n)]
        exact mul_le_mul_of_nonneg_left (hK_norm y) (by positivity [aFn_nonneg n])
    have hsum_r : Summable (fun n : ℕ =>
        (aFn n * (n : ℝ) ^ (-(3 / 2 : ℝ))) *
          ∫ y : ℝ, x ^ (3 / 2 : ℝ) * (CM / (1 + y ^ 2))) :=
      summable_aFn_rpow.mul_right _
    have htop : (∑' n : ℕ, ENNReal.ofReal ((aFn n * (n : ℝ) ^ (-(3 / 2 : ℝ))) *
        ∫ y : ℝ, x ^ (3 / 2 : ℝ) * (CM / (1 + y ^ 2)))) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg
        (mul_nonneg (aFn_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
        (integral_nonneg fun y => mul_nonneg (Real.rpow_nonneg hx.le _)
          (div_nonneg CM_nonneg (by positivity)))) hsum_r]
      exact ENNReal.ofReal_lt_top
    exact ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hle) htop)
  have hswap := MeasureTheory.integral_tsum (fun n => (hF_int n).aestronglyMeasurable) hF_sum_lint
  have hterm_eq : ∀ n : ℕ,
      (if n = 0 then (0 : ℂ) else (aFn n : ℂ) * W ((n : ℝ) / x)) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, F n y := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [F]
    · simp only [hn, ↓reduceIte]
      have hv : 0 < (n : ℝ) / x := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hx
      rw [W_eq_mellinInv_three_halves hv, ← mul_assoc, mul_comm (aFn n : ℂ), mul_assoc,
        ← integral_const_mul]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [F, hn, ↓reduceIte, K]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hdiv_pow' : (((n : ℝ) / x : ℝ) : ℂ) ^ (-(s y)) = (x : ℂ) ^ (s y) / (n : ℂ) ^ (s y) := by
        have hmul : (((n : ℝ) / x : ℝ) : ℂ) ^ (s y) = (n : ℂ) ^ (s y) / (x : ℂ) ^ (s y) := by
          have harg : (x : ℂ).arg ≠ Real.pi := by
            rw [Complex.arg_ofReal_of_nonneg hx.le]
            exact Real.pi_pos.ne
          rw [div_eq_mul_inv, Complex.ofReal_mul,
            Complex.mul_cpow_ofReal_nonneg hn_pos.le (inv_nonneg.mpr hx.le),
            Complex.ofReal_natCast, Complex.ofReal_inv, Complex.inv_cpow_eq_ite]
          simp [harg, div_eq_mul_inv]
        rw [cpow_neg, hmul, inv_div]
      rw [hdiv_pow']
      ring
  have htsum_y : ∀ y : ℝ, (∑' n : ℕ, F n y) =
      (x : ℂ) ^ (s y) * (riemannZeta (s y) * riemannZeta (1 + s y) / (s y)) *
        mellin wC (1 + s y) := by
    intro y
    have h1 : (∑' n : ℕ, F n y) = (∑' n : ℕ, LSeries.term (fun n => (aFn n : ℂ)) (s y) n) * K y := by
      rw [← tsum_mul_right]
      refine tsum_congr fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [F, LSeries.term]
      · simp [F, LSeries.term, hn]
    rw [h1]
    have hL : (∑' n : ℕ, LSeries.term (fun n => (aFn n : ℂ)) (s y) n) =
        riemannZeta (s y) * riemannZeta (1 + s y) :=
      LSeries_aFn_eq (by rw [hs_re]; norm_num)
    rw [hL]
    dsimp only [K]
    ring
  calc
    (∑' n : ℕ, if n = 0 then (0 : ℂ) else (aFn n : ℂ) * W ((n : ℝ) / x))
        = ∑' n : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, F n y := tsum_congr hterm_eq
    _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∑' n : ℕ, ∫ y : ℝ, F n y := tsum_mul_left
    _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, ∑' n : ℕ, F n y := by rw [hswap]
    _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ y : ℝ, (x : ℂ) ^ (s y) * (riemannZeta (s y) * riemannZeta (1 + s y) / (s y)) *
            mellin wC (1 + s y) := by
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall htsum_y)

/-! ### Rectangle Boundary Integral of `1 / (s - 1)` -/

private lemma integral_inv_add_sq_real {a b c : ℝ} (ha : 0 < a) :
    (∫ t in b..c, a / (a ^ 2 + t ^ 2)) = Real.arctan (c / a) - Real.arctan (b / a) := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hderiv : ∀ t ∈ uIcc b c,
      HasDerivAt (fun x : ℝ => Real.arctan (x / a)) (a / (a ^ 2 + t ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x / a) (1 / a) t := by
      simpa using (hasDerivAt_id t).div_const a
    have h2 := (Real.hasDerivAt_arctan (t / a)).comp t h1
    refine h2.congr_deriv ?_
    have hpos : a ^ 2 + t ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < a ^ 2 + t ^ 2).ne'
    field_simp [ha0, hpos]
  have hcont : Continuous (fun t : ℝ => a / (a ^ 2 + t ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun t => (by positivity : (0 : ℝ) < a ^ 2 + t ^ 2).ne')
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable b c)

private lemma integral_linear_div_sq_real {a b c : ℝ} (ha : 0 < a) :
    (∫ t in b..c, t / (a ^ 2 + t ^ 2)) =
      (Real.log (a ^ 2 + c ^ 2) - Real.log (a ^ 2 + b ^ 2)) / 2 := by
  have hderiv : ∀ t ∈ uIcc b c,
      HasDerivAt (fun x : ℝ => Real.log (a ^ 2 + x ^ 2) / 2) (t / (a ^ 2 + t ^ 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => a ^ 2 + x ^ 2) (2 * t) t := by
      have := (hasDerivAt_const t (a ^ 2)).add (hasDerivAt_pow 2 t)
      refine this.congr_deriv ?_; ring
    have hpos : a ^ 2 + t ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < a ^ 2 + t ^ 2).ne'
    have h2 := (h1.log hpos).div_const 2
    refine h2.congr_deriv ?_
    field_simp [hpos]
  have hcont : Continuous (fun t : ℝ => t / (a ^ 2 + t ^ 2)) :=
    continuous_id.div (continuous_const.add (continuous_id.pow 2))
      (fun t => (by positivity : (0 : ℝ) < a ^ 2 + t ^ 2).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable b c)]
  ring

private lemma inv_ofReal_add_mul_I {a b : ℝ} (hpos : 0 < a ^ 2 + b ^ 2) :
    ((a : ℂ) + (b : ℂ) * I)⁻¹ =
      ((a / (a ^ 2 + b ^ 2) : ℝ) : ℂ) - ((b / (a ^ 2 + b ^ 2) : ℝ) : ℂ) * I := by
  have hne : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos.ne'
  refine inv_eq_of_mul_eq_one_right ?_
  push_cast
  have hI2 : I ^ 2 = -1 := I_sq
  field_simp [hne]
  linear_combination (-(b : ℂ) ^ 2) * hI2

private lemma integral_boundary_rect_inv_sub_one {δ T : ℝ} (hδ : δ < 1) (hT : 0 < T) :
    (∫ x : ℝ in δ..(3 / 2 : ℝ), ((x : ℂ) + (-T : ℝ) * I - 1)⁻¹) -
      (∫ x : ℝ in δ..(3 / 2 : ℝ), ((x : ℂ) + (T : ℝ) * I - 1)⁻¹) +
      I * (∫ y : ℝ in (-T)..T, (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I - 1)⁻¹) -
      I * (∫ y : ℝ in (-T)..T, ((δ : ℂ) + (y : ℂ) * I - 1)⁻¹) =
    (2 * Real.pi : ℂ) * I := by
  have h1mδ : 0 < 1 - δ := by linarith
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hbot : (∫ x : ℝ in δ..(3 / 2 : ℝ), ((x : ℂ) + (-T : ℝ) * I - 1)⁻¹) =
      (((Real.log (T ^ 2 + (1 / 2 : ℝ) ^ 2) - Real.log (T ^ 2 + (δ - 1) ^ 2)) / 2 : ℝ) : ℂ) +
      (((Real.arctan ((1 / 2 : ℝ) / T) - Real.arctan ((δ - 1) / T) : ℝ) : ℂ)) * I := by
    have hrew : ∀ x : ℝ, ((x : ℂ) + (-T : ℝ) * I - 1)⁻¹ =
        (((x - 1) / (T ^ 2 + (x - 1) ^ 2) : ℝ) : ℂ) +
        ((T / (T ^ 2 + (x - 1) ^ 2) : ℝ) : ℂ) * I := by
      intro x
      have heq1 : ((x : ℂ) + (-T : ℝ) * I - 1) = (((x - 1 : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * I) := by
        push_cast; ring
      rw [heq1, inv_ofReal_add_mul_I (a := x - 1) (b := -T) (by nlinarith [sq_nonneg (x - 1)])]
      have hcomm : (x - 1) ^ 2 + (-T) ^ 2 = T ^ 2 + (x - 1) ^ 2 := by ring
      rw [hcomm, neg_div, Complex.ofReal_neg, neg_mul, sub_neg_eq_add]
    have heq : (∫ x : ℝ in δ..(3 / 2 : ℝ), ((x : ℂ) + (-T : ℝ) * I - 1)⁻¹) =
        (∫ x : ℝ in δ..(3 / 2 : ℝ), (((x - 1) / (T ^ 2 + (x - 1) ^ 2) : ℝ) : ℂ)) +
        (∫ x : ℝ in δ..(3 / 2 : ℝ), ((T / (T ^ 2 + (x - 1) ^ 2) : ℝ) : ℂ)) * I := by
      have h1 : IntervalIntegrable (fun x : ℝ => (((x - 1) / (T ^ 2 + (x - 1) ^ 2) : ℝ) : ℂ))
          volume δ (3 / 2) :=
        (Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).div
          (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
          (fun x => (by positivity : (0 : ℝ) < T ^ 2 + (x - 1) ^ 2).ne'))).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun x : ℝ => ((T / (T ^ 2 + (x - 1) ^ 2) : ℝ) : ℂ) * I)
          volume δ (3 / 2) :=
        ((Complex.continuous_ofReal.comp (continuous_const.div
          (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
          (fun x => (by positivity : (0 : ℝ) < T ^ 2 + (x - 1) ^ 2).ne'))).mul
          continuous_const).intervalIntegrable _ _
      rw [intervalIntegral.integral_congr fun x _ => hrew x,
        intervalIntegral.integral_add h1 h2, intervalIntegral.integral_mul_const]
    rw [heq, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    have hs1 := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => u / (T ^ 2 + u ^ 2)) (1 : ℝ) (a := δ) (b := 3 / 2)
    have hs2 := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => T / (T ^ 2 + u ^ 2)) (1 : ℝ) (a := δ) (b := 3 / 2)
    rw [hs1, hs2, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
      integral_linear_div_sq_real hT, integral_inv_add_sq_real hT]
  have htop : (∫ x : ℝ in δ..(3 / 2 : ℝ), ((x : ℂ) + (T : ℝ) * I - 1)⁻¹) =
      (((Real.log (T ^ 2 + (1 / 2 : ℝ) ^ 2) - Real.log (T ^ 2 + (δ - 1) ^ 2)) / 2 : ℝ) : ℂ) -
      (((Real.arctan ((1 / 2 : ℝ) / T) - Real.arctan ((δ - 1) / T) : ℝ) : ℂ)) * I := by
    have hrew : ∀ x : ℝ, ((x : ℂ) + (T : ℝ) * I - 1)⁻¹ =
        (((x - 1) / (T ^ 2 + (x - 1) ^ 2) : ℝ) : ℂ) -
        ((T / (T ^ 2 + (x - 1) ^ 2) : ℝ) : ℂ) * I := by
      intro x
      have heq1 : ((x : ℂ) + (T : ℝ) * I - 1) = (((x - 1 : ℝ) : ℂ) + (T : ℂ) * I) := by
        push_cast; ring
      rw [heq1, inv_ofReal_add_mul_I (a := x - 1) (b := T) (by positivity)]
      have hcomm : (x - 1) ^ 2 + T ^ 2 = T ^ 2 + (x - 1) ^ 2 := by ring
      rw [hcomm]
    have heq : (∫ x : ℝ in δ..(3 / 2 : ℝ), ((x : ℂ) + (T : ℝ) * I - 1)⁻¹) =
        (∫ x : ℝ in δ..(3 / 2 : ℝ), (((x - 1) / (T ^ 2 + (x - 1) ^ 2) : ℝ) : ℂ)) -
        (∫ x : ℝ in δ..(3 / 2 : ℝ), ((T / (T ^ 2 + (x - 1) ^ 2) : ℝ) : ℂ)) * I := by
      have h1 : IntervalIntegrable (fun x : ℝ => (((x - 1) / (T ^ 2 + (x - 1) ^ 2) : ℝ) : ℂ))
          volume δ (3 / 2) :=
        (Complex.continuous_ofReal.comp ((continuous_id.sub continuous_const).div
          (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
          (fun x => (by positivity : (0 : ℝ) < T ^ 2 + (x - 1) ^ 2).ne'))).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun x : ℝ => ((T / (T ^ 2 + (x - 1) ^ 2) : ℝ) : ℂ) * I)
          volume δ (3 / 2) :=
        ((Complex.continuous_ofReal.comp (continuous_const.div
          (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
          (fun x => (by positivity : (0 : ℝ) < T ^ 2 + (x - 1) ^ 2).ne'))).mul
          continuous_const).intervalIntegrable _ _
      rw [intervalIntegral.integral_congr fun x _ => hrew x,
        intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_mul_const]
    rw [heq, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    have hs1 := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => u / (T ^ 2 + u ^ 2)) (1 : ℝ) (a := δ) (b := 3 / 2)
    have hs2 := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => T / (T ^ 2 + u ^ 2)) (1 : ℝ) (a := δ) (b := 3 / 2)
    rw [hs1, hs2, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
      integral_linear_div_sq_real hT, integral_inv_add_sq_real hT]
  have hright : (∫ y : ℝ in (-T)..T, (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I - 1)⁻¹) =
      (((2 * Real.arctan (T / (1 / 2 : ℝ)) : ℝ) : ℂ)) := by
    have hrew : ∀ y : ℝ, (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I - 1)⁻¹ =
        (((1 / 2 : ℝ) / ((1 / 2 : ℝ) ^ 2 + y ^ 2) : ℝ) : ℂ) -
        ((y / ((1 / 2 : ℝ) ^ 2 + y ^ 2) : ℝ) : ℂ) * I := by
      intro y
      have heq1 : (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I - 1) =
          (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) := by push_cast; ring
      rw [heq1, inv_ofReal_add_mul_I (a := 1 / 2) (b := y) (by positivity)]
    have h1 : IntervalIntegrable (fun y : ℝ => (((1 / 2 : ℝ) / ((1 / 2 : ℝ) ^ 2 + y ^ 2) : ℝ) : ℂ))
        volume (-T) T :=
      (Complex.continuous_ofReal.comp (continuous_const.div
        (continuous_const.add (continuous_id.pow 2))
        (fun y => (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ 2 + y ^ 2).ne'))).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun y : ℝ => ((y / ((1 / 2 : ℝ) ^ 2 + y ^ 2) : ℝ) : ℂ) * I)
        volume (-T) T :=
      ((Complex.continuous_ofReal.comp (continuous_id.div
        (continuous_const.add (continuous_id.pow 2))
        (fun y => (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ 2 + y ^ 2).ne'))).mul
        continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr fun y _ => hrew y,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      integral_inv_add_sq_real hhalf, integral_linear_div_sq_real hhalf]
    simp [Real.arctan_neg]
    ring
  have hleft : (∫ y : ℝ in (-T)..T, ((δ : ℂ) + (y : ℂ) * I - 1)⁻¹) =
      -(((2 * Real.arctan (T / (1 - δ)) : ℝ) : ℂ)) := by
    have hrew : ∀ y : ℝ, ((δ : ℂ) + (y : ℂ) * I - 1)⁻¹ =
        -((((1 - δ) / ((1 - δ) ^ 2 + y ^ 2) : ℝ) : ℂ)) -
        ((y / ((1 - δ) ^ 2 + y ^ 2) : ℝ) : ℂ) * I := by
      intro y
      have heq1 : ((δ : ℂ) + (y : ℂ) * I - 1) = (((-(1 - δ) : ℝ) : ℂ) + (y : ℂ) * I) := by
        push_cast; ring
      rw [heq1, inv_ofReal_add_mul_I (a := -(1 - δ)) (b := y) (by nlinarith [sq_nonneg y])]
      have hsq : (-(1 - δ)) ^ 2 + y ^ 2 = (1 - δ) ^ 2 + y ^ 2 := by ring
      rw [hsq, neg_div, Complex.ofReal_neg]
    have h1 : IntervalIntegrable (fun y : ℝ => -((((1 - δ) / ((1 - δ) ^ 2 + y ^ 2) : ℝ) : ℂ)))
        volume (-T) T :=
      (Complex.continuous_ofReal.comp (continuous_const.div
        (continuous_const.add (continuous_id.pow 2))
        (fun y => (by positivity : (0 : ℝ) < (1 - δ) ^ 2 + y ^ 2).ne'))).neg.intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun y : ℝ => ((y / ((1 - δ) ^ 2 + y ^ 2) : ℝ) : ℂ) * I)
        volume (-T) T :=
      ((Complex.continuous_ofReal.comp (continuous_id.div
        (continuous_const.add (continuous_id.pow 2))
        (fun y => (by positivity : (0 : ℝ) < (1 - δ) ^ 2 + y ^ 2).ne'))).mul
        continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr fun y _ => hrew y,
      intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_neg,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, integral_inv_add_sq_real h1mδ,
      integral_linear_div_sq_real h1mδ]
    rw [neg_div, Real.arctan_neg, neg_sq, sub_self, zero_div, Complex.ofReal_zero, zero_mul, sub_zero]
    push_cast
    ring
  rw [hbot, htop, hright, hleft]
  have ha1 : Real.arctan ((1 / 2 : ℝ) / T) + Real.arctan (T / (1 / 2 : ℝ)) = Real.pi / 2 := by
    have hinv : Real.arctan ((T / (1 / 2 : ℝ))⁻¹) = Real.pi / 2 - Real.arctan (T / (1 / 2 : ℝ)) :=
      Real.arctan_inv_of_pos (div_pos hT hhalf)
    rw [inv_div] at hinv
    linarith
  have ha2 : Real.arctan ((1 - δ) / T) + Real.arctan (T / (1 - δ)) = Real.pi / 2 := by
    have hinv : Real.arctan ((T / (1 - δ))⁻¹) = Real.pi / 2 - Real.arctan (T / (1 - δ)) :=
      Real.arctan_inv_of_pos (div_pos hT h1mδ)
    rw [inv_div] at hinv
    linarith
  have hneg : Real.arctan ((δ - 1) / T) = -Real.arctan ((1 - δ) / T) := by
    rw [show (δ - 1) / T = -((1 - δ) / T) by ring, Real.arctan_neg]
  rw [hneg]
  have hreal_sum :
      2 * (Real.arctan ((1 / 2 : ℝ) / T) - -Real.arctan ((1 - δ) / T)) +
      2 * Real.arctan (T / (1 / 2 : ℝ)) + 2 * Real.arctan (T / (1 - δ)) = 2 * Real.pi := by
    linarith
  have hC : ((2 * (Real.arctan ((1 / 2 : ℝ) / T) - -Real.arctan ((1 - δ) / T)) +
      2 * Real.arctan (T / (1 / 2 : ℝ)) + 2 * Real.arctan (T / (1 - δ)) : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) := by exact_mod_cast hreal_sum
  push_cast at hC ⊢
  linear_combination hC * I

/-! ### Contour Shift & Main Theorem -/

private lemma contour_shift_identity {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ y : ℝ, (x : ℂ) ^ ((δ : ℂ) + (y : ℂ) * I) *
        (riemannZeta ((δ : ℂ) + (y : ℂ) * I) * riemannZeta (1 + ((δ : ℂ) + (y : ℂ) * I)) /
          ((δ : ℂ) + (y : ℂ) * I)) * mellin wC (1 + ((δ : ℂ) + (y : ℂ) * I))) =
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ y : ℝ, (x : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) *
        (riemannZeta (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I) *
          riemannZeta (1 + (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) /
          (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) *
        mellin wC (1 + (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) -
    (x : ℂ) * riemannZeta 2 * mellin wC 2 := by
  let g : ℂ → ℂ := fun s => (x : ℂ) ^ s * (riemannZeta (1 + s) / s) * mellin wC (1 + s)
  let F : ℂ → ℂ := fun s => riemannZeta s * g s
  let H : ℂ → ℂ := fun s => (1 - s * mellin fractInv s) * g s + dslope g 1 s
  have hU_open : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hx)
  have hg_diff : DifferentiableOn ℂ g {s : ℂ | 0 < s.re} := by
    intro s hs
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs
    have h1s : 1 + s ≠ 1 := fun h => hs0 (by linear_combination h)
    have hd1 : DifferentiableAt ℂ (fun z => (x : ℂ) ^ z) s :=
      differentiableAt_id.const_cpow (Or.inl hx0)
    have hd2 : DifferentiableAt ℂ (fun z => riemannZeta (1 + z)) s :=
      (differentiableAt_riemannZeta h1s).comp s ((differentiableAt_const 1).add differentiableAt_id)
    have hd3 : DifferentiableAt ℂ (fun z => riemannZeta (1 + z) / z) s :=
      hd2.div differentiableAt_id hs0
    have hd4 : DifferentiableAt ℂ (fun z => mellin wC (1 + z)) s := differentiableAt_mellin_wC hs
    exact ((hd1.mul hd3).mul hd4).differentiableWithinAt
  have hH_diff : DifferentiableOn ℂ H {s : ℂ | 0 < s.re} := by
    have hd_slope : DifferentiableOn ℂ (dslope g 1) {s : ℂ | 0 < s.re} :=
      (Complex.differentiableOn_dslope (hU_open.mem_nhds (by norm_num))).mpr hg_diff
    intro s hs
    have hd1 : DifferentiableAt ℂ (fun z => 1 - z * mellin fractInv z) s :=
      (differentiableAt_const 1).sub (differentiableAt_id.mul (differentiableAt_mellin_fractInv hs))
    exact ((hd1.differentiableWithinAt.mul (hg_diff s hs)).add (hd_slope s hs))
  have hH_eq : ∀ s : ℂ, 0 < s.re → s ≠ 1 → H s = F s - g 1 * (s - 1)⁻¹ := by
    intro s hs hs1
    dsimp only [H, F]
    rw [dslope_of_ne _ hs1, slope_def_field, riemannZeta_eq_euler_maclaurin hs hs1]
    ring
  have hg1 : g 1 = (x : ℂ) * riemannZeta 2 * mellin wC 2 := by
    dsimp only [g]
    norm_num
  have hF_eq : ∀ s : ℂ, F s = (x : ℂ) ^ s * (riemannZeta s * riemannZeta (1 + s) / s) * mellin wC (1 + s) := by
    intro s; dsimp only [F, g]; ring
  set Z1 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (1 + δ))⁻¹
  have hZ1_nonneg : 0 ≤ Z1 := tsum_nonneg fun n => inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  set Xm : ℝ := max (x ^ δ) (x ^ (3 / 2 : ℝ))
  have hXm_nonneg : 0 ≤ Xm := le_trans (Real.rpow_nonneg hx.le δ) (le_max_left _ _)
  have hF_bound : ∀ s : ℂ, δ ≤ s.re → s.re ≤ 3 / 2 → 1 ≤ |s.im| →
      ‖F s‖ ≤ (Xm * (2 + 1 / δ) * Z1 * CM) / (1 + s.im ^ 2) := by
    intro s hre1 hre2 him
    rw [hF_eq]
    have hx_le : ‖(x : ℂ) ^ s‖ ≤ Xm := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
      by_cases hx1 : 1 ≤ x
      · exact (Real.rpow_le_rpow_of_exponent_le hx1 hre2).trans (le_max_right _ _)
      · push Not at hx1
        exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le hre1).trans (le_max_left _ _)
    have hz0 : ‖riemannZeta s / s‖ ≤ 2 + 1 / δ := norm_riemannZeta_div_le hδ hre1 him
    have hz1 : ‖riemannZeta (1 + s)‖ ≤ Z1 := norm_riemannZeta_one_add_le hδ hre1
    have hmw : ‖mellin wC (1 + s)‖ ≤ CM / (1 + s.im ^ 2) :=
      norm_mellin_wC_le (lt_of_lt_of_le hδ hre1) (by linarith)
    have hrew : (x : ℂ) ^ s * (riemannZeta s * riemannZeta (1 + s) / s) * mellin wC (1 + s) =
        (x : ℂ) ^ s * (riemannZeta s / s) * riemannZeta (1 + s) * mellin wC (1 + s) := by ring
    rw [hrew, norm_mul, norm_mul, norm_mul]
    have h1 : ‖(x : ℂ) ^ s‖ * ‖riemannZeta s / s‖ ≤ Xm * (2 + 1 / δ) :=
      mul_le_mul hx_le hz0 (norm_nonneg _) hXm_nonneg
    have h2 : ‖(x : ℂ) ^ s‖ * ‖riemannZeta s / s‖ * ‖riemannZeta (1 + s)‖ ≤
        Xm * (2 + 1 / δ) * Z1 :=
      mul_le_mul h1 hz1 (norm_nonneg _) (mul_nonneg hXm_nonneg (by positivity))
    have h3 := mul_le_mul h2 hmw (norm_nonneg _) (mul_nonneg (mul_nonneg hXm_nonneg (by positivity)) hZ1_nonneg)
    simpa [mul_div_assoc] using h3
  have hF_vert_int : ∀ σ : ℝ, δ ≤ σ → σ ≤ 3 / 2 → σ ≠ 1 →
      Integrable (fun y : ℝ => F ((σ : ℂ) + (y : ℂ) * I)) := by
    intro σ hσ1 hσ2 hσne
    have hcont : Continuous (fun y : ℝ => F ((σ : ℂ) + (y : ℂ) * I)) := by
      have hline : Continuous (fun y : ℝ => (σ : ℂ) + (y : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      refine continuous_iff_continuousAt.mpr fun y => ?_
      have hs : 0 < ((σ : ℂ) + (y : ℂ) * I).re := by simp; linarith
      have hs1 : (σ : ℂ) + (y : ℂ) * I ≠ 1 := fun h => by
        have := congr_arg Complex.re h; simp at this; exact hσne this
      have hdF : DifferentiableAt ℂ F ((σ : ℂ) + (y : ℂ) * I) :=
        (differentiableAt_riemannZeta hs1).mul ((hg_diff _ hs).differentiableAt (hU_open.mem_nhds hs))
      exact ContinuousAt.comp (g := F) (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * I)
        hdF.continuousAt hline.continuousAt
    -- Bound on compact [-1, 1] by some M0, and outside by C / (1 + y^2)
    obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    set B : ℝ := max (2 * max M0 0) (Xm * (2 + 1 / δ) * Z1 * CM)
    have hdom : Integrable (fun y : ℝ => B / (1 + y ^ 2)) := by
      simpa [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul B
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : 1 ≤ |y|
    · have hb := hF_bound ((σ : ℂ) + (y : ℂ) * I) (by simp [hσ1]) (by simp [hσ2]) (by simpa using hy)
      simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one, zero_add, add_zero] at hb
      exact hb.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    · push Not at hy
      have hyIcc : y ∈ Icc (-1 : ℝ) 1 := abs_le.mp hy.le
      have h1 : ‖F ((σ : ℂ) + (y : ℂ) * I)‖ ≤ max M0 0 := (hM0 y hyIcc).trans (le_max_left _ _)
      have hy2 : 1 + y ^ 2 ≤ 2 := by nlinarith [hyIcc.1, hyIcc.2]
      have h2 : max M0 0 ≤ (2 * max M0 0) / (1 + y ^ 2) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + y ^ 2)]
        nlinarith [le_max_right M0 0]
      exact (h1.trans h2).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  have hrect_eq : ∀ T : ℝ, 1 ≤ T →
      (∫ x : ℝ in δ..(3 / 2 : ℝ), F ((x : ℂ) + (-T : ℝ) * I)) -
      (∫ x : ℝ in δ..(3 / 2 : ℝ), F ((x : ℂ) + (T : ℝ) * I)) +
      I * (∫ y : ℝ in (-T)..T, F (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) -
      I * (∫ y : ℝ in (-T)..T, F ((δ : ℂ) + (y : ℂ) * I)) =
      (2 * Real.pi : ℂ) * I * g 1 := by
    intro T hT
    have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT
    have hδ1 : δ < 1 := by linarith
    have hδ32 : δ ≤ 3 / 2 := by linarith
    let z0 : ℂ := (δ : ℂ) + (-T : ℝ) * I
    let w0 : ℂ := ((3 / 2 : ℝ) : ℂ) + (T : ℝ) * I
    have hsub : (uIcc z0.re w0.re ×ℂ uIcc z0.im w0.im) ⊆ {s : ℂ | 0 < s.re} := by
      intro s hs
      have hre : s.re ∈ uIcc δ (3 / 2) := by simpa [z0, w0] using hs.1
      rw [Set.uIcc_of_le hδ32] at hre
      exact lt_of_lt_of_le hδ hre.1
    have hH0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H z0 w0
      (hH_diff.mono hsub)
    simp only [z0, w0, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero, add_im, mul_im, zero_add, smul_eq_mul] at hH0
    have hF_bot : IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (-T : ℝ) * I)) volume δ (3 / 2) := by
      refine ContinuousOn.intervalIntegrable fun x hx => ?_
      rw [Set.uIcc_of_le hδ32] at hx
      have hs : 0 < ((x : ℂ) + (-T : ℝ) * I).re := by simp; linarith [hx.1]
      have hs1 : (x : ℂ) + (-T : ℝ) * I ≠ 1 := fun h => by
        have := congr_arg Complex.im h; simp at this; linarith
      have hdF : DifferentiableAt ℂ F ((x : ℂ) + (-T : ℝ) * I) :=
        (differentiableAt_riemannZeta hs1).mul ((hg_diff _ hs).differentiableAt (hU_open.mem_nhds hs))
      exact (ContinuousAt.comp (g := F) (f := fun t : ℝ => (t : ℂ) + (-T : ℝ) * I)
        hdF.continuousAt (Complex.continuous_ofReal.add continuous_const).continuousAt).continuousWithinAt
    have hF_top : IntervalIntegrable (fun x : ℝ => F ((x : ℂ) + (T : ℝ) * I)) volume δ (3 / 2) := by
      refine ContinuousOn.intervalIntegrable fun x hx => ?_
      rw [Set.uIcc_of_le hδ32] at hx
      have hs : 0 < ((x : ℂ) + (T : ℝ) * I).re := by simp; linarith [hx.1]
      have hs1 : (x : ℂ) + (T : ℝ) * I ≠ 1 := fun h => by
        have := congr_arg Complex.im h; simp at this; linarith
      have hdF : DifferentiableAt ℂ F ((x : ℂ) + (T : ℝ) * I) :=
        (differentiableAt_riemannZeta hs1).mul ((hg_diff _ hs).differentiableAt (hU_open.mem_nhds hs))
      exact (ContinuousAt.comp (g := F) (f := fun t : ℝ => (t : ℂ) + (T : ℝ) * I)
        hdF.continuousAt (Complex.continuous_ofReal.add continuous_const).continuousAt).continuousWithinAt
    have hF_right : IntervalIntegrable (fun y : ℝ => F (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I))
        volume (-T) T :=
      (hF_vert_int (3 / 2) hδ32 le_rfl (by norm_num)).intervalIntegrable
    have hF_left : IntervalIntegrable (fun y : ℝ => F ((δ : ℂ) + (y : ℂ) * I)) volume (-T) T :=
      (hF_vert_int δ le_rfl hδ32 (ne_of_lt hδ1)).intervalIntegrable
    have hP_bot : IntervalIntegrable (fun x : ℝ => g 1 * ((x : ℂ) + (-T : ℝ) * I - 1)⁻¹)
        volume δ (3 / 2) := by
      refine (Continuous.intervalIntegrable ?_ _ _)
      refine continuous_const.mul (Continuous.inv₀
        ((Complex.continuous_ofReal.add continuous_const).sub continuous_const) fun x h => ?_)
      have := congr_arg Complex.im h; simp at this; linarith
    have hP_top : IntervalIntegrable (fun x : ℝ => g 1 * ((x : ℂ) + (T : ℝ) * I - 1)⁻¹)
        volume δ (3 / 2) := by
      refine (Continuous.intervalIntegrable ?_ _ _)
      refine continuous_const.mul (Continuous.inv₀
        ((Complex.continuous_ofReal.add continuous_const).sub continuous_const) fun x h => ?_)
      have := congr_arg Complex.im h; simp at this; linarith
    have hP_right : IntervalIntegrable (fun y : ℝ => g 1 * (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I - 1)⁻¹)
        volume (-T) T := by
      refine (Continuous.intervalIntegrable ?_ _ _)
      refine continuous_const.mul (Continuous.inv₀
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
        fun y h => ?_)
      have := congr_arg Complex.re h; norm_num at this
    have hP_left : IntervalIntegrable (fun y : ℝ => g 1 * ((δ : ℂ) + (y : ℂ) * I - 1)⁻¹)
        volume (-T) T := by
      refine (Continuous.intervalIntegrable ?_ _ _)
      refine continuous_const.mul (Continuous.inv₀
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)
        fun y h => ?_)
      have := congr_arg Complex.re h; simp at this; linarith
    have hbot_eq : (∫ x : ℝ in δ..(3 / 2 : ℝ), H ((x : ℂ) + (-T : ℝ) * I)) =
        (∫ x : ℝ in δ..(3 / 2 : ℝ), F ((x : ℂ) + (-T : ℝ) * I)) -
        g 1 * (∫ x : ℝ in δ..(3 / 2 : ℝ), ((x : ℂ) + (-T : ℝ) * I - 1)⁻¹) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hF_bot hP_bot]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hδ32] at hx
      exact hH_eq _ (by simp; linarith [hx.1]) (fun h => by
        have := congr_arg Complex.im h; simp at this; linarith)
    have htop_eq : (∫ x : ℝ in δ..(3 / 2 : ℝ), H ((x : ℂ) + (T : ℝ) * I)) =
        (∫ x : ℝ in δ..(3 / 2 : ℝ), F ((x : ℂ) + (T : ℝ) * I)) -
        g 1 * (∫ x : ℝ in δ..(3 / 2 : ℝ), ((x : ℂ) + (T : ℝ) * I - 1)⁻¹) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hF_top hP_top]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hδ32] at hx
      exact hH_eq _ (by simp; linarith [hx.1]) (fun h => by
        have := congr_arg Complex.im h; simp at this; linarith)
    have hright_eq : (∫ y : ℝ in (-T)..T, H (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) =
        (∫ y : ℝ in (-T)..T, F (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) -
        g 1 * (∫ y : ℝ in (-T)..T, (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I - 1)⁻¹) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hF_right hP_right]
      refine intervalIntegral.integral_congr fun y _ => ?_
      exact hH_eq _ (by simp) (fun h => by have := congr_arg Complex.re h; norm_num at this)
    have hleft_eq : (∫ y : ℝ in (-T)..T, H ((δ : ℂ) + (y : ℂ) * I)) =
        (∫ y : ℝ in (-T)..T, F ((δ : ℂ) + (y : ℂ) * I)) -
        g 1 * (∫ y : ℝ in (-T)..T, ((δ : ℂ) + (y : ℂ) * I - 1)⁻¹) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hF_left hP_left]
      refine intervalIntegral.integral_congr fun y _ => ?_
      exact hH_eq _ (by simp [hδ]) (fun h => by have := congr_arg Complex.re h; simp at this; linarith)
    rw [hbot_eq, htop_eq, hright_eq, hleft_eq] at hH0
    have hres := integral_boundary_rect_inv_sub_one hδ1 hT0
    linear_combination hH0 + g 1 * hres
  have hhor_top : Tendsto (fun T : ℝ => ∫ x : ℝ in δ..(3 / 2 : ℝ), F ((x : ℂ) + (T : ℝ) * I))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun T : ℝ => (Xm * (2 + 1 / δ) * Z1 * CM) / (1 + T ^ 2) * |3 / 2 - δ|)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun T : ℝ => (1 + T ^ 2)⁻¹) atTop (𝓝 0) := by
        refine tendsto_inv_atTop_zero.comp ?_
        exact tendsto_atTop_add_const_left atTop (1 : ℝ) (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      simpa [div_eq_mul_inv, mul_assoc] using
        (h0.const_mul (Xm * (2 + 1 / δ) * Z1 * CM)).mul_const |3 / 2 - δ|
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [Set.uIoc_of_le (by linarith : δ ≤ 3 / 2)] at hx
    have hb := hF_bound ((x : ℂ) + (T : ℝ) * I) (by simp [hx.1.le]) (by simp [hx.2])
      (by simp; rw [abs_of_nonneg (by linarith)]; exact hT)
    simpa using hb
  have hhor_bot : Tendsto (fun T : ℝ => ∫ x : ℝ in δ..(3 / 2 : ℝ), F ((x : ℂ) + (-T : ℝ) * I))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun T : ℝ => (Xm * (2 + 1 / δ) * Z1 * CM) / (1 + T ^ 2) * |3 / 2 - δ|)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun T : ℝ => (1 + T ^ 2)⁻¹) atTop (𝓝 0) := by
        refine tendsto_inv_atTop_zero.comp ?_
        exact tendsto_atTop_add_const_left atTop (1 : ℝ) (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      simpa [div_eq_mul_inv, mul_assoc] using
        (h0.const_mul (Xm * (2 + 1 / δ) * Z1 * CM)).mul_const |3 / 2 - δ|
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [Set.uIoc_of_le (by linarith : δ ≤ 3 / 2)] at hx
    have hb := hF_bound ((x : ℂ) + (-T : ℝ) * I) (by simp [hx.1.le]) (by simp [hx.2])
      (by simp; rw [abs_of_nonneg (by linarith)]; exact hT)
    simpa using hb
  have hv_right : Tendsto (fun T : ℝ => ∫ y : ℝ in (-T)..T, F (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (∫ y : ℝ, F (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral (hF_vert_int (3 / 2) (by linarith) le_rfl (by norm_num))
      tendsto_neg_atTop_atBot tendsto_id
  have hv_left : Tendsto (fun T : ℝ => ∫ y : ℝ in (-T)..T, F ((δ : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (∫ y : ℝ, F ((δ : ℂ) + (y : ℂ) * I))) :=
    intervalIntegral_tendsto_integral (hF_vert_int δ le_rfl (by linarith) (by linarith))
      tendsto_neg_atTop_atBot tendsto_id
  have hlim_all := ((hhor_bot.sub hhor_top).add (hv_right.const_mul I)).sub (hv_left.const_mul I)
  have hlim_const : Tendsto
      (fun T : ℝ =>
        (∫ x : ℝ in δ..(3 / 2 : ℝ), F ((x : ℂ) + (-T : ℝ) * I)) -
        (∫ x : ℝ in δ..(3 / 2 : ℝ), F ((x : ℂ) + (T : ℝ) * I)) +
        I * (∫ y : ℝ in (-T)..T, F (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in (-T)..T, F ((δ : ℂ) + (y : ℂ) * I)))
      atTop (𝓝 ((2 * Real.pi : ℂ) * I * g 1)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      exact (hrect_eq T hT).symm)
  have hfinal := tendsto_nhds_unique hlim_all hlim_const
  rw [sub_self, zero_add] at hfinal
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero
  have h2piI : ((2 * Real.pi : ℝ) : ℂ) * I ≠ 0 := mul_ne_zero h2pi I_ne_zero
  have hcast : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast] at hfinal
  have hmul : (((2 * Real.pi : ℝ) : ℂ) * I) *
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y : ℝ, F ((δ : ℂ) + (y : ℂ) * I))) =
      (((2 * Real.pi : ℝ) : ℂ) * I) *
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y : ℝ, F (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) - g 1) := by
    calc
      (((2 * Real.pi : ℝ) : ℂ) * I) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y : ℝ, F ((δ : ℂ) + (y : ℂ) * I)))
          = I * ((((2 * Real.pi : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹) *
              (∫ y : ℝ, F ((δ : ℂ) + (y : ℂ) * I))) := by ring
      _ = I * (∫ y : ℝ, F ((δ : ℂ) + (y : ℂ) * I)) := by rw [mul_inv_cancel₀ h2pi, one_mul]
      _ = I * (∫ y : ℝ, F (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) -
          ((2 * Real.pi : ℝ) : ℂ) * I * g 1 := by linear_combination -hfinal
      _ = I * ((((2 * Real.pi : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)⁻¹) *
              (∫ y : ℝ, F (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) -
          ((2 * Real.pi : ℝ) : ℂ) * I * g 1 := by rw [mul_inv_cancel₀ h2pi, one_mul]
      _ = (((2 * Real.pi : ℝ) : ℂ) * I) *
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y : ℝ, F (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) - g 1) := by
        ring
  have hres := mul_left_cancel₀ h2piI hmul
  rw [hg1] at hres
  simpa only [hF_eq] using hres

end AlpogeRouteParityResidueFreeSignedTransferZetaResidueAux

theorem Conjectures.Goldbach.AlpogeRouteParityResidueFreeSignedTransfer.ZetaResidue.main : (∀ (x δ : ℝ), 0 < x → 0 < δ → δ ≤ 1/8 →
  let sinc : ℝ → ℝ := fun u =>
    if u=1 then 1 else Real.sin (Real.pi*(u-1)) / (Real.pi*(u-1))
  let w : ℝ → ℂ := fun u => ((Real.exp (20*(1-u))*(sinc u)^2 : ℝ) : ℂ)
  let z : ℝ → ℂ := fun y => (δ : ℂ)+(y : ℂ)*Complex.I
  let a : ℕ → ℝ := fun n => ∑ d ∈ n.divisors, (d : ℝ)⁻¹
  ((2*Real.pi : ℝ) : ℂ)⁻¹ *
    (∫ y : ℝ, (x : ℂ)^(z y) *
      (riemannZeta (z y)*riemannZeta (1+z y)/(z y)) * mellin w (1+z y)) =
    (∑' n : ℕ, if n=0 then 0 else
      (a n : ℂ)*(∫ u in Set.Ioi ((n : ℝ)/x), w u)) -
    (x : ℂ) * riemannZeta 2 * mellin w 2) := by
  intro x δ hx hδ hδ8
  dsimp only
  have h1 := AlpogeRouteParityResidueFreeSignedTransferZetaResidueAux.contour_shift_identity hx hδ hδ8
  have h2 := AlpogeRouteParityResidueFreeSignedTransferZetaResidueAux.sum_aFn_mul_W_eq_vertical_three_halves hx
  rw [← h2] at h1
  exact h1
