import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.BasicCore
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Section5And6Deep
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Section6Cores
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Section6Analytic
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.PlanarACF4
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.HomCauchy
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Inner4
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.Jacobian
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Barrier2

/-
Copyright (C) Dave Goel 2026-now. Licensed under the Apache License, Version 2.0.
Adapted from https://github.com/david44hello/paper_dual-mean-value-conjecture
Source file: lean/DualSmale/Proofs/Section6Barrier.lean
-/

section
noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical Polynomial


structure Lemma63iiFlowData (F_s : ℂ → ℂ) (ρ R₀ δ δ_p : ℝ) where
  w_ray : ℝ → ℂ
  y₁ : ℝ
  y₂ : ℝ
  F_bad_set : Set ℝ
  Y_good : Set ℝ
  t_of : ∀ y ∈ Set.Ioo y₁ y₂, ℝ
  τ_max : ∀ y ∈ Y_good, ℝ
  γ_of : ∀ y ∈ Y_good, ℝ → ℂ
  τ_a_of : ∀ y ∈ Y_good, ℝ
  τ_b_of : ∀ y ∈ Y_good, ℝ
  x_start : ∀ y ∈ Y_good, ℝ
  U_flow : Set ℂ
  Φ_flow : ℂ → ℂ
  hw_ray_eq : w_ray = fun t =>
    -Complex.log (F_s (((3 * ρ : ℝ) : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I))) +
      ∫ τ in (3 * ρ)..t, (-deriv F_s ((τ : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)) /
        F_s ((τ : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I))) *
        Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)
  hw'_cont_ray : ContinuousOn (fun t : ℝ => (-deriv F_s ((t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)) /
    F_s ((t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I))) *
    Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)) (Set.Icc ρ (8 * ρ))
  hw_ray_exp : ∀ t ∈ Set.Icc (3 * ρ) (5 * ρ), Complex.exp (-w_ray t) =
    F_s ((t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I))
  hy_mono : StrictMonoOn (fun t => (w_ray t).im) (Set.Icc (3 * ρ) (5 * ρ))
  hy₁_eq : y₁ = (w_ray (3 * ρ)).im
  hy₂_eq : y₂ = (w_ray (5 * ρ)).im
  hy_span : (9 / 5 : ℝ) * ρ ≤ y₂ - y₁
  hray_dne : ∀ t ∈ Set.Icc ρ (8 * ρ),
    deriv F_s ((t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)) ≠ 0
  hF_bad_fin : F_bad_set.Finite
  hY_good_eq : Y_good = Set.Ioo y₁ y₂ \ F_bad_set
  ht_Ioo : ∀ y (hy : y ∈ Set.Ioo y₁ y₂), t_of y hy ∈ Set.Ioo (3 * ρ) (5 * ρ)
  ht_eq : ∀ y (hy : y ∈ Set.Ioo y₁ y₂), (w_ray (t_of y hy)).im = y
  hx_start_eq : ∀ y (hy : y ∈ Y_good), x_start y hy = (w_ray (t_of y (hY_good_eq ▸ hy).1)).re
  hdesc_of : ∀ y (hy : y ∈ Y_good),
    0 < τ_max y hy ∧
    γ_of y hy 0 = ((t_of y (hY_good_eq ▸ hy).1 : ℝ) : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I) ∧
    ContinuousOn (γ_of y hy) (Set.Ico 0 (τ_max y hy)) ∧
    ∀ τ ∈ Set.Ioo 0 (τ_max y hy), γ_of y hy τ ∈ upperWedge ρ δ δ_p ∧
      F_s (γ_of y hy τ) = Complex.exp (τ : ℂ) *
        F_s (((t_of y (hY_good_eq ▸ hy).1 : ℝ) : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)) ∧
      deriv F_s (γ_of y hy τ) ≠ 0
  hτmax_le_of : ∀ y (hy : y ∈ Y_good), τ_max y hy ≤ 23 * δ * ρ
  hmax_of : ∀ y (hy : y ∈ Y_good), ∀ (τ₀ : ℝ) (γ' : ℝ → ℂ),
    (0 < τ₀ ∧ γ' 0 = ((t_of y (hY_good_eq ▸ hy).1 : ℝ) : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I) ∧
      ContinuousOn γ' (Set.Ico 0 τ₀) ∧
      ∀ τ ∈ Set.Ioo 0 τ₀, γ' τ ∈ upperWedge ρ δ δ_p ∧
        F_s (γ' τ) = Complex.exp (τ : ℂ) *
          F_s (((t_of y (hY_good_eq ▸ hy).1 : ℝ) : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)) ∧
        deriv F_s (γ' τ) ≠ 0) →
    τ₀ ≤ τ_max y hy ∧ ∀ τ ∈ Set.Ico 0 τ₀, γ' τ = γ_of y hy τ
  hτa_of : ∀ y (hy : y ∈ Y_good), τ_a_of y hy ∈ Set.Ioo 0 (τ_max y hy)
  hτb_of : ∀ y (hy : y ∈ Y_good), τ_b_of y hy ∈ Set.Ioo (τ_a_of y hy) (τ_max y hy)
  hdisp_of : ∀ y (hy : y ∈ Y_good), (19 / 10 : ℝ) * ρ ≤ ‖γ_of y hy (τ_b_of y hy) - γ_of y hy (τ_a_of y hy)‖
  hU_flow_eq : U_flow = {w : ℂ | ∃ hy : w.im ∈ Y_good,
    x_start w.im hy - τ_max w.im hy < w.re ∧ w.re < x_start w.im hy}
  hΦ_flow_eq : ∀ w (hw : w ∈ U_flow),
    Φ_flow w = γ_of w.im (hU_flow_eq ▸ hw).choose (x_start w.im (hU_flow_eq ▸ hw).choose - w.re)
  hΦ_outside : ∀ w, w ∉ U_flow → Φ_flow w = 0
  hΦ_maps : MapsTo Φ_flow U_flow (upperWedge ρ δ δ_p)
  hΦ_F : ∀ w ∈ U_flow, F_s (Φ_flow w) = Complex.exp (-w)
  hΦ_inj : InjOn Φ_flow U_flow

set_option maxHeartbeats 4000000 in
theorem lemma_6_3_ii_flow_setup
    {F_s : ℂ → ℂ} {ρ R₀ δ δ_p ε₁ : ℝ}
    (hρ : 0 < ρ) (h8ρ : 8 * ρ < R₀) (hδ : δ = 1 / 100)
    (hδp_lo : δ < δ_p) (hδp_hi : δ_p < 2 * δ) (hε₁0 : 0 < ε₁) (hε₁_le : ε₁ ≤ δ / 100)
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀))
    (hcrits_fin : {z ∈ Metric.ball (0 : ℂ) R₀ | deriv F_s z = 0}.Finite)
    (hL_upper : ∀ s ∈ upperWedge ρ δ δ_p, F_s s ≠ 0 → Real.log ‖F_s s‖ + s.re ≤ ε₁ * ρ)
    (hray_Fne : ∀ t ∈ Set.Icc ρ (8 * ρ), F_s ((t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)) ≠ 0)
    (hray_w' : ∀ t ∈ Set.Icc ρ (8 * ρ),
      ‖(-deriv F_s ((t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)) /
          F_s ((t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I))) - 1‖ ≤ δ / 100)
    (hstart_g : ∀ t ∈ Set.Icc (3 * ρ) (5 * ρ),
      -Real.log ‖F_s ((t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I))‖ ≤ 51 / 10 * δ * ρ)
    (hno_exit : ¬ ∃ (t_p r_p : ℝ) (segP : SmoothSeg),
      t_p ∈ Set.Ioo (3 * ρ) (5 * ρ) ∧ r_p ∈ Set.Ioo ρ (8 * ρ) ∧
      segP.a = 0 ∧ 0 < segP.b ∧
      segP.start = (t_p : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I) ∧
      segP.stop = (r_p : ℂ) * Complex.exp (((Real.pi / 2 + δ_p : ℝ) : ℂ) * Complex.I) ∧
      (∀ τ ∈ Set.Ioo segP.a segP.b, segP.γ τ ∈ upperWedge ρ δ δ_p) ∧
      (∀ τ ∈ Set.Icc segP.a segP.b, 0 < (segP.γ τ).im ∧ ρ < ‖segP.γ τ‖ ∧ ‖segP.γ τ‖ < 8 * ρ ∧
        F_s (segP.γ τ) = Complex.exp (τ : ℂ) * F_s segP.start ∧ deriv F_s (segP.γ τ) ≠ 0)) :
    Nonempty (Lemma63iiFlowData F_s ρ R₀ δ δ_p) := by
  have hδ_pos : 0 < δ := by rw [hδ]; norm_num
  let u_ray : ℂ := Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)
  let s₀ : ℝ → ℂ := fun t => (t : ℂ) * u_ray
  have hu_norm : ‖u_ray‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hu_re : u_ray.re = Real.sin δ := by
    dsimp [u_ray]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Real.cos_pi_div_two_sub, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
  have hu_im : u_ray.im = Real.cos δ := by
    dsimp [u_ray]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Real.sin_pi_div_two_sub, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
  -- Define smooth logarithm `w_ray(t)` along the starting ray `t ∈ [3 ρ, 5 ρ]`:
  -- `w_ray(t) := -Complex.log (F_s (s₀ (3 ρ))) + ∫ τ in (3 ρ)..t, (-deriv F_s (s₀ τ) / F_s (s₀ τ)) * u_ray`!
  let w' : ℂ → ℂ := fun s => -deriv F_s s / F_s s
  have hw'_cont_ray : ContinuousOn (fun t : ℝ => w' (s₀ t) * u_ray) (Set.Icc ρ (8 * ρ)) := by
    refine ContinuousOn.mul ?_ continuousOn_const
    have hs₀_in : ∀ t ∈ Set.Icc ρ (8 * ρ), s₀ t ∈ Metric.ball (0 : ℂ) R₀ := fun t ht => by
      rw [Metric.mem_ball, dist_zero_right]; dsimp [s₀]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (lt_of_lt_of_le hρ ht.1).le,
        hu_norm, mul_one]
      exact lt_of_le_of_lt ht.2 h8ρ
    have hd_cont : ContinuousOn (deriv F_s) (Metric.ball 0 R₀) :=
      ((hF_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn
    have hs₀_c : Continuous s₀ := Complex.continuous_ofReal.mul continuous_const
    exact (hd_cont.comp hs₀_c.continuousOn hs₀_in).neg.div (hF_diff.continuousOn.comp hs₀_c.continuousOn hs₀_in)
      (fun t ht => hray_Fne t ht)
  let w_ray : ℝ → ℂ := fun t =>
    -Complex.log (F_s (s₀ (3 * ρ))) + ∫ τ in (3 * ρ)..t, w' (s₀ τ) * u_ray
  have hw_ray_deriv : ∀ t ∈ Set.Ioo (3 * ρ) (5 * ρ), HasDerivAt w_ray (w' (s₀ t) * u_ray) t := by
    intro t ht
    have hmem : Set.Icc ρ (8 * ρ) ∈ 𝓝 t := Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    have hca : ContinuousAt (fun τ => w' (s₀ τ) * u_ray) t := hw'_cont_ray.continuousAt hmem
    have hint : IntervalIntegrable (fun τ => w' (s₀ τ) * u_ray) volume (3 * ρ) t :=
      (hw'_cont_ray.mono (by rw [Set.uIcc_of_le ht.1.le]; exact Set.Icc_subset_Icc (by linarith) (by linarith [ht.2]))).intervalIntegrable
    simpa [w_ray] using (intervalIntegral.integral_hasDerivAt_right hint
      ((hw'_cont_ray.mono (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)).stronglyMeasurableAtFilter isOpen_Ioo t ht) hca).const_add (-Complex.log (F_s (s₀ (3 * ρ))))
  have hw_ray_exp : ∀ t ∈ Set.Icc (3 * ρ) (5 * ρ), Complex.exp (-w_ray t) = F_s (s₀ t) := by
    -- `H(t) := F_s (s₀ t) * exp(w_ray t)` has `H(3 ρ) = 1` and `H'(t) = 0` on `(3 ρ, 5 ρ)`!
    let H : ℝ → ℂ := fun t => F_s (s₀ t) * Complex.exp (w_ray t)
    have hH_cont : ContinuousOn H (Set.Icc (3 * ρ) (5 * ρ)) := by
      have hs₀_c : Continuous s₀ := Complex.continuous_ofReal.mul continuous_const
      have hF_c : ContinuousOn (fun t => F_s (s₀ t)) (Set.Icc (3 * ρ) (5 * ρ)) :=
        hF_diff.continuousOn.comp hs₀_c.continuousOn (fun t ht => by
          rw [Metric.mem_ball, dist_zero_right]; dsimp [s₀]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]), hu_norm, mul_one]; linarith [ht.2])
      have hw_c : ContinuousOn w_ray (Set.Icc (3 * ρ) (5 * ρ)) :=
        continuousOn_const.add (bar_continuousOn_primitive_interval (by linarith : 3 * ρ ≤ 5 * ρ)
          (hw'_cont_ray.mono (Set.Icc_subset_Icc (by linarith) (by linarith))))
      exact hF_c.mul (Complex.continuous_exp.comp_continuousOn hw_c)
    have hH_deriv : ∀ t ∈ Set.Ioo (3 * ρ) (5 * ρ), HasDerivAt H 0 t := by
      intro t ht
      have hs_in : s₀ t ∈ Metric.ball (0 : ℂ) R₀ := by
        rw [Metric.mem_ball, dist_zero_right]; dsimp [s₀]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]), hu_norm, mul_one]; linarith [ht.2]
      have hF_d : HasDerivAt (fun τ : ℝ => F_s (s₀ τ)) (deriv F_s (s₀ t) * u_ray) t := by
        have hlin : HasDerivAt s₀ u_ray t := by simpa [s₀] using (hasDerivAt_id t).ofReal_comp.mul_const u_ray
        have h1 := ((hF_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hs_in)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
        simpa [Function.comp_def, mul_comm] using h1
      have he_d : HasDerivAt (fun τ : ℝ => Complex.exp (w_ray τ)) (Complex.exp (w_ray t) * (w' (s₀ t) * u_ray)) t :=
        (Complex.hasDerivAt_exp (w_ray t)).comp t (hw_ray_deriv t ht)
      refine (hF_d.mul he_d).congr_deriv ?_
      have hne : F_s (s₀ t) ≠ 0 := hray_Fne t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      dsimp [w']; field_simp [hne]; ring
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hH_cont.mono (Set.Icc_subset_Icc_right ht.2))
      (fun τ hτ => hH_deriv τ ⟨hτ.1, lt_of_lt_of_le hτ.2 ht.2⟩)
      (intervalIntegrable_const (μ := volume))
    simp only [intervalIntegral.integral_zero] at hftc
    have hHt : H t = H (3 * ρ) := sub_eq_zero.mp hftc.symm
    have hH3 : H (3 * ρ) = 1 := by
      dsimp [H, w_ray]; simp only [intervalIntegral.integral_same, add_zero, Complex.exp_neg]
      rw [Complex.exp_log (hray_Fne (3 * ρ) ⟨by linarith, by linarith⟩),
        mul_inv_cancel₀ (hray_Fne (3 * ρ) ⟨by linarith, by linarith⟩)]
    rw [hH3] at hHt
    calc Complex.exp (-w_ray t) = (Complex.exp (w_ray t))⁻¹ := Complex.exp_neg _
      _ = F_s (s₀ t) := (eq_inv_of_mul_eq_one_left hHt).symm
  -- `y(t) := (w_ray t).im` has `y'(t) ≥ 9 / 10` on `(3 ρ, 5 ρ)`, hence `y(5 ρ) - y(3 ρ) ≥ 1.8 * ρ`!
  let y_fn : ℝ → ℝ := fun t => (w_ray t).im
  have hy_deriv : ∀ t ∈ Set.Ioo (3 * ρ) (5 * ρ), (9 / 10 : ℝ) ≤ (w' (s₀ t) * u_ray).im := by
    intro t ht
    have hw'_est := hray_w' t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdiff : ‖w' (s₀ t) * u_ray - u_ray‖ ≤ δ / 100 := by
      have hfac : w' (s₀ t) * u_ray - u_ray = (w' (s₀ t) - 1) * u_ray := by ring
      rw [hfac, norm_mul, hu_norm, mul_one]; exact hw'_est
    have him_diff : |(w' (s₀ t) * u_ray).im - u_ray.im| ≤ δ / 100 := by
      simpa using (Complex.abs_im_le_norm (w' (s₀ t) * u_ray - u_ray)).trans hdiff
    have hcos_ge : (99 / 100 : ℝ) ≤ Real.cos δ := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := δ)
      rw [hδ] at h1 ⊢; norm_num at h1 ⊢; linarith
    rw [hu_im] at him_diff
    have hlo := (abs_le.mp him_diff).1
    rw [hδ] at hlo hcos_ge; linarith
  have hy_mono : StrictMonoOn y_fn (Set.Icc (3 * ρ) (5 * ρ)) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    have hcont_y : ContinuousOn y_fn (Set.Icc t₁ t₂) := by
      have hw_c : ContinuousOn w_ray (Set.Icc (3 * ρ) (5 * ρ)) :=
        continuousOn_const.add (bar_continuousOn_primitive_interval (by linarith : 3 * ρ ≤ 5 * ρ)
          (hw'_cont_ray.mono (Set.Icc_subset_Icc (by linarith) (by linarith))))
      exact Complex.continuous_im.comp_continuousOn (hw_c.mono (Set.Icc_subset_Icc ht₁.1 ht₂.2))
    have hint_t12 : IntervalIntegrable (fun τ => (w' (s₀ τ) * u_ray).im) volume t₁ t₂ :=
      ((Complex.continuous_im.comp_continuousOn hw'_cont_ray).mono
        (by rw [Set.uIcc_of_le hlt.le]; exact Set.Icc_subset_Icc (by linarith [ht₁.1]) (by linarith [ht₂.2]))).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hcont_y
      (fun τ hτ => Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ (hw_ray_deriv τ ⟨lt_of_le_of_lt ht₁.1 hτ.1, lt_of_lt_of_le hτ.2 ht₂.2⟩))
      hint_t12
    simp only [Complex.imCLM_apply] at hftc
    have hge : (9 / 10 : ℝ) * (t₂ - t₁) ≤ ∫ τ in t₁..t₂, (w' (s₀ τ) * u_ray).im := by
      have h1 := intervalIntegral.integral_mono_on (f := fun _ => (9 / 10 : ℝ)) hlt.le
        (intervalIntegrable_const (μ := volume)) hint_t12
        (fun τ hτ => by
          by_cases h1 : τ = t₁ ∨ τ = t₂
          · -- At endpoints, `ContinuousOn` still gives `≥ 9/10` directly from `hray_w'`!
            have hw'_est := hray_w' τ ⟨by linarith [ht₁.1, hτ.1], by linarith [ht₂.2, hτ.2]⟩
            have hdiff : ‖w' (s₀ τ) * u_ray - u_ray‖ ≤ δ / 100 := by
              rw [show w' (s₀ τ) * u_ray - u_ray = (w' (s₀ τ) - 1) * u_ray by ring, norm_mul, hu_norm, mul_one]; exact hw'_est
            have him_diff := (Complex.abs_im_le_norm _).trans hdiff
            have hcos_ge : (99 / 100 : ℝ) ≤ Real.cos δ := by
              have hc := Real.one_sub_sq_div_two_le_cos (x := δ); rw [hδ] at hc ⊢; norm_num at hc ⊢; linarith
            rw [Complex.sub_im, hu_im] at him_diff
            have hlo := (abs_le.mp him_diff).1; rw [hδ] at hlo hcos_ge; linarith
          · push_neg at h1
            exact hy_deriv τ ⟨lt_of_le_of_lt ht₁.1 (lt_of_le_of_ne hτ.1 (Ne.symm h1.1)),
              lt_of_lt_of_le (lt_of_le_of_ne hτ.2 h1.2) ht₂.2⟩)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at h1; linarith
    linarith
  have hy_span : (9 / 5 : ℝ) * ρ ≤ y_fn (5 * ρ) - y_fn (3 * ρ) := by
    have hint : IntervalIntegrable (fun τ => (w' (s₀ τ) * u_ray).im) volume (3 * ρ) (5 * ρ) :=
      ((Complex.continuous_im.comp_continuousOn hw'_cont_ray).mono
        (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable
    have hcont_y : ContinuousOn y_fn (Set.Icc (3 * ρ) (5 * ρ)) := by
      exact Complex.continuous_im.comp_continuousOn
        (continuousOn_const.add (bar_continuousOn_primitive_interval (by linarith : 3 * ρ ≤ 5 * ρ)
          (hw'_cont_ray.mono (Set.Icc_subset_Icc (by linarith) (by linarith)))))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcont_y
      (fun τ hτ => Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ (hw_ray_deriv τ hτ)) hint
    simp only [Complex.imCLM_apply] at hftc
    have hge : (9 / 10 : ℝ) * (5 * ρ - 3 * ρ) ≤ ∫ τ in (3 * ρ)..(5 * ρ), (w' (s₀ τ) * u_ray).im := by
      have h1 := intervalIntegral.integral_mono_on (f := fun _ => (9 / 10 : ℝ)) (by linarith)
        (intervalIntegrable_const (μ := volume)) hint (fun τ hτ => by
        have hw'_est := hray_w' τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        have hdiff : ‖w' (s₀ τ) * u_ray - u_ray‖ ≤ δ / 100 := by
          rw [show w' (s₀ τ) * u_ray - u_ray = (w' (s₀ τ) - 1) * u_ray by ring, norm_mul, hu_norm, mul_one]; exact hw'_est
        have him_diff := (Complex.abs_im_le_norm _).trans hdiff
        have hcos_ge : (99 / 100 : ℝ) ≤ Real.cos δ := by
          have hc := Real.one_sub_sq_div_two_le_cos (x := δ); rw [hδ] at hc ⊢; norm_num at hc ⊢; linarith
        rw [Complex.sub_im, hu_im] at him_diff
        have hlo := (abs_le.mp him_diff).1; rw [hδ] at hlo hcos_ge; linarith)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at h1; linarith
    linarith
  -- Now prove by contradiction: assume NO descending lift from `t ∈ (3 ρ, 5 ρ)` exits `upperWedge ρ δ δ_p` through `arg s = π/2 + δ_p`!
  -- For EVERY `t ∈ (3 ρ, 5 ρ)`, `F_s(s₀ t) ≠ 0` and `deriv F_s (s₀ t) ≠ 0` (since `w'(s₀ t) ≈ 1`).
  have hray_dne : ∀ t ∈ Set.Icc ρ (8 * ρ), deriv F_s (s₀ t) ≠ 0 := by
    intro t ht h0
    have h1 := hray_w' t ht
    rw [h0, neg_zero, zero_div, zero_sub, norm_neg, norm_one, hδ] at h1
    norm_num at h1
  -- On `upperWedge ρ δ δ_p`, `g(s) = -log ‖F_s s‖ ≥ -(17 * δ * ρ)` (from `ℒ(s) ≤ ε₁ ρ` and `s.re ≥ -16 δ ρ`),
  -- so for any descending lift from `s₀ t` (`t ∈ (3 ρ, 5 ρ)`) staying in `upperWedge`, the time `τ` obeys `τ ≤ 23 * δ * ρ`!
  have hdesc_time_le : ∀ (t : ℝ), t ∈ Set.Ioo (3 * ρ) (5 * ρ) → ∀ (τ : ℝ) (s : ℂ),
      0 ≤ τ → s ∈ upperWedge ρ δ δ_p → F_s s = Complex.exp (τ : ℂ) * F_s (s₀ t) → τ ≤ 23 * δ * ρ := by
    intro t ht τ s hτ hs_W hFs
    have hFs_ne : F_s s ≠ 0 := by
      rw [hFs]; exact mul_ne_zero (Complex.exp_ne_zero _) (hray_Fne t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hL := hL_upper s hs_W hFs_ne
    have hs_re_ge : -(16 * δ * ρ) ≤ s.re := by
      have habs : |Real.sin δ_p| ≤ 2 * δ := (Real.abs_sin_le_abs).trans (by rw [abs_of_pos (lt_trans hδ_pos hδp_lo)]; exact hδp_hi.le)
      have hmul : ‖s‖ * Real.sin δ_p ≤ (8 * ρ) * (2 * δ) :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)).trans
          (mul_le_mul hs_W.2.1.le habs (abs_nonneg _) (by positivity))
      linarith [hs_W.2.2.2.1]
    have hlog_eq : Real.log ‖F_s s‖ = τ + Real.log ‖F_s (s₀ t)‖ := by
      rw [hFs, norm_mul, Complex.norm_exp, Complex.ofReal_re,
        Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr (hray_Fne t ⟨by linarith [ht.1], by linarith [ht.2]⟩)),
        Real.log_exp]
    have hg0 := hstart_g t ⟨ht.1.le, ht.2.le⟩
    dsimp [s₀, u_ray] at hlog_eq; nlinarith [hε₁_le, hρ]
  -- At every point `s₀ t` (`t ∈ (3 ρ, 5 ρ)`), the descending lift (`t ↦ exp(t) * F_s(s₀ t)`) enters `upperWedge` immediately!
  -- Indeed, `s_desc'(0) = F_s(s₀ t) / deriv F_s(s₀ t) = -1 / w'(s₀ t) = -1 + O(δ/100)`,
  -- so `d/dτ (Re(s_desc τ) - ‖s_desc τ‖ * sin δ)|_{τ=0} = -1 + O(δ) < -1/2 < 0`!
  -- Define for each `t ∈ (3 ρ, 5 ρ)` the maximal descending lift `γ_t` in `B(0, R₀)` (via `maximal_ascLift_trichotomy` on `F_inv(s) = (F_s s)⁻¹`,
  -- OR directly via the same maximal lift on `F̃(s)` — wait: `F_s(γ(τ)) = exp(τ) * F_s(s₀ t)` IS literally `IsAscLift (fun s => (F_s s)⁻¹)` on `{F_s ≠ 0}`!).
  -- Better: define the bad finite set of `y ∈ (y(3 ρ), y(5 ρ))` hitting a critical point of `F_s`:
  -- If `F_s(s_crit) = exp(τ) * F_s(s₀ t)` (`s_crit` critical in `B(0, R₀)` with `F_s s_crit ≠ 0`), then
  -- `Complex.exp (-(y_fn t : ℂ) * Complex.I) = F_s s_crit / (‖F_s s_crit‖ : ℂ)`!
  -- Wait: on `[y_fn(3 ρ), y_fn(5 ρ)]`, for each `s_crit`, there are only FINITELY many `y` with `exp(-i y) = c_crit`!
  let y₁ : ℝ := y_fn (3 * ρ)
  let y₂ : ℝ := y_fn (5 * ρ)
  have hy₁₂ : y₁ < y₂ := by linarith [hy_span]
  let F_bad_set : Set ℝ := {y ∈ Set.Ioo y₁ y₂ | ∃ c ∈ hcrits_fin.toFinset, F_s c ≠ 0 ∧
    Complex.exp (-(y : ℂ) * Complex.I) = F_s c / (‖F_s c‖ : ℂ)}
  have hF_bad_fin : F_bad_set.Finite := by
    have hsub : F_bad_set ⊆ ⋃ c ∈ hcrits_fin.toFinset,
        {y ∈ Set.Ioo y₁ y₂ | Complex.exp (-(y : ℂ) * Complex.I) = F_s c / (‖F_s c‖ : ℂ)} := by
      intro y ⟨hy, c, hc, _, heq⟩; exact Set.mem_iUnion₂.mpr ⟨c, hc, hy, heq⟩
    refine (Set.Finite.biUnion hcrits_fin.toFinset.finite_toSet (fun c _ => ?_)).subset hsub
    -- For fixed `c`, any two solutions in `Ioo y₁ y₂` differ by an integer multiple of `2π`!
    by_cases hne : ({y ∈ Set.Ioo y₁ y₂ | Complex.exp (-(y : ℂ) * Complex.I) = F_s c / (‖F_s c‖ : ℂ)}).Nonempty
    · rcases hne with ⟨y₀, _, hy₀⟩
      have hsub_int : {y ∈ Set.Ioo y₁ y₂ | Complex.exp (-(y : ℂ) * Complex.I) = F_s c / (‖F_s c‖ : ℂ)} ⊆
          (fun k : ℤ => y₀ + (k : ℝ) * (2 * Real.pi)) '' (Set.Icc (⌊(y₁ - y₀) / (2 * Real.pi)⌋ - 1) (⌈(y₂ - y₀) / (2 * Real.pi)⌉ + 1)) := by
        intro y ⟨hy_Ioo, hy_eq⟩
        have hratio : Complex.exp (((y - y₀ : ℝ) : ℂ) * Complex.I) = 1 := by
          have h1 : Complex.exp (-(y : ℂ) * Complex.I) = Complex.exp (-(y₀ : ℂ) * Complex.I) := hy_eq.trans hy₀.symm
          have h2 : Complex.exp (((y - y₀ : ℝ) : ℂ) * Complex.I) * Complex.exp (-(y : ℂ) * Complex.I) =
              Complex.exp (-(y₀ : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [h1] at h2
          exact mul_right_cancel₀ (Complex.exp_ne_zero _) (by rw [one_mul]; exact h2)
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hratio
        have hy_k : y = y₀ + (k : ℝ) * (2 * Real.pi) := by
          have him := congrArg Complex.im hk
          simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
            mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero] at him
          linarith
        refine ⟨k, ⟨?_, ?_⟩, hy_k.symm⟩
        · have hk_gt : (y₁ - y₀) / (2 * Real.pi) < (k : ℝ) := by
            rw [div_lt_iff₀ (by positivity)]; linarith [hy_Ioo.1]
          have hfl : (⌊(y₁ - y₀) / (2 * Real.pi)⌋ : ℝ) ≤ (y₁ - y₀) / (2 * Real.pi) := Int.floor_le _
          have : (⌊(y₁ - y₀) / (2 * Real.pi)⌋ - 1 : ℤ) ≤ k := by
            exact_mod_cast (show ((⌊(y₁ - y₀) / (2 * Real.pi)⌋ - 1 : ℤ) : ℝ) ≤ (k : ℝ) by push_cast; linarith)
          exact this
        · have hk_lt : (k : ℝ) < (y₂ - y₀) / (2 * Real.pi) := by
            rw [lt_div_iff₀ (by positivity)]; linarith [hy_Ioo.2]
          have hcl : (y₂ - y₀) / (2 * Real.pi) ≤ (⌈(y₂ - y₀) / (2 * Real.pi)⌉ : ℝ) := Int.le_ceil _
          have : k ≤ ⌈(y₂ - y₀) / (2 * Real.pi)⌉ + 1 := by
            exact_mod_cast (show (k : ℝ) ≤ ((⌈(y₂ - y₀) / (2 * Real.pi)⌉ + 1 : ℤ) : ℝ) by push_cast; linarith)
          exact this
      exact ((Set.finite_Icc _ _).image _).subset hsub_int
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty
  -- For EVERY `y ∈ Ioo y₁ y₂ \ F_bad_set`, construct the maximal descending trajectory inside `upperWedge`,
  -- prove it exits through `{‖s‖ = ρ}` or `{‖s‖ = 8 ρ}` (hence displacement `≥ 2 ρ`), and gives a compact
  -- holomorphic rectangle `[a_y, b_y] × [y - η_y, y + η_y]` mapped injectively into `upperWedge`!
  -- Wait: to invoke `maximal_ascLift_trichotomy` for descending trajectories cleanly, apply it to `G_inv(s)`?
  -- No, `F_s` can have zeros, so instead define `G_s(s) := (F_s s)⁻¹`? Better: note that `g` DECREASES along
  -- descending trajectories (`‖F_s(γ τ)‖ = exp(τ) ‖F_s(s₀ t)‖ ≥ ‖F_s(s₀ t)‖ > 0`), so a descending lift
  -- NEVER hits a zero of `F_s`!
  -- And on the open set `U_nz := {s ∈ B(0, R₀) | F_s s ≠ 0}`, `G(s) := (F_s s)⁻¹` is holomorphic with
  -- `deriv G s = -deriv F_s s / (F_s s)²` (same critical points as `F_s`!), and `G(γ τ) = exp(-τ) * G(s₀ t)`
  -- IS LITERALLY `F_s(γ τ) = exp(τ) * F_s(s₀ t)`!
  -- Let's use `F_desc` directly on each `y ∈ Y_good := Ioo y₁ y₂ \ F_bad_set`!
  have hy_inv : ∀ y ∈ Set.Ioo y₁ y₂, ∃ t ∈ Set.Ioo (3 * ρ) (5 * ρ), y_fn t = y := by
    intro y hy
    have hcont_y : ContinuousOn y_fn (Set.Icc (3 * ρ) (5 * ρ)) := by
      have hint0 : IntervalIntegrable (fun τ => w' (s₀ τ) * u_ray) volume (3 * ρ) (5 * ρ) :=
        (hw'_cont_ray.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable
      exact Complex.continuous_im.comp_continuousOn
        (continuousOn_const.add (bar_continuousOn_primitive_interval (by linarith : 3 * ρ ≤ 5 * ρ)
          (hw'_cont_ray.mono (Set.Icc_subset_Icc (by linarith) (by linarith)))))
    obtain ⟨t, ht_Icc, ht_eq⟩ := intermediate_value_Icc (by linarith : 3 * ρ ≤ 5 * ρ) hcont_y ⟨hy.1.le, hy.2.le⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht_Icc.1 (fun h => by rw [← h] at ht_eq; linarith [hy.1]),
      lt_of_le_of_ne ht_Icc.2 (fun h => by rw [h] at ht_eq; linarith [hy.2])⟩, ht_eq⟩
  -- For EVERY `y ∈ Ioo y₁ y₂ \ F_bad_set`, there exist `η_y > 0`, `a_y < b_y` with `b_y - a_y ≤ 23 * δ * ρ`,
  -- and a holomorphic map `Φ_y` on an open neighborhood of `[a_y, b_y] ×ℂ [y - η_y, y + η_y]` mapping
  -- `(a_y, b_y) ×ℂ (y - η_y, y + η_y)` into `upperWedge ρ δ δ_p` with `F_s (Φ_y w) = exp(-w)`,
  -- `‖Φ_y (b_y + i y') - Φ_y (a_y + i y')‖ ≥ 19 / 10 * ρ`, and UNIQUE pullback along the flow!
  -- Wait: to prove GLOBAL injectivity across DIFFERENT rectangles `R_1, R_2` in the finite partition,
  -- we define ONE global canonical map `Φ_global : U_good → upperWedge ρ δ δ_p`:
  -- For each `y ∈ Y_good`, `t_y` is the unique `t ∈ (3 ρ, 5 ρ)` with `y_fn t = y`, `x_start(y) = (w_ray t_y).re`,
  -- and for `x ∈ (x_exit(y), x_start(y))`, `Φ_global (x + i y) := γ_{t_y}(x_start(y) - x)`!
  -- Then `Φ_global` is AUTOMATICALLY holomorphic on the open set `U_good` and AUTOMATICALLY INJECTIVE on `U_good`
  -- because if `Φ_global (x₁ + i y₁') = Φ_global (x₂ + i y₂') = s ∈ upperWedge`, then tracing ASCENDING from `s`
  -- along the unique maximal lift `F_s(γ t) = exp(-t) F_s s` hits the starting ray `arg s = π/2 - δ` for the
  -- FIRST time at `s₀(t_{y₁'}) = s₀(t_{y₂'})`, forcing `t_{y₁'} = t_{y₂'}`, hence `y₁' = y₂'`, and `x₁ = g(s) = x₂`!!
  -- Let's verify that `y ↦ t_y` is unique and build `Φ_global` cleanly!
  choose t_of ht_Ioo ht_eq using hy_inv
  -- Local descending lift at any `s₁ ∈ B(0, R₀)` with `F_s s₁ ≠ 0` and `deriv F_s s₁ ≠ 0`:
  -- simply `w ↦ Φ (-w)` from `ascLift_local_holomorphic`!
  -- Define `IsDescInWedge t τ₀ γ : Prop` = `0 < τ₀ ∧ γ 0 = s₀ t ∧ ContinuousOn γ (Ico 0 τ₀) ∧ ∀ τ ∈ Ioo 0 τ₀, γ τ ∈ upperWedge ρ δ δ_p ∧ F_s (γ τ) = exp(τ) * F_s (s₀ t) ∧ deriv F_s (γ τ) ≠ 0`!
  let IsDescWedge : ℝ → ℝ → (ℝ → ℂ) → Prop := fun t τ₀ γ =>
    0 < τ₀ ∧ γ 0 = s₀ t ∧ ContinuousOn γ (Set.Ico 0 τ₀) ∧
    ∀ τ ∈ Set.Ioo 0 τ₀, γ τ ∈ upperWedge ρ δ δ_p ∧
      F_s (γ τ) = Complex.exp (τ : ℂ) * F_s (s₀ t) ∧ deriv F_s (γ τ) ≠ 0
  -- Step A: For EVERY `t ∈ (3 ρ, 5 ρ)`, `∃ τ₀ > 0, ∃ γ, IsDescWedge t τ₀ γ` (transverse entry into `upperWedge`!)
  have hdesc_enter : ∀ t ∈ Set.Ioo (3 * ρ) (5 * ρ), ∃ τ₀ > 0, ∃ γ, IsDescWedge t τ₀ γ := by
    intro t ht
    have hs_in : s₀ t ∈ Metric.ball (0 : ℂ) R₀ := by
      rw [Metric.mem_ball, dist_zero_right]; dsimp [s₀]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]), hu_norm, mul_one]; linarith [ht.2]
    have hFt : F_s (s₀ t) ≠ 0 := hray_Fne t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdt : deriv F_s (s₀ t) ≠ 0 := hray_dne t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨ε, Φ, hε, hΦ_d, hΦ_0, hΦ_prop, _⟩ := ascLift_local_holomorphic hF_diff hs_in hFt hdt
    let γ : ℝ → ℂ := fun τ => Φ (-(τ : ℂ))
    -- Derivative at `0`: `γ'(0) = F_s (s₀ t) / deriv F_s (s₀ t) = -1 / w'(s₀ t) = -1 + O(δ / 100)`!
    have hγ_d0 : HasDerivAt γ (F_s (s₀ t) / deriv F_s (s₀ t)) 0 := by
      have h1 := (hΦ_prop 0 (Metric.mem_ball_self hε)).2.2.2
      rw [hΦ_0] at h1
      have h_ofR : HasDerivAt (fun x : ℝ => Φ (x : ℂ)) (-F_s (s₀ t) / deriv F_s (s₀ t)) (-(0 : ℝ)) := by
        simpa using h1.comp_ofReal
      have h_neg : HasDerivAt (fun τ : ℝ => -τ) (-1 : ℝ) 0 := hasDerivAt_neg 0
      have hcomp : HasDerivAt γ ((-1 : ℝ) • (-F_s (s₀ t) / deriv F_s (s₀ t))) 0 :=
        (HasDerivAt.scomp 0 h_ofR h_neg).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun τ => by simp [γ, Function.comp_def])
      exact hcomp.congr_deriv (by simp [neg_div])
    -- Show `d/dτ (Re(γ τ) - ‖γ τ‖ * sin δ)|_{τ=0} < 0`!
    -- At `τ = 0`: `γ 0 = s₀ t`, so `Re(γ 0) - ‖γ 0‖ * sin δ = t * sin δ - t * sin δ = 0`!
    -- `‖γ'(0) + 1‖ ≤ (δ / 50)`, so `(γ'(0)).re ≤ -9 / 10` and `|(γ'(0)).im| ≤ 1 / 10`.
    have hγ'_close : ‖F_s (s₀ t) / deriv F_s (s₀ t) + 1‖ ≤ δ / 50 := by
      have hw'_est := hray_w' t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hw'_ge : (1 / 2 : ℝ) ≤ ‖w' (s₀ t)‖ := by
        have h1 := norm_sub_norm_le (1 : ℂ) (w' (s₀ t))
        rw [norm_sub_rev, norm_one] at h1
        dsimp [w', s₀, u_ray] at h1 ⊢; rw [hδ] at hw'_est h1 ⊢; linarith
      have heq : F_s (s₀ t) / deriv F_s (s₀ t) + 1 = (w' (s₀ t) - 1) / w' (s₀ t) := by
        dsimp [w']; field_simp [hFt, hdt]; ring
      rw [heq, norm_div]
      exact (div_le_div_of_nonneg_right hw'_est (by positivity)).trans
        (by rw [div_le_iff₀ (by positivity)]; nlinarith [hδ_pos, hw'_ge])
    -- Derivative of `φ(τ) := (γ τ).re - ‖γ τ‖ * sin δ` at `0`:
    -- `(γ 0) = s₀ t` has `‖s₀ t‖ = t > 0`, and `d/dτ ‖γ τ‖|_{0} = (s₀ t).re / t * (γ' 0).re + (s₀ t).im / t * (γ' 0).im`!
    have ht_pos : 0 < t := by linarith [ht.1]
    have hs₀_norm : ‖s₀ t‖ = t := by
      dsimp [s₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
    have hφ_d0 : HasDerivAt (fun τ : ℝ => (γ τ).re - ‖γ τ‖ * Real.sin δ)
        ((F_s (s₀ t) / deriv F_s (s₀ t)).re -
          ((Real.sin δ * (F_s (s₀ t) / deriv F_s (s₀ t)).re + Real.cos δ * (F_s (s₀ t) / deriv F_s (s₀ t)).im) * Real.sin δ)) 0 := by
      have hre_d : HasDerivAt (fun τ : ℝ => (γ τ).re) (F_s (s₀ t) / deriv F_s (s₀ t)).re 0 :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hγ_d0
      have him_d : HasDerivAt (fun τ : ℝ => (γ τ).im) (F_s (s₀ t) / deriv F_s (s₀ t)).im 0 :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hγ_d0
      have hsq_d : HasDerivAt (fun τ : ℝ => (γ τ).re ^ 2 + (γ τ).im ^ 2)
          (2 * (γ 0).re * (F_s (s₀ t) / deriv F_s (s₀ t)).re + 2 * (γ 0).im * (F_s (s₀ t) / deriv F_s (s₀ t)).im) 0 := by
        have h1 := hre_d.fun_pow 2; have h2 := him_d.fun_pow 2
        exact (h1.fun_add h2).congr_deriv (by ring)
      have hnorm_eq : (fun τ : ℝ => ‖γ τ‖) = fun τ => Real.sqrt ((γ τ).re ^ 2 + (γ τ).im ^ 2) := by
        ext τ; rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
      have hγ0_re : (γ 0).re = t * Real.sin δ := by simp [γ, hΦ_0, s₀, hu_re]
      have hγ0_im : (γ 0).im = t * Real.cos δ := by simp [γ, hΦ_0, s₀, hu_im]
      have hpos0 : (γ 0).re ^ 2 + (γ 0).im ^ 2 ≠ 0 := by
        rw [hγ0_re, hγ0_im]; have : (t * Real.sin δ) ^ 2 + (t * Real.cos δ) ^ 2 = t ^ 2 := by
          linear_combination t ^ 2 * Real.sin_sq_add_cos_sq δ
        rw [this]; exact pow_ne_zero 2 ht_pos.ne'
      have hsqrt_d : HasDerivAt (fun τ => Real.sqrt ((γ τ).re ^ 2 + (γ τ).im ^ 2))
          ((2 * Real.sqrt ((γ 0).re ^ 2 + (γ 0).im ^ 2))⁻¹ *
            (2 * (γ 0).re * (F_s (s₀ t) / deriv F_s (s₀ t)).re + 2 * (γ 0).im * (F_s (s₀ t) / deriv F_s (s₀ t)).im)) 0 := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sqrt hpos0).comp 0 hsq_d
      have hsqrt_val : Real.sqrt ((γ 0).re ^ 2 + (γ 0).im ^ 2) = t := by
        rw [hγ0_re, hγ0_im, show (t * Real.sin δ) ^ 2 + (t * Real.cos δ) ^ 2 = t ^ 2 by
          linear_combination t ^ 2 * Real.sin_sq_add_cos_sq δ, Real.sqrt_sq ht_pos.le]
      rw [hsqrt_val, hγ0_re, hγ0_im] at hsqrt_d
      have hnorm_d : HasDerivAt (fun τ : ℝ => ‖γ τ‖)
          (Real.sin δ * (F_s (s₀ t) / deriv F_s (s₀ t)).re + Real.cos δ * (F_s (s₀ t) / deriv F_s (s₀ t)).im) 0 := by
        rw [hnorm_eq]; refine hsqrt_d.congr_deriv ?_; field_simp [ht_pos.ne']; all_goals ring
      exact hre_d.fun_sub (hnorm_d.mul_const (Real.sin δ))
    have hderiv_neg : (F_s (s₀ t) / deriv F_s (s₀ t)).re -
        (Real.sin δ * (F_s (s₀ t) / deriv F_s (s₀ t)).re + Real.cos δ * (F_s (s₀ t) / deriv F_s (s₀ t)).im) * Real.sin δ < 0 := by
      have hre_le : (F_s (s₀ t) / deriv F_s (s₀ t)).re ≤ -1 + δ / 50 := by
        have h1 := (Complex.abs_re_le_norm (F_s (s₀ t) / deriv F_s (s₀ t) + 1)).trans hγ'_close
        simp only [Complex.add_re, Complex.one_re] at h1; linarith [(abs_le.mp h1).2]
      have him_abs : |(F_s (s₀ t) / deriv F_s (s₀ t)).im| ≤ δ / 50 := by
        have h1 := (Complex.abs_im_le_norm (F_s (s₀ t) / deriv F_s (s₀ t) + 1)).trans hγ'_close
        simpa using h1
      have hsin_le : |Real.sin δ| ≤ δ := (Real.abs_sin_le_abs).trans (by rw [abs_of_pos hδ_pos])
      have hcos_le : |Real.cos δ| ≤ 1 := Real.abs_cos_le_one δ
      have hsin2 : Real.sin δ ^ 2 ≤ δ ^ 2 := by nlinarith [abs_le.mp hsin_le]
      have hterm1 : (1 - Real.sin δ ^ 2) * (F_s (s₀ t) / deriv F_s (s₀ t)).re ≤ (1 - δ ^ 2) * (-1 + δ / 50) := by
        rw [hδ] at hsin2 hre_le ⊢; nlinarith
      have hterm2 : -(Real.cos δ * (F_s (s₀ t) / deriv F_s (s₀ t)).im * Real.sin δ) ≤ δ * (δ / 50) := by
        have h1 : |Real.cos δ * (F_s (s₀ t) / deriv F_s (s₀ t)).im * Real.sin δ| ≤ 1 * (δ / 50) * δ := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul hcos_le him_abs (abs_nonneg _) zero_le_one) hsin_le (abs_nonneg _) (by positivity)
        linarith [(abs_le.mp h1).1]
      rw [hδ] at hterm1 hterm2 ⊢; linarith
    -- Hence `φ(τ) < φ(0) = 0` for small `τ > 0`!
    have hφ0 : (γ 0).re - ‖γ 0‖ * Real.sin δ = 0 := by
      simp [γ, hΦ_0, hs₀_norm, s₀, hu_re, abs_of_pos ht_pos, hu_norm]
    have hφ_neg : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (γ τ).re < ‖γ τ‖ * Real.sin δ := by
      have hslope := hφ_d0.tendsto_slope_zero_right
      have hev := hslope.eventually (Iio_mem_nhds hderiv_neg)
      filter_upwards [hev, self_mem_nhdsWithin] with τ hτ_sl hτ_pos
      simp only [smul_eq_mul, zero_add, hφ0, sub_zero] at hτ_sl
      have hneg := mul_neg_iff.mp hτ_sl
      have hpos_inv : 0 < τ⁻¹ := inv_pos.mpr (Set.mem_Ioi.mp hτ_pos)
      rcases hneg with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · linarith
    -- Also `γ 0 = s₀ t` already satisfies `ρ < ‖s₀ t‖ < 8 ρ`, `0 < (s₀ t).im`, and `-‖s₀ t‖ * sin δ_p < (s₀ t).re`!
    have hγ_cont0 : ContinuousAt γ 0 := by
      have hΦ_c : ContinuousAt Φ (-((0 : ℝ) : ℂ)) := by
        simpa using hΦ_d.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε)
      exact ContinuousAt.comp (g := Φ) (f := fun τ : ℝ => -(τ : ℂ)) hΦ_c Complex.continuous_ofReal.neg.continuousAt
    have hopen4 : IsOpen {s : ℂ | ρ < ‖s‖ ∧ ‖s‖ < 8 * ρ ∧ 0 < s.im ∧ -(‖s‖ * Real.sin δ_p) < s.re} := by
      have h1 : IsOpen {s : ℂ | ρ < ‖s‖} := isOpen_lt continuous_const continuous_norm
      have h2 : IsOpen {s : ℂ | ‖s‖ < 8 * ρ} := isOpen_lt continuous_norm continuous_const
      have h3 : IsOpen {s : ℂ | 0 < s.im} := isOpen_lt continuous_const Complex.continuous_im
      have h4 : IsOpen {s : ℂ | -(‖s‖ * Real.sin δ_p) < s.re} :=
        isOpen_lt (continuous_norm.mul continuous_const).neg Complex.continuous_re
      simpa [Set.setOf_and] using h1.inter (h2.inter (h3.inter h4))
    have h0_in4 : γ 0 ∈ {s : ℂ | ρ < ‖s‖ ∧ ‖s‖ < 8 * ρ ∧ 0 < s.im ∧ -(‖s‖ * Real.sin δ_p) < s.re} := by
      rw [show γ 0 = s₀ t by simp [γ, hΦ_0] ]
      have hcos_pos : 0 < Real.cos δ := by
        have hc := Real.one_sub_sq_div_two_le_cos (x := δ); rw [hδ] at hc ⊢; norm_num at hc; linarith
      have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by rw [hδ]; linarith [Real.pi_gt_three])
      have hsinp_pos : 0 < Real.sin δ_p := Real.sin_pos_of_pos_of_lt_pi (lt_trans hδ_pos hδp_lo) (by rw [hδ] at hδp_hi; linarith [Real.pi_gt_three])
      refine ⟨by rw [hs₀_norm]; linarith [ht.1], by rw [hs₀_norm]; linarith [ht.2],
        by simp [s₀, hu_im]; positivity, by rw [hs₀_norm]; simp [s₀, hu_re]; nlinarith⟩
    have hev_in4 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), γ τ ∈ {s : ℂ | ρ < ‖s‖ ∧ ‖s‖ < 8 * ρ ∧ 0 < s.im ∧ -(‖s‖ * Real.sin δ_p) < s.re} :=
      (hγ_cont0.tendsto.mono_left nhdsWithin_le_nhds).eventually (hopen4.mem_nhds h0_in4)
    have hev_all := hev_in4.and (hφ_neg.and (Ioo_mem_nhdsGT hε))
    obtain ⟨τ₀, hτ₀_pos, hτ₀_sub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hε).mp hev_all
    refine ⟨τ₀, hτ₀_pos, γ, hτ₀_pos, by simp [γ, hΦ_0], ?_, ?_⟩
    · refine hΦ_d.continuousOn.comp Complex.continuous_ofReal.neg.continuousOn (fun τ hτ => ?_)
      have hτ_lt_ε : τ < ε := lt_of_lt_of_le hτ.2 (by
        have hmid : τ₀ / 2 ∈ Set.Ioo 0 τ₀ := ⟨half_pos hτ₀_pos, half_lt_self hτ₀_pos⟩
        -- Actually `τ₀ ≤ ε` from `mem_nhdsGT_iff_exists_Ioo_subset' hε`!
        by_contra hgt; push_neg at hgt
        have hmem : ε ∈ Set.Ioo 0 τ₀ := ⟨hε, hgt⟩
        exact lt_irrefl ε (hτ₀_sub hmem).2.2.2)
      rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_of_nonneg hτ.1]; exact hτ_lt_ε
    · intro τ hτ
      obtain ⟨h4, hlt, hε_τ⟩ := hτ₀_sub hτ
      have hw : -(τ : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
        rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_of_nonneg hτ.1.le]; exact hε_τ.2
      rcases hΦ_prop (-(τ : ℂ)) hw with ⟨_, hFs_eq, hdne, _⟩
      exact ⟨⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, hlt⟩, by simpa [γ] using hFs_eq, hdne⟩
  -- Step B: By the same contradiction-free finite-rectangle area-length bound:
  -- Using `volume_upperWedge_le`: `volume.real (upperWedge ρ δ δ_p) ≤ 192 * δ * ρ² = 1.92 * ρ²`,
  -- while `Y_good := Ioo y₁ y₂ \ F_bad_set` has `volume.real Y_good = y₂ - y₁ ≥ 1.8 * ρ`, and every
  -- `y ∈ Y_good` has a descending trajectory in `upperWedge` of length `≥ 2 * ρ` (since it cannot hit
  -- a critical point, cannot re-cross `arg s = π/2 - δ`, and by `hno_exit` cannot exit through `arg s = π/2 + δ_p`!).
  -- First, for every `y ∈ Ioo y₁ y₂ \ F_bad_set`, extract the maximal descending lift `γ_y` inside `upperWedge`
  -- with maximal time `τ_max y ∈ (0, 23 * δ * ρ]` and endpoint `s_exit y` with `‖s_exit y - s₀ (t_of y)‖ ≥ 2 * ρ`!
  have hex_good_rect : ∀ (y : ℝ) (hy : y ∈ Set.Ioo y₁ y₂ \ F_bad_set),
      ∃ (τ_max : ℝ) (γ : ℝ → ℂ),
        IsDescWedge (t_of y hy.1) τ_max γ ∧ τ_max ≤ 23 * δ * ρ ∧
        (∀ τ₀ γ', IsDescWedge (t_of y hy.1) τ₀ γ' → τ₀ ≤ τ_max ∧ ∀ τ ∈ Set.Ico 0 τ₀, γ' τ = γ τ) ∧
        ∃ τ_a ∈ Set.Ioo 0 τ_max, ∃ τ_b ∈ Set.Ioo τ_a τ_max,
          (19 / 10 : ℝ) * ρ ≤ ‖γ τ_b - γ τ_a‖ := by
    intro y hy
    set t := t_of y hy.1
    have ht : t ∈ Set.Ioo (3 * ρ) (5 * ρ) := ht_Ioo y hy.1
    -- Define `S_t := {τ₀ > 0 | ∃ γ, IsDescWedge t τ₀ γ}` and `τ_max := sSup S_t`!
    let S_t : Set ℝ := {τ₀ : ℝ | ∃ γ, IsDescWedge t τ₀ γ}
    obtain ⟨τ₀_init, hτ₀_pos, γ_init, hinit⟩ := hdesc_enter t ht
    have hS_ne : S_t.Nonempty := ⟨τ₀_init, γ_init, hinit⟩
    have hS_bdd : BddAbove S_t := by
      refine ⟨23 * δ * ρ, fun τ₀ ⟨γ, hγ⟩ => ?_⟩
      by_contra hgt; push_neg at hgt
      -- Pick `τ₁ ∈ (23 * δ * ρ, τ₀)`: contradicts `hdesc_time_le`!
      set τ₁ : ℝ := (23 * δ * ρ + τ₀) / 2
      have hτ₁ : τ₁ ∈ Set.Ioo 0 τ₀ := ⟨by dsimp [τ₁]; nlinarith [hδ_pos], by dsimp [τ₁]; linarith⟩
      have hsp := hγ.2.2.2 τ₁ hτ₁
      have hle := hdesc_time_le t ht τ₁ (γ τ₁) hτ₁.1.le hsp.1 hsp.2.1
      dsimp [τ₁] at hle; linarith
    set τ_max : ℝ := sSup S_t
    have hτmax_pos : 0 < τ_max := lt_of_lt_of_le hτ₀_pos (le_csSup hS_bdd ⟨γ_init, hinit⟩)
    have hτmax_le : τ_max ≤ 23 * δ * ρ := csSup_le hS_ne (fun τ₀ ⟨γ, hγ⟩ => by
      by_contra hgt; push_neg at hgt
      set τ₁ : ℝ := (23 * δ * ρ + τ₀) / 2
      have hτ₁ : τ₁ ∈ Set.Ioo 0 τ₀ := ⟨by dsimp [τ₁]; nlinarith [hδ_pos], by dsimp [τ₁]; linarith⟩
      have hsp := hγ.2.2.2 τ₁ hτ₁
      have hle := hdesc_time_le t ht τ₁ (γ τ₁) hτ₁.1.le hsp.1 hsp.2.1
      dsimp [τ₁] at hle; linarith)
    -- Any two `IsDescWedge t` lifts agree on their common domain (same proof as `ascLift_unique` on `Ico 0 (min τ₁ τ₂)`):
    have huniq_desc : ∀ (τ₁ τ₂ : ℝ) (γ₁ γ₂ : ℝ → ℂ),
        IsDescWedge t τ₁ γ₁ → IsDescWedge t τ₂ γ₂ → ∀ τ ∈ Set.Ico 0 (min τ₁ τ₂), γ₁ τ = γ₂ τ := by
      intro τ₁ τ₂ γ₁ γ₂ h₁ h₂
      set T := min τ₁ τ₂
      have hT_pos : 0 < T := lt_min h₁.1 h₂.1
      have hF0 : F_s (s₀ t) ≠ 0 := hray_Fne t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hd0 : deriv F_s (s₀ t) ≠ 0 := hray_dne t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hloc_eq : ∀ τ ∈ Set.Ico 0 T, γ₁ τ = γ₂ τ →
          ∃ μ > 0, ∀ τ' ∈ Set.Ico 0 T, |τ' - τ| < μ → γ₁ τ' = γ₂ τ' := by
        intro τ hτ heq
        have hτ₁ : τ ∈ Set.Ico 0 τ₁ := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
        have hτ₂ : τ ∈ Set.Ico 0 τ₂ := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_right _ _)⟩
        have hmem_ball : γ₁ τ ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s (γ₁ τ) = Complex.exp (τ : ℂ) * F_s (s₀ t) ∧
            deriv F_s (γ₁ τ) ≠ 0 := by
          by_cases h0 : τ = 0
          · subst h0; rw [h₁.2.1]
            exact ⟨by rw [Metric.mem_ball, dist_zero_right]; dsimp [s₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]), hu_norm, mul_one]; linarith [ht.2],
              by simp, hd0⟩
          · have hsp := h₁.2.2.2 τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm h0), hτ₁.2⟩
            exact ⟨by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hsp.1.2.1 h8ρ, hsp.2.1, hsp.2.2⟩
        have hFτ : F_s (γ₁ τ) ≠ 0 := by rw [hmem_ball.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) hF0
        obtain ⟨ε, Φ, hε, _, _, _, η, hη, _, huniq⟩ := ascLift_local_holomorphic hF_diff hmem_ball.1 hFτ hmem_ball.2.2
        have hc₁ := (h₁.2.2.1.mono (Set.Ico_subset_Ico_right (min_le_left _ _))) τ hτ
        have hc₂ := (h₂.2.2.1.mono (Set.Ico_subset_Ico_right (min_le_right _ _))) τ hτ
        obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp hc₁ η hη
        obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp hc₂ η hη
        refine ⟨min ε (min δ₁ δ₂), lt_min hε (lt_min hδ₁ hδ₂), fun τ' hτ' hdist => ?_⟩
        have h1m : γ₁ τ' ∈ Metric.ball (γ₁ τ) η :=
          Metric.mem_ball.mpr (hb₁ hτ' (by rw [Real.dist_eq]; exact lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))))
        have h2m : γ₂ τ' ∈ Metric.ball (γ₁ τ) η := by
          rw [heq]; exact Metric.mem_ball.mpr (hb₂ hτ' (by rw [Real.dist_eq]; exact lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))))
        have hwm : (-((τ' - τ : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) ε := by
          rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs]
          exact lt_of_lt_of_le hdist (min_le_left _ _)
        have hF1 : F_s (γ₁ τ') = Complex.exp (-(-((τ' - τ : ℝ) : ℂ))) * F_s (γ₁ τ) := by
          have hFτ' : F_s (γ₁ τ') = Complex.exp (τ' : ℂ) * F_s (s₀ t) := by
            by_cases h0' : τ' = 0
            · subst h0'; rw [h₁.2.1]; simp
            · exact (h₁.2.2.2 τ' ⟨lt_of_le_of_ne hτ'.1 (Ne.symm h0'), lt_of_lt_of_le hτ'.2 (min_le_left _ _)⟩).2.1
          rw [hFτ', hmem_ball.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        have hF2 : F_s (γ₂ τ') = Complex.exp (-(-((τ' - τ : ℝ) : ℂ))) * F_s (γ₁ τ) := by
          have hFτ' : F_s (γ₂ τ') = Complex.exp (τ' : ℂ) * F_s (s₀ t) := by
            by_cases h0' : τ' = 0
            · subst h0'; rw [h₂.2.1]; simp
            · exact (h₂.2.2.2 τ' ⟨lt_of_le_of_ne hτ'.1 (Ne.symm h0'), lt_of_lt_of_le hτ'.2 (min_le_right _ _)⟩).2.1
          rw [hFτ', hmem_ball.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [huniq (γ₁ τ') h1m _ hwm hF1, huniq (γ₂ τ') h2m _ hwm hF2]
      -- Standard connectedness on `Ico 0 T`:
      intro τ hτ; by_contra hne
      let A : Set ℝ := {u ∈ Set.Ico 0 T | γ₁ u = γ₂ u}
      let B : Set ℝ := {u ∈ Set.Ico 0 T | γ₁ u ≠ γ₂ u}
      have hA_o : ∃ U, IsOpen U ∧ A = Set.Ico 0 T ∩ U := by
        choose μ hμ hsub using fun (u : A) => hloc_eq u.1 u.2.1 u.2.2
        refine ⟨⋃ u : A, Metric.ball u.1 (μ u), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
        ext v; constructor
        · intro hv; exact ⟨hv.1, Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hμ ⟨v, hv⟩)⟩⟩
        · rintro ⟨hv, hU⟩; rcases Set.mem_iUnion.mp hU with ⟨u, hball⟩
          exact ⟨hv, hsub u v hv (by simpa [Real.dist_eq] using Metric.mem_ball.mp hball)⟩
      have hB_o : ∃ V, IsOpen V ∧ B = Set.Ico 0 T ∩ V := by
        have hlocB : ∀ u ∈ B, ∃ μ > 0, Set.Ico 0 T ∩ Metric.ball u μ ⊆ B := by
          intro u ⟨hu, hune⟩
          obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp ((h₁.2.2.1.mono (Set.Ico_subset_Ico_right (min_le_left _ _))) u hu) (dist (γ₁ u) (γ₂ u) / 3) (div_pos (dist_pos.mpr hune) (by norm_num))
          obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp ((h₂.2.2.1.mono (Set.Ico_subset_Ico_right (min_le_right _ _))) u hu) (dist (γ₁ u) (γ₂ u) / 3) (div_pos (dist_pos.mpr hune) (by norm_num))
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v ⟨hv, hball⟩ => ⟨hv, fun heq => ?_⟩⟩
          have hd := Metric.mem_ball.mp hball
          have htri := dist_triangle (γ₁ u) (γ₁ v) (γ₂ u); rw [dist_comm (γ₁ u) (γ₁ v)] at htri
          have h1 := hb₁ hv (lt_of_lt_of_le hd (min_le_left _ _))
          have h2 := hb₂ hv (lt_of_lt_of_le hd (min_le_right _ _))
          rw [← heq] at h2; linarith [dist_nonneg (x := γ₁ u) (y := γ₂ u)]
        choose μ hμ hsub using hlocB
        refine ⟨⋃ u : B, Metric.ball u.1 (μ u.1 u.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
        ext v; constructor
        · intro hv; exact ⟨hv.1, Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hμ v hv)⟩⟩
        · rintro ⟨hv, hV⟩; rcases Set.mem_iUnion.mp hV with ⟨u, hball⟩; exact hsub u.1 u.2 ⟨hv, hball⟩
      rcases hA_o with ⟨U, hU, hAU⟩; rcases hB_o with ⟨V, hV, hBV⟩
      have hcov : Set.Ico 0 T ⊆ U ∪ V := fun v hv => by
        by_cases h : γ₁ v = γ₂ v
        · left; exact (hAU ▸ ⟨hv, h⟩ : v ∈ Set.Ico 0 T ∩ U).2
        · right; exact (hBV ▸ ⟨hv, h⟩ : v ∈ Set.Ico 0 T ∩ V).2
      obtain ⟨v, hvI, hvU, hvV⟩ := isPreconnected_Ico U V hU hV hcov
        ⟨0, by rw [← hAU]; exact ⟨⟨le_rfl, hT_pos⟩, h₁.2.1.trans h₂.2.1.symm⟩⟩
        ⟨τ, by rw [← hBV]; exact ⟨hτ, hne⟩⟩
      exact (hBV.symm ▸ ⟨hvI, hvV⟩ : v ∈ B).2 (hAU.symm ▸ ⟨hvI, hvU⟩ : v ∈ A).2
    -- Construct canonical maximal descending curve `γ_max` on `[0, τ_max)`:
    have hex_lt : ∀ τ : ℝ, 0 ≤ τ → τ < τ_max → ∃ τ₀ > τ, ∃ γ', IsDescWedge t τ₀ γ' := by
      intro τ _ hlt
      obtain ⟨τ₀, ⟨γ', hγ'⟩, hτ₀⟩ := exists_lt_of_lt_csSup hS_ne hlt
      exact ⟨τ₀, hτ₀, γ', hγ'⟩
    let γ_max : ℝ → ℂ := fun τ =>
      if h : 0 ≤ τ ∧ τ < τ_max then (hex_lt τ h.1 h.2).choose_spec.2.choose τ else s₀ t
    have hγmax_eq : ∀ τ₀ γ', IsDescWedge t τ₀ γ' → ∀ τ ∈ Set.Ico 0 τ₀, γ' τ = γ_max τ := by
      intro τ₀ γ' hγ' τ hτ
      have hlt : τ < τ_max := lt_of_lt_of_le hτ.2 (le_csSup hS_bdd ⟨γ', hγ'⟩)
      dsimp [γ_max]; rw [dif_pos ⟨hτ.1, hlt⟩]
      exact huniq_desc τ₀ (hex_lt τ hτ.1 hlt).choose γ' (hex_lt τ hτ.1 hlt).choose_spec.2.choose
        hγ' (hex_lt τ hτ.1 hlt).choose_spec.2.choose_spec τ ⟨hτ.1, lt_min hτ.2 (hex_lt τ hτ.1 hlt).choose_spec.1⟩
    have hγmax_desc : IsDescWedge t τ_max γ_max := by
      refine ⟨hτmax_pos, (hγmax_eq τ₀_init γ_init hinit 0 ⟨le_rfl, hτ₀_pos⟩).symm.trans hinit.2.1, ?_, ?_⟩
      · intro τ hτ
        obtain ⟨τ₀, hτ₀, γ', hγ'⟩ := hex_lt τ hτ.1 hτ.2
        have hnh : Set.Ico 0 (min τ_max τ₀) ∈ 𝓝[Set.Ico 0 τ_max] τ := by
          rw [mem_nhdsWithin]
          exact ⟨Set.Iio (min τ_max τ₀), isOpen_Iio, lt_min hτ.2 hτ₀, fun u ⟨h1, h2⟩ => ⟨h2.1, h1⟩⟩
        have hc := ((hγ'.2.2.1.mono (Set.Ico_subset_Ico_right (min_le_right τ_max τ₀))) τ ⟨hτ.1, lt_min hτ.2 hτ₀⟩).mono_of_mem_nhdsWithin hnh
        exact hc.congr_of_eventuallyEq (Filter.eventually_of_mem hnh (fun u hu => (hγmax_eq τ₀ γ' hγ' u ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_right _ _)⟩).symm))
          (hγmax_eq τ₀ γ' hγ' τ ⟨hτ.1, hτ₀⟩).symm
      · intro τ hτ
        obtain ⟨τ₀, hτ₀, γ', hγ'⟩ := hex_lt τ hτ.1.le hτ.2
        rw [← hγmax_eq τ₀ γ' hγ' τ ⟨hτ.1.le, hτ₀⟩]
        exact hγ'.2.2.2 τ ⟨hτ.1, hτ₀⟩
    -- Since `γ_max` stays in compact `closure (upperWedge ρ δ δ_p) ⊆ closedBall 0 (8 ρ) ⊆ ball 0 R₀`,
    -- take ANY cluster point `p` of `γ_max` along `𝓝[<] τ_max`!
    have hcl_comp : IsCompact (Metric.closedBall (0 : ℂ) (8 * ρ)) := isCompact_closedBall 0 (8 * ρ)
    have hfreq_cb : ∃ᶠ τ in 𝓝[<] τ_max, γ_max τ ∈ Metric.closedBall (0 : ℂ) (8 * ρ) :=
      (Filter.Eventually.frequently (Ioo_mem_nhdsLT hτmax_pos)).mono (fun τ hτ => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact (hγmax_desc.2.2.2 τ hτ).1.2.1.le)
    obtain ⟨p, hp_cb, hp_cp⟩ := bar_isCompact_exists_mapClusterPt_of_frequently hcl_comp hfreq_cb
    have hp_ball : p ∈ Metric.ball (0 : ℂ) R₀ := Metric.closedBall_subset_ball h8ρ hp_cb
    have hFp_eq : F_s p = Complex.exp (τ_max : ℂ) * F_s (s₀ t) := by
      have hFc := hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hp_ball)
      have hcp_F : MapClusterPt (F_s p) (𝓝[<] τ_max) (fun τ => F_s (γ_max τ)) := hp_cp.map hFc tendsto_id
      have hF_tend : Tendsto (fun τ : ℝ => F_s (γ_max τ)) (𝓝[<] τ_max) (𝓝 (Complex.exp (τ_max : ℂ) * F_s (s₀ t))) := by
        have h1 : Tendsto (fun τ : ℝ => Complex.exp (τ : ℂ) * F_s (s₀ t)) (𝓝[<] τ_max) (𝓝 (Complex.exp (τ_max : ℂ) * F_s (s₀ t))) :=
          ((Complex.continuous_exp.comp Complex.continuous_ofReal).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        exact h1.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτmax_pos) (fun τ hτ => (hγmax_desc.2.2.2 τ hτ).2.1.symm))
      by_contra hne
      rcases t2_separation hne with ⟨U, V, hU, hV, hpU, h0V, hUV⟩
      obtain ⟨τ, hτU, hτV⟩ := ((bar_mapClusterPt_frequently hcp_F (hU.mem_nhds hpU)).and_eventually (hF_tend.eventually (hV.mem_nhds h0V))).exists
      exact Set.disjoint_left.mp hUV hτU hτV
    have hFp_ne : F_s p ≠ 0 := by
      rw [hFp_eq]; exact mul_ne_zero (Complex.exp_ne_zero _) (hray_Fne t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    -- `deriv F_s p ≠ 0` because `y ∉ F_bad_set`!
    have hdp_ne : deriv F_s p ≠ 0 := by
      intro hd0
      apply hy.2
      refine ⟨hy.1, p, hcrits_fin.mem_toFinset.mpr ⟨hp_ball, hd0⟩, hFp_ne, ?_⟩
      -- `F_s p = exp(τ_max) * exp(-w_ray t) = exp(τ_max - (w_ray t).re) * exp(-i y)`!
      have h1 : F_s p = ((Real.exp (τ_max - (w_ray t).re) : ℝ) : ℂ) * Complex.exp (-(y : ℂ) * Complex.I) := by
        rw [hFp_eq, ← hw_ray_exp t ⟨ht.1.le, ht.2.le⟩, ← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        have hy_im : (w_ray t).im = y := ht_eq y hy.1
        have hw_split : w_ray t = ((w_ray t).re : ℂ) + (y : ℂ) * Complex.I := by
          rw [← hy_im]; exact (Complex.re_add_im (w_ray t)).symm
        calc (τ_max : ℂ) + -w_ray t
            = (τ_max : ℂ) - (((w_ray t).re : ℂ) + (y : ℂ) * Complex.I) := by
              conv_lhs => rw [hw_split]
              rw [← sub_eq_add_neg]
          _ = ((τ_max - (w_ray t).re : ℝ) : ℂ) + -(y : ℂ) * Complex.I := by push_cast; ring
      have hnorm_p : ‖F_s p‖ = Real.exp (τ_max - (w_ray t).re) := by
        rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          show -(y : ℂ) * Complex.I = ((-y : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hnorm_p, h1, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]
    -- Since `deriv F_s p ≠ 0`, `p` CANNOT lie in open `upperWedge ρ δ δ_p` (else local extension past `τ_max`!),
    -- and `p` MUST satisfy `γ_max τ → p` as `τ ↑ τ_max` (unique local lift near `p`!)!
    obtain ⟨ε_p, Φ_p, hε_p, hΦ_p_d, hΦ_p_0, hΦ_p_prop, η_p, hη_p, _, huniq_p⟩ :=
      ascLift_local_holomorphic hF_diff hp_ball hFp_ne hdp_ne
    -- Pick `τ₁ ∈ (max 0 (τ_max - ε_p / 2), τ_max)` with `γ_max τ₁ ∈ ball p η_p`:
    have hmax_lt : max (0 : ℝ) (τ_max - ε_p / 2) < τ_max := max_lt hτmax_pos (by linarith)
    obtain ⟨τ₁, hτ₁_ball, hτ₁_Ioo⟩ := ((bar_mapClusterPt_frequently hp_cp (Metric.ball_mem_nhds p hη_p)).and_eventually
      (Ioo_mem_nhdsLT hmax_lt)).exists
    have hτ₁_pos : 0 < τ₁ := lt_of_le_of_lt (le_max_left _ _) hτ₁_Ioo.1
    have hτ₁_lo : τ_max - ε_p / 2 < τ₁ := lt_of_le_of_lt (le_max_right _ _) hτ₁_Ioo.1
    have hτ₁_lt : τ₁ < τ_max := hτ₁_Ioo.2
    -- Then `γ_max τ = Φ_p (-(τ - τ_max))` for ALL `τ ∈ [τ₁, τ_max)`!
    have hγ_tail_eq : ∀ τ ∈ Set.Ico τ₁ τ_max, γ_max τ = Φ_p (-((τ - τ_max : ℝ) : ℂ)) := by
      have hw₁ : -((τ₁ - τ_max : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε_p := by
        rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith
      have hF₁ : F_s (γ_max τ₁) = Complex.exp (-(-((τ₁ - τ_max : ℝ) : ℂ))) * F_s p := by
        rw [(hγmax_desc.2.2.2 τ₁ ⟨hτ₁_pos, hτ₁_lt⟩).2.1, hFp_eq, ← mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      have hγ₁_eq : γ_max τ₁ = Φ_p (-((τ₁ - τ_max : ℝ) : ℂ)) := huniq_p (γ_max τ₁) hτ₁_ball _ hw₁ hF₁
      -- By connectedness on `[τ₁, τ_max)` (same local-inverse uniqueness):
      intro τ hτ
      -- Construct `γ_glue` on `[0, τ_max)` agreeing with `γ_max` on `[0, τ₁)` and `Φ_p (-(u - τ_max))` on `[τ₁, τ_max)`?
      -- Even simpler: prove `γ_max` agrees with `u ↦ Φ_p (-(u - τ_max))` on `[τ₁, τ_max)` by showing the set of agreement is clopen in `[τ₁, τ_max)`!
      let g₂ : ℝ → ℂ := fun u => Φ_p (-((u - τ_max : ℝ) : ℂ))
      have hg₂_in : ∀ u ∈ Set.Ico τ₁ τ_max, -((u - τ_max : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε_p := fun u hu => by
        rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [hu.1, hu.2]
      have hg₂_cont : ContinuousOn g₂ (Set.Ico τ₁ τ_max) :=
        hΦ_p_d.continuousOn.comp (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).neg.continuousOn hg₂_in
      -- For `u` in `Ico τ₁ τ_max` where `γ_max u = g₂ u`, both lift `exp(v - u) F_s (γ_max u)` so they agree near `u`!
      by_contra hne
      let A := {u ∈ Set.Ico τ₁ τ_max | γ_max u = g₂ u}
      let B := {u ∈ Set.Ico τ₁ τ_max | γ_max u ≠ g₂ u}
      have hA_o : ∃ U, IsOpen U ∧ A = Set.Ico τ₁ τ_max ∩ U := by
        have hloc : ∀ u ∈ A, ∃ μ > 0, Set.Ico τ₁ τ_max ∩ Metric.ball u μ ⊆ A := by
          intro u ⟨hu, hueq⟩
          have hsp := hγmax_desc.2.2.2 u ⟨lt_of_lt_of_le hτ₁_pos hu.1, hu.2⟩
          have hFu : F_s (γ_max u) ≠ 0 := by
            rw [hsp.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) (hray_Fne t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          obtain ⟨ε_u, Φ_u, hε_u, _, _, _, η_u, hη_u, _, huniq_u⟩ :=
            ascLift_local_holomorphic hF_diff (by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hsp.1.2.1 h8ρ) hFu hsp.2.2
          obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp
            ((hγmax_desc.2.2.1.mono (Set.Ico_subset_Ico_left hτ₁_pos.le)) u hu) η_u hη_u
          obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hg₂_cont u hu) η_u hη_u
          refine ⟨min ε_u (min δ₁ δ₂), lt_min hε_u (lt_min hδ₁ hδ₂), fun v ⟨hv, hball⟩ => ⟨hv, ?_⟩⟩
          have hd := Metric.mem_ball.mp hball
          have h1m : γ_max v ∈ Metric.ball (γ_max u) η_u :=
            Metric.mem_ball.mpr (hb₁ hv (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _))))
          have h2m : g₂ v ∈ Metric.ball (γ_max u) η_u := by
            rw [hueq]; exact Metric.mem_ball.mpr (hb₂ hv (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _))))
          have hwm : (-((v - u : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) ε_u := by
            rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs]
            simpa [Real.dist_eq] using lt_of_lt_of_le hd (min_le_left _ _)
          have hF1 : F_s (γ_max v) = Complex.exp (-(-((v - u : ℝ) : ℂ))) * F_s (γ_max u) := by
            rw [(hγmax_desc.2.2.2 v ⟨lt_of_lt_of_le hτ₁_pos hv.1, hv.2⟩).2.1, hsp.2.1, ← mul_assoc, ← Complex.exp_add]
            congr 2; push_cast; ring
          have hF2 : F_s (g₂ v) = Complex.exp (-(-((v - u : ℝ) : ℂ))) * F_s (γ_max u) := by
            rw [(hΦ_p_prop _ (hg₂_in v hv)).2.1, hFp_eq, hsp.2.1, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
            congr 2; push_cast; ring
          rw [huniq_u (γ_max v) h1m _ hwm hF1, huniq_u (g₂ v) h2m _ hwm hF2]
        choose μ hμ hsub using hloc
        refine ⟨⋃ u : A, Metric.ball u.1 (μ u.1 u.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
        ext v; constructor
        · intro hv; exact ⟨hv.1, Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hμ v hv)⟩⟩
        · rintro ⟨hv, hU⟩; rcases Set.mem_iUnion.mp hU with ⟨u, hball⟩; exact hsub u.1 u.2 ⟨hv, hball⟩
      have hB_o : ∃ V, IsOpen V ∧ B = Set.Ico τ₁ τ_max ∩ V := by
        have hloc : ∀ u ∈ B, ∃ μ > 0, Set.Ico τ₁ τ_max ∩ Metric.ball u μ ⊆ B := by
          intro u ⟨hu, hune⟩
          obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp
            ((hγmax_desc.2.2.1.mono (Set.Ico_subset_Ico_left hτ₁_pos.le)) u hu) (dist (γ_max u) (g₂ u) / 3) (div_pos (dist_pos.mpr hune) (by norm_num))
          obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hg₂_cont u hu) (dist (γ_max u) (g₂ u) / 3) (div_pos (dist_pos.mpr hune) (by norm_num))
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v ⟨hv, hball⟩ => ⟨hv, fun heq => ?_⟩⟩
          have hd := Metric.mem_ball.mp hball
          have htri := dist_triangle (γ_max u) (γ_max v) (g₂ u); rw [dist_comm (γ_max u) (γ_max v)] at htri
          have h1 := hb₁ hv (lt_of_lt_of_le hd (min_le_left _ _))
          have h2 := hb₂ hv (lt_of_lt_of_le hd (min_le_right _ _))
          rw [← heq] at h2; linarith [dist_nonneg (x := γ_max u) (y := g₂ u)]
        choose μ hμ hsub using hloc
        refine ⟨⋃ u : B, Metric.ball u.1 (μ u.1 u.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
        ext v; constructor
        · intro hv; exact ⟨hv.1, Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hμ v hv)⟩⟩
        · rintro ⟨hv, hV⟩; rcases Set.mem_iUnion.mp hV with ⟨u, hball⟩; exact hsub u.1 u.2 ⟨hv, hball⟩
      rcases hA_o with ⟨U, hU, hAU⟩; rcases hB_o with ⟨V, hV, hBV⟩
      have hcov : Set.Ico τ₁ τ_max ⊆ U ∪ V := fun v hv => by
        by_cases h : γ_max v = g₂ v
        · left; exact (hAU ▸ ⟨hv, h⟩ : v ∈ Set.Ico τ₁ τ_max ∩ U).2
        · right; exact (hBV ▸ ⟨hv, h⟩ : v ∈ Set.Ico τ₁ τ_max ∩ V).2
      obtain ⟨v, hvI, hvU, hvV⟩ := isPreconnected_Ico U V hU hV hcov
        ⟨τ₁, by rw [← hAU]; exact ⟨⟨le_rfl, hτ₁_lt⟩, hγ₁_eq⟩⟩
        ⟨τ, by rw [← hBV]; exact ⟨hτ, hne⟩⟩
      exact (hBV.symm ▸ ⟨hvI, hvV⟩ : v ∈ B).2 (hAU.symm ▸ ⟨hvI, hvU⟩ : v ∈ A).2
    -- Hence `γ_max τ → Φ_p 0 = p` as `τ ↑ τ_max`!
    have hγ_tend_p : Tendsto γ_max (𝓝[<] τ_max) (𝓝 p) := by
      have h1 : Tendsto (fun τ : ℝ => Φ_p (-((τ - τ_max : ℝ) : ℂ))) (𝓝[<] τ_max) (𝓝 p) := by
        rw [← hΦ_p_0]
        have hΦ_c : ContinuousAt Φ_p (-((τ_max - τ_max : ℝ) : ℂ)) := by
          simpa [sub_self] using hΦ_p_d.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε_p)
        have hc : ContinuousAt (fun τ : ℝ => Φ_p (-((τ - τ_max : ℝ) : ℂ))) τ_max :=
          ContinuousAt.comp (g := Φ_p) (f := fun τ : ℝ => -((τ - τ_max : ℝ) : ℂ))
            hΦ_c ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).neg.continuousAt)
        simpa [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
      exact h1.congr' (Filter.eventually_of_mem (Ico_mem_nhdsLT hτ₁_lt) (fun τ hτ => (hγ_tail_eq τ hτ).symm))
    -- `p ∉ upperWedge ρ δ δ_p` (else `Φ_p` extends `γ_max` strictly past `τ_max` inside `upperWedge`!):
    have hp_not_W : p ∉ upperWedge ρ δ δ_p := by
      intro hpW
      have hΦ_c : ContinuousAt Φ_p (-((τ_max - τ_max : ℝ) : ℂ)) := by
        simpa [sub_self] using hΦ_p_d.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε_p)
      have hc : ContinuousAt (fun τ : ℝ => Φ_p (-((τ - τ_max : ℝ) : ℂ))) τ_max :=
        ContinuousAt.comp (g := Φ_p) (f := fun τ : ℝ => -((τ - τ_max : ℝ) : ℂ))
          hΦ_c ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).neg.continuousAt)
      have hevW : ∀ᶠ τ in 𝓝 τ_max, Φ_p (-((τ - τ_max : ℝ) : ℂ)) ∈ upperWedge ρ δ δ_p :=
        hc.eventually (by simpa [sub_self, hΦ_p_0] using (isOpen_upperWedge ρ δ δ_p).mem_nhds hpW)
      obtain ⟨δ_ext, hδ_ext, hball_ext⟩ := Metric.eventually_nhds_iff_ball.mp hevW
      set δ_e : ℝ := min (δ_ext / 2) (ε_p / 2)
      have hδ_e : 0 < δ_e := lt_min (half_pos hδ_ext) (half_pos hε_p)
      let γ_ext : ℝ → ℂ := fun τ => if τ < τ_max then γ_max τ else Φ_p (-((τ - τ_max : ℝ) : ℂ))
      have hdesc_ext : IsDescWedge t (τ_max + δ_e) γ_ext := by
        refine ⟨by linarith, by simp [γ_ext, hτmax_pos, hγmax_desc.2.1], ?_, ?_⟩
        · -- Continuous on `Ico 0 (τ_max + δ_e)` since `γ_max τ = Φ_p (-(τ - τ_max))` on `[τ₁, τ_max)`!
          intro τ hτ
          by_cases hlt : τ < τ_max
          · have hnh : Set.Ico 0 τ_max ∈ 𝓝[Set.Ico 0 (τ_max + δ_e)] τ := by
              rw [mem_nhdsWithin]
              exact ⟨Set.Iio τ_max, isOpen_Iio, hlt, fun u ⟨h1, h2⟩ => ⟨h2.1, h1⟩⟩
            exact ((hγmax_desc.2.2.1 τ ⟨hτ.1, hlt⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnh (fun u hu => by simp [γ_ext, hu.2])) (by simp [γ_ext, hlt])
          · have hnh : Set.Ioo τ₁ (τ_max + δ_e) ∈ 𝓝[Set.Ico 0 (τ_max + δ_e)] τ := by
              rw [mem_nhdsWithin]
              exact ⟨Set.Ioo τ₁ (τ_max + δ_e), isOpen_Ioo, ⟨lt_of_lt_of_le hτ₁_lt (not_lt.mp hlt), hτ.2⟩,
                fun u ⟨h1, _⟩ => h1⟩
            have hc2 : ContinuousOn (fun u : ℝ => Φ_p (-((u - τ_max : ℝ) : ℂ))) (Set.Ioo τ₁ (τ_max + δ_e)) :=
              hΦ_p_d.continuousOn.comp (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).neg.continuousOn
                (fun u hu => by
                  rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_lt]
                  have hde : δ_e ≤ ε_p / 2 := min_le_right _ _
                  constructor <;> linarith [hu.1, hu.2])
            have heq_on : ∀ u ∈ Set.Ioo τ₁ (τ_max + δ_e), γ_ext u = Φ_p (-((u - τ_max : ℝ) : ℂ)) := fun u hu => by
              dsimp [γ_ext]; split_ifs with h1
              · exact hγ_tail_eq u ⟨hu.1.le, h1⟩
              · rfl
            exact ((hc2 τ ⟨lt_of_lt_of_le hτ₁_lt (not_lt.mp hlt), hτ.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnh (fun u hu => heq_on u hu)) (heq_on τ ⟨lt_of_lt_of_le hτ₁_lt (not_lt.mp hlt), hτ.2⟩)
        · intro τ hτ
          dsimp [γ_ext]
          split_ifs with hlt
          · exact hγmax_desc.2.2.2 τ ⟨hτ.1, hlt⟩
          · have hge : τ_max ≤ τ := not_lt.mp hlt
            have hw : -((τ - τ_max : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε_p := by
              rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_lt]
              have hde : δ_e ≤ ε_p / 2 := min_le_right _ _; constructor <;> linarith [hτ.2]
            rcases hΦ_p_prop _ hw with ⟨_, hF_eq, hdne, _⟩
            refine ⟨hball_ext τ (by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]; linarith [min_le_left (δ_ext / 2) (ε_p / 2), hτ.2]),
              ?_, hdne⟩
            rw [hF_eq, hFp_eq, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      have hle_max : τ_max + δ_e ≤ τ_max := le_csSup hS_bdd ⟨γ_ext, hdesc_ext⟩
      linarith
    -- Now check WHICH boundary piece of `upperWedge ρ δ δ_p` contains `p`:
    -- By closure of `upperWedge`: `ρ ≤ ‖p‖ ≤ 8 ρ`, `0 ≤ p.im`, `-‖p‖ * sin δ_p ≤ p.re ≤ ‖p‖ * sin δ`!
    have hp_cl : ρ ≤ ‖p‖ ∧ ‖p‖ ≤ 8 * ρ ∧ 0 ≤ p.im ∧ -(‖p‖ * Real.sin δ_p) ≤ p.re ∧ p.re ≤ ‖p‖ * Real.sin δ := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp hγ_tend_p)
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτmax_pos) (fun τ hτ => (hγmax_desc.2.2.2 τ hτ).1.1.le))
      · exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hγ_tend_p)
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτmax_pos) (fun τ hτ => (hγmax_desc.2.2.2 τ hτ).1.2.1.le))
      · exact ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hγ_tend_p)
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτmax_pos) (fun τ hτ => (hγmax_desc.2.2.2 τ hτ).1.2.2.1.le))
      · have h : (0 : ℝ) ≤ p.re + ‖p‖ * Real.sin δ_p :=
          ge_of_tendsto (b := (0 : ℝ))
            ((Complex.continuous_re.add (continuous_norm.mul (continuous_const (y := Real.sin δ_p)))).continuousAt.tendsto.comp hγ_tend_p)
            (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτmax_pos) (fun τ hτ => by
              dsimp; linarith [(hγmax_desc.2.2.2 τ hτ).1.2.2.2.1]))
        linarith
      · have h : p.re - ‖p‖ * Real.sin δ ≤ (0 : ℝ) :=
          le_of_tendsto (b := (0 : ℝ))
            ((Complex.continuous_re.sub (continuous_norm.mul (continuous_const (y := Real.sin δ)))).continuousAt.tendsto.comp hγ_tend_p)
            (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτmax_pos) (fun τ hτ => by
              dsimp; linarith [(hγmax_desc.2.2.2 τ hτ).1.2.2.2.2]))
        linarith
    -- `p.im > 0` automatically because `ρ ≤ ‖p‖` and `|p.re| ≤ ‖p‖ * sin(2 δ) < ‖p‖ / 2`!
    have hp_im_pos : 0 < p.im := by
      have hre_abs : |p.re| ≤ 2 * δ * ‖p‖ := by
        have hsin1 : Real.sin δ ≤ δ := Real.sin_le hδ_pos.le
        have hsin2 : Real.sin δ_p ≤ 2 * δ := (Real.sin_le (lt_trans hδ_pos hδp_lo).le).trans hδp_hi.le
        rw [abs_le]; constructor <;> nlinarith [hp_cl.1, hp_cl.2.2.2.1, hp_cl.2.2.2.2]
      have hsq : p.re ^ 2 + p.im ^ 2 = ‖p‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hre2 : p.re ^ 2 ≤ (2 * δ * ‖p‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre_abs 2
      have him2 : (1 / 2 : ℝ) * ‖p‖ ^ 2 ≤ p.im ^ 2 := by rw [hδ] at hre2; nlinarith [hp_cl.1]
      nlinarith [hp_cl.2.2.1, hp_cl.1]
    -- Show `‖p‖ = ρ ∨ ‖p‖ = 8 * ρ` (the other two rays are ruled out: right ray by transverse inward flow, left ray by `hno_exit`!):
    have hp_rad : ‖p‖ = ρ ∨ ‖p‖ = 8 * ρ := by
      by_contra hneither
      push_neg at hneither
      have hp_lo : ρ < ‖p‖ := lt_of_le_of_ne hp_cl.1 (Ne.symm hneither.1)
      have hp_hi : ‖p‖ < 8 * ρ := lt_of_le_of_ne hp_cl.2.1 hneither.2
      -- Since `p ∉ upperWedge`, either `p.re = ‖p‖ * sin δ` or `p.re = -(‖p‖ * sin δ_p)`!
      by_cases hright : p.re = ‖p‖ * Real.sin δ
      · -- Right ray `p = ‖p‖ * u_ray`: contradicts inward flow since `γ_max` approached from `p.re < ‖p‖ * sin δ` while `d/dτ(Re γ - ‖γ‖ sin δ)|_{τ_max} < 0`!
        have hp_eq_ray : p = s₀ ‖p‖ := by
          apply Complex.ext
          · simp [s₀, hu_re, hright]
          · simp only [s₀, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hu_im, zero_mul, add_zero]
            have hsq : p.im ^ 2 = (‖p‖ * Real.cos δ) ^ 2 := by
              have h1 : p.re ^ 2 + p.im ^ 2 = ‖p‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
              rw [hright] at h1
              linear_combination h1 - ‖p‖ ^ 2 * Real.sin_sq_add_cos_sq δ
            have hcos_pos : 0 < Real.cos δ := by have := Real.one_sub_sq_div_two_le_cos (x := δ); rw [hδ] at this ⊢; norm_num at this; linarith
            nlinarith [hp_im_pos, mul_pos (lt_trans hρ hp_lo) hcos_pos]
        -- Compute derivative of `φ(τ) := (Φ_p (-(τ - τ_max))).re - ‖Φ_p (-(τ - τ_max))‖ * sin δ` at `τ = τ_max` (`< 0`),
        -- so for `τ < τ_max` close to `τ_max`, `φ(τ) > φ(τ_max) = 0`, contradicting `γ_max τ ∈ upperWedge`!
        have hF_p_ray := hray_w' ‖p‖ ⟨hp_lo.le, hp_hi.le⟩
        change ‖-deriv F_s (s₀ ‖p‖) / F_s (s₀ ‖p‖) - 1‖ ≤ δ / 100 at hF_p_ray
        rw [← hp_eq_ray] at hF_p_ray
        have hd_neg : (F_s p / deriv F_s p).re -
            (Real.sin δ * (F_s p / deriv F_s p).re + Real.cos δ * (F_s p / deriv F_s p).im) * Real.sin δ < 0 := by
          have hw'_ge : (1 / 2 : ℝ) ≤ ‖-deriv F_s p / F_s p‖ := by
            have h1 := norm_sub_norm_le (1 : ℂ) (-deriv F_s p / F_s p)
            rw [norm_sub_rev, norm_one] at h1; rw [hδ] at hF_p_ray; linarith
          have hclose : ‖F_s p / deriv F_s p + 1‖ ≤ δ / 50 := by
            have heq : F_s p / deriv F_s p + 1 = ((-deriv F_s p / F_s p) - 1) / (-deriv F_s p / F_s p) := by
              field_simp [hFp_ne, hdp_ne]; ring
            rw [heq, norm_div]
            exact (div_le_div_of_nonneg_right hF_p_ray (by positivity)).trans (by rw [div_le_iff₀ (by positivity)]; nlinarith [hδ_pos, hw'_ge])
          have hre_le : (F_s p / deriv F_s p).re ≤ -1 + δ / 50 := by
            have h1 := (Complex.abs_re_le_norm (F_s p / deriv F_s p + 1)).trans hclose
            simp only [Complex.add_re, Complex.one_re] at h1; linarith [(abs_le.mp h1).2]
          have him_abs : |(F_s p / deriv F_s p).im| ≤ δ / 50 := by
            simpa using (Complex.abs_im_le_norm (F_s p / deriv F_s p + 1)).trans hclose
          have hsin_le : |Real.sin δ| ≤ δ := (Real.abs_sin_le_abs).trans (by rw [abs_of_pos hδ_pos])
          have hsin2 : Real.sin δ ^ 2 ≤ δ ^ 2 := by nlinarith [abs_le.mp hsin_le]
          have hterm1 : (1 - Real.sin δ ^ 2) * (F_s p / deriv F_s p).re ≤ (1 - δ ^ 2) * (-1 + δ / 50) := by
            rw [hδ] at hsin2 hre_le ⊢; nlinarith
          have hterm2 : -(Real.cos δ * (F_s p / deriv F_s p).im * Real.sin δ) ≤ δ * (δ / 50) := by
            have h1 : |Real.cos δ * (F_s p / deriv F_s p).im * Real.sin δ| ≤ 1 * (δ / 50) * δ := by
              rw [abs_mul, abs_mul]
              exact mul_le_mul (mul_le_mul (Real.abs_cos_le_one δ) him_abs (abs_nonneg _) zero_le_one) hsin_le (abs_nonneg _) (by positivity)
            linarith [(abs_le.mp h1).1]
          rw [hδ] at hterm1 hterm2 ⊢; linarith
        let φ : ℝ → ℝ := fun τ => (Φ_p (-((τ - τ_max : ℝ) : ℂ))).re - ‖Φ_p (-((τ - τ_max : ℝ) : ℂ))‖ * Real.sin δ
        have hφ_deriv : HasDerivAt φ
            ((F_s p / deriv F_s p).re - (Real.sin δ * (F_s p / deriv F_s p).re + Real.cos δ * (F_s p / deriv F_s p).im) * Real.sin δ) τ_max := by
          have hΦ_d0 := (hΦ_p_prop 0 (Metric.mem_ball_self hε_p)).2.2.2
          rw [hΦ_p_0] at hΦ_d0
          have hΦ_d0' : HasDerivAt Φ_p (-F_s p / deriv F_s p) (-((τ_max - τ_max : ℝ) : ℂ)) := by
            simpa [sub_self] using hΦ_d0
          have hlin : HasDerivAt (fun τ : ℝ => -((τ - τ_max : ℝ) : ℂ)) (-1) τ_max := by
            have h := (((hasDerivAt_id τ_max).sub_const τ_max).ofReal_comp).const_mul (-1 : ℂ)
            exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun τ => by simp))).congr_deriv (by simp)
          have hg_d : HasDerivAt (fun τ : ℝ => Φ_p (-((τ - τ_max : ℝ) : ℂ))) (F_s p / deriv F_s p) τ_max := by
            have h1 := (hΦ_d0'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt τ_max hlin
            exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))).congr_deriv (by simp [neg_div])
          have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ_max hg_d
          have him_d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ_max hg_d
          have hsq_d : HasDerivAt (fun τ : ℝ => (Φ_p (-((τ - τ_max : ℝ) : ℂ))).re ^ 2 + (Φ_p (-((τ - τ_max : ℝ) : ℂ))).im ^ 2)
              (2 * p.re * (F_s p / deriv F_s p).re + 2 * p.im * (F_s p / deriv F_s p).im) τ_max := by
            exact ((hre_d.fun_pow 2).fun_add (him_d.fun_pow 2)).congr_deriv (by
              simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
                sub_self, Complex.ofReal_zero, neg_zero, hΦ_p_0]; ring)
          have hp_pos : 0 < ‖p‖ := lt_trans hρ hp_lo
          have hpos0 : p.re ^ 2 + p.im ^ 2 ≠ 0 := by
            rw [show p.re ^ 2 + p.im ^ 2 = ‖p‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
            exact pow_ne_zero 2 hp_pos.ne'
          have hpos0' : (Φ_p (-((τ_max - τ_max : ℝ) : ℂ))).re ^ 2 + (Φ_p (-((τ_max - τ_max : ℝ) : ℂ))).im ^ 2 ≠ 0 := by
            rw [sub_self, Complex.ofReal_zero, neg_zero, hΦ_p_0]; exact hpos0
          have hsqrt_d := (Real.hasDerivAt_sqrt hpos0').comp τ_max hsq_d
          have hp_im_eq : p.im = ‖p‖ * Real.cos δ := by
            calc p.im = (s₀ ‖p‖).im := congrArg Complex.im hp_eq_ray
              _ = ‖p‖ * Real.cos δ := by simp [s₀, hu_im]
          have hnorm_d : HasDerivAt (fun τ : ℝ => ‖Φ_p (-((τ - τ_max : ℝ) : ℂ))‖)
              (Real.sin δ * (F_s p / deriv F_s p).re + Real.cos δ * (F_s p / deriv F_s p).im) τ_max := by
            have hrew : (fun τ : ℝ => ‖Φ_p (-((τ - τ_max : ℝ) : ℂ))‖) =
                fun τ : ℝ => Real.sqrt ((Φ_p (-((τ - τ_max : ℝ) : ℂ))).re ^ 2 + (Φ_p (-((τ - τ_max : ℝ) : ℂ))).im ^ 2) := by
              ext τ; rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
            rw [hrew]; refine hsqrt_d.congr_deriv ?_
            simp only [sub_self, Complex.ofReal_zero, neg_zero, hΦ_p_0]
            rw [show p.re ^ 2 + p.im ^ 2 = ‖p‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring,
              Real.sqrt_sq hp_pos.le, hright, hp_im_eq]
            field_simp [hp_pos.ne']; all_goals ring
          exact hre_d.fun_sub (hnorm_d.mul_const (Real.sin δ))
        have hφ_at : φ τ_max = 0 := by simp [φ, hΦ_p_0, hright]
        have hev_sl := hφ_deriv.tendsto_slope_zero_left.eventually (Iio_mem_nhds hd_neg)
        obtain ⟨h, hh_sl, hh_in⟩ := (hev_sl.and (Ioo_mem_nhdsLT (show -(τ_max - τ₁) < 0 by linarith))).exists
        have hτ_mem : τ_max + h ∈ Set.Ico τ₁ τ_max := ⟨by linarith [hh_in.1], by linarith [hh_in.2]⟩
        simp only [smul_eq_mul, hφ_at, sub_zero] at hh_sl
        -- `h < 0` and `h⁻¹ * φ(τ_max + h) < 0` forces `φ(τ_max + h) > 0`!
        have hφ_pos : 0 < φ (τ_max + h) := by
          have hmul : h * (h⁻¹ * φ (τ_max + h)) = φ (τ_max + h) := by
            rw [← mul_assoc, mul_inv_cancel₀ hh_in.2.ne, one_mul]
          rw [← hmul]; exact mul_pos_of_neg_of_neg hh_in.2 hh_sl
        have hlt_W := (hγmax_desc.2.2.2 (τ_max + h) ⟨lt_of_lt_of_le hτ₁_pos hτ_mem.1, hτ_mem.2⟩).1.2.2.2.2
        rw [hγ_tail_eq (τ_max + h) hτ_mem] at hlt_W
        dsimp [φ] at hφ_pos; linarith
      · -- Left ray `p.re = -(‖p‖ * sin δ_p)`: builds `segP`, contradicting `hno_exit`!
        have hleft : p.re = -(‖p‖ * Real.sin δ_p) := by
          by_contra hne_l
          have h1 : -(‖p‖ * Real.sin δ_p) < p.re := lt_of_le_of_ne hp_cl.2.2.2.1 (Ne.symm hne_l)
          have h2 : p.re < ‖p‖ * Real.sin δ := lt_of_le_of_ne hp_cl.2.2.2.2 hright
          exact hp_not_W ⟨hp_lo, hp_hi, hp_im_pos, h1, h2⟩
        have hp_polar : p = (‖p‖ : ℂ) * Complex.exp (((Real.pi / 2 + δ_p : ℝ) : ℂ) * Complex.I) := by
          have hcos_add : Real.cos (Real.pi / 2 + δ_p) = -Real.sin δ_p := by
            rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
          have hsin_add : Real.sin (Real.pi / 2 + δ_p) = Real.cos δ_p := by
            rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
          apply Complex.ext
          · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
            simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, hcos_add, hleft,
              mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, mul_neg]
          · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
            simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
              Complex.mul_re, Complex.I_re, Complex.I_im,
              hsin_add, mul_one, mul_zero, zero_mul, add_zero, zero_add]
            have hsq : p.im ^ 2 = (‖p‖ * Real.cos δ_p) ^ 2 := by
              have h1 : p.re ^ 2 + p.im ^ 2 = ‖p‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
              rw [hleft] at h1; linear_combination h1 - ‖p‖ ^ 2 * Real.sin_sq_add_cos_sq δ_p
            have hcos_pos : 0 < Real.cos δ_p := by
              have hc := Real.one_sub_sq_div_two_le_cos (x := δ_p)
              rw [hδ] at hδp_hi; nlinarith [hδp_lo, hδ_pos]
            nlinarith [hp_im_pos, mul_pos (lt_trans hρ hp_lo) hcos_pos]
        -- Build `segP : SmoothSeg` with `γ_cl τ := if τ < τ_max then γ_max τ else p`!
        let γ_cl : ℝ → ℂ := fun τ => if τ < τ_max then γ_max τ else p
        let segP : SmoothSeg := {
          a := 0, b := τ_max, hab := hτmax_pos.le,
          γ := γ_cl, γ' := fun τ => F_s (γ_cl τ) / deriv F_s (γ_cl τ),
          hcont := by
            intro τ hτ
            by_cases hlt : τ < τ_max
            · have hnh : Set.Ico 0 τ_max ∈ 𝓝[Set.Icc 0 τ_max] τ := by
                rw [mem_nhdsWithin]
                exact ⟨Set.Iio τ_max, isOpen_Iio, hlt, fun u ⟨h1, h2⟩ => ⟨h2.1, h1⟩⟩
              exact ((hγmax_desc.2.2.1 τ ⟨hτ.1, hlt⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                (Filter.eventually_of_mem hnh (fun u hu => by simp [γ_cl, hu.2])) (by simp [γ_cl, hlt])
            · have heq : τ = τ_max := le_antisymm hτ.2 (not_lt.mp hlt)
              subst heq
              rw [Metric.continuousWithinAt_iff]
              intro ε hε
              obtain ⟨δ₁, hδ₁, hball₁⟩ := (Metric.tendsto_nhds.mp hγ_tend_p ε hε |>
                fun h => (mem_nhdsLT_iff_exists_Ioo_subset' hτmax_pos).mp h)
              refine ⟨τ_max - δ₁, sub_pos.mpr hδ₁, fun u hu hdist => ?_⟩
              simp only [γ_cl, lt_irrefl, ite_false]
              by_cases hu_lt : u < τ_max
              · rw [if_pos hu_lt]
                have hu_gt : δ₁ < u := by
                  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu_lt.le)] at hdist; linarith
                exact hball₁ ⟨hu_gt, hu_lt⟩
              · rw [if_neg hu_lt, dist_self]; exact hε
          hderiv := fun τ hτ => by
            -- Locally `γ_cl u = γ_max u` near `τ ∈ Ioo 0 τ_max` and `γ_max` satisfies `γ'(τ) = F_s(γ τ) / deriv F_s (γ τ)`!
            have hsp := hγmax_desc.2.2.2 τ hτ
            have hFτ : F_s (γ_max τ) ≠ 0 := by
              rw [hsp.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) (hray_Fne t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
            obtain ⟨ε_u, Φ_u, hε_u, _, hΦ_u0, hΦ_uprop, η_u, hη_u, _, huniq_u⟩ :=
              ascLift_local_holomorphic hF_diff (by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hsp.1.2.1 h8ρ) hFτ hsp.2.2
            have hc := hγmax_desc.2.2.1.continuousAt (Ico_mem_nhds hτ.1 hτ.2)
            have hev : γ_cl =ᶠ[𝓝 τ] fun u : ℝ => Φ_u (-((u - τ : ℝ) : ℂ)) := by
              have hcont_w : ContinuousAt (fun u : ℝ => -((u - τ : ℝ) : ℂ)) τ :=
                (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).neg.continuousAt
              filter_upwards [Ioo_mem_nhds hτ.1 hτ.2, hc.eventually (Metric.ball_mem_nhds _ hη_u),
                hcont_w.eventually (by dsimp only; rw [sub_self, Complex.ofReal_zero, neg_zero]; exact Metric.ball_mem_nhds (0 : ℂ) hε_u)] with u hu_Ioo hu_ball hu_w
              rw [show γ_cl u = γ_max u by simp [γ_cl, hu_Ioo.2] ]
              have hFu : F_s (γ_max u) = Complex.exp (-(-((u - τ : ℝ) : ℂ))) * F_s (γ_max τ) := by
                rw [(hγmax_desc.2.2.2 u hu_Ioo).2.1, hsp.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
              exact huniq_u (γ_max u) hu_ball _ hu_w hFu
            have hΦ_d0 := (hΦ_uprop 0 (Metric.mem_ball_self hε_u)).2.2.2
            rw [hΦ_u0] at hΦ_d0
            have hΦ_d0' : HasDerivAt Φ_u (-F_s (γ_max τ) / deriv F_s (γ_max τ)) (-((τ - τ : ℝ) : ℂ)) := by
              simpa [sub_self] using hΦ_d0
            have hlin : HasDerivAt (fun u : ℝ => -((u - τ : ℝ) : ℂ)) (-1) τ := by
              have h := (((hasDerivAt_id τ).sub_const τ).ofReal_comp).const_mul (-1 : ℂ)
              exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun u => by simp))).congr_deriv (by simp)
            have hcomp := (hΦ_d0'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt τ hlin
            refine ((hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))).congr_of_eventuallyEq hev).congr_deriv ?_
            simp [γ_cl, hτ.2, neg_div]
          hcont' := by
            have hcl_c : ContinuousOn γ_cl (Set.Icc 0 τ_max) := by
              -- Same continuity proof:
              intro τ hτ
              by_cases hlt : τ < τ_max
              · have hnh : Set.Ico 0 τ_max ∈ 𝓝[Set.Icc 0 τ_max] τ := by
                  rw [mem_nhdsWithin]
                  exact ⟨Set.Iio τ_max, isOpen_Iio, hlt, fun u ⟨h1, h2⟩ => ⟨h2.1, h1⟩⟩
                exact ((hγmax_desc.2.2.1 τ ⟨hτ.1, hlt⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                  (Filter.eventually_of_mem hnh (fun u hu => by simp [γ_cl, hu.2])) (by simp [γ_cl, hlt])
              · have heq : τ = τ_max := le_antisymm hτ.2 (not_lt.mp hlt)
                subst heq; rw [Metric.continuousWithinAt_iff]; intro ε hε
                obtain ⟨δ₁, hδ₁, hball₁⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hτmax_pos).mp (Metric.tendsto_nhds.mp hγ_tend_p ε hε)
                refine ⟨τ_max - δ₁, sub_pos.mpr hδ₁, fun u hu hdist => ?_⟩
                simp only [γ_cl, lt_irrefl, ite_false]
                by_cases hu_lt : u < τ_max
                · rw [if_pos hu_lt]
                  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu_lt.le)] at hdist
                  exact hball₁ ⟨by linarith, hu_lt⟩
                · rw [if_neg hu_lt, dist_self]; exact hε
            have hcl_in : ∀ τ ∈ Set.Icc 0 τ_max, γ_cl τ ∈ Metric.ball (0 : ℂ) R₀ := fun τ hτ => by
              dsimp [γ_cl]; split_ifs with hlt
              · by_cases h0 : τ = 0
                · subst h0; rw [hγmax_desc.2.1]; rw [Metric.mem_ball, dist_zero_right]; dsimp [s₀]
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]), hu_norm, mul_one]; linarith [ht.2]
                · rw [Metric.mem_ball, dist_zero_right]; exact lt_trans (hγmax_desc.2.2.2 τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm h0), hlt⟩).1.2.1 h8ρ
              · exact hp_ball
            have hcl_dne : ∀ τ ∈ Set.Icc 0 τ_max, deriv F_s (γ_cl τ) ≠ 0 := fun τ hτ => by
              dsimp [γ_cl]; split_ifs with hlt
              · by_cases h0 : τ = 0
                · subst h0; rw [hγmax_desc.2.1]; exact hray_dne t ⟨by linarith [ht.1], by linarith [ht.2]⟩
                · exact (hγmax_desc.2.2.2 τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm h0), hlt⟩).2.2
              · exact hdp_ne
            exact (hF_diff.continuousOn.comp hcl_c hcl_in).div
              (((hF_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn.comp hcl_c hcl_in) hcl_dne }
        exact absurd ⟨t, ‖p‖, segP, ht, ⟨hp_lo, hp_hi⟩, rfl, hτmax_pos,
          by dsimp [segP, SmoothSeg.start, γ_cl]; rw [if_pos hτmax_pos, hγmax_desc.2.1],
          by dsimp [segP, SmoothSeg.stop, γ_cl]; rw [if_neg (lt_irrefl _)]; exact hp_polar,
          fun τ hτ => by simp [segP, γ_cl, hτ.2]; exact (hγmax_desc.2.2.2 τ hτ).1,
          fun τ hτ => by
            dsimp [segP, SmoothSeg.start, γ_cl] at hτ ⊢
            rw [if_pos hτmax_pos, hγmax_desc.2.1]
            split_ifs with hlt
            · by_cases h0 : τ = 0
              · subst h0; rw [hγmax_desc.2.1]
                have hcos_pos : 0 < Real.cos δ := by have := Real.one_sub_sq_div_two_le_cos (x := δ); rw [hδ] at this ⊢; norm_num at this; linarith
                refine ⟨by simp [s₀, hu_im]; nlinarith [ht.1],
                  by dsimp [s₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]), hu_norm, mul_one]; linarith [ht.1],
                  by dsimp [s₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]), hu_norm, mul_one]; linarith [ht.2],
                  by simp, hray_dne t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
              · have hsp := hγmax_desc.2.2.2 τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm h0), hlt⟩
                exact ⟨hsp.1.2.2.1, hsp.1.1, hsp.1.2.1, hsp.2.1, hsp.2.2⟩
            · have heq : τ = τ_max := le_antisymm hτ.2 (not_lt.mp hlt)
              subst heq
              exact ⟨hp_im_pos, hp_lo, hp_hi, hFp_eq, hdp_ne⟩⟩ hno_exit
    -- Since `‖p‖ ∈ {ρ, 8 ρ}` and `‖s₀ t‖ = t ∈ (3 ρ, 5 ρ)`, `‖p - s₀ t‖ ≥ 2 ρ`!
    have hdisp : 2 * ρ ≤ ‖p - s₀ t‖ := by
      have hs₀_n : ‖s₀ t‖ = t := by
        dsimp [s₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]), hu_norm, mul_one]
      rcases hp_rad with hρ_eq | h8_eq
      · have h1 := norm_sub_norm_le (s₀ t) p; rw [norm_sub_rev, hs₀_n, hρ_eq] at h1; linarith [ht.1]
      · have h1 := norm_sub_norm_le p (s₀ t); rw [hs₀_n, h8_eq] at h1; linarith [ht.2]
    -- Pick `τ_a > 0` close to `0` (`‖γ_max τ_a - s₀ t‖ < ρ / 20`) and `τ_b < τ_max` close to `τ_max` (`‖γ_max τ_b - p‖ < ρ / 20`)!
    obtain ⟨τ_a, hτ_a_Ioo, hτ_a_near⟩ : ∃ τ_a ∈ Set.Ioo 0 (τ_max / 2), ‖γ_max τ_a - s₀ t‖ < ρ / 20 := by
      have hc0 := hγmax_desc.2.2.1 0 ⟨le_rfl, hτmax_pos⟩
      obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousWithinAt_iff.mp hc0 (ρ / 20) (by positivity)
      set τ_a := min (δ₁ / 2) (τ_max / 4)
      have hτa_pos : 0 < τ_a := lt_min (half_pos hδ₁) (by positivity)
      have hτa_lt : τ_a < τ_max / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      refine ⟨τ_a, ⟨hτa_pos, hτa_lt⟩, ?_⟩
      have h1 := hball₁ (x := τ_a) ⟨hτa_pos.le, by linarith⟩
        (by rw [Real.dist_eq, sub_zero, abs_of_pos hτa_pos]
            exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁))
      simpa [dist_eq_norm, hγmax_desc.2.1] using h1
    obtain ⟨τ_b, hτ_b_Ioo, hτ_b_near⟩ : ∃ τ_b ∈ Set.Ioo τ_a τ_max, ‖γ_max τ_b - p‖ < ρ / 20 := by
      have hev := (Metric.tendsto_nhds.mp hγ_tend_p (ρ / 20) (by positivity)).and (Ioo_mem_nhdsLT (lt_trans hτ_a_Ioo.2 (half_lt_self hτmax_pos)))
      obtain ⟨τ_b, hb1, hb2⟩ := hev.exists
      exact ⟨τ_b, hb2, by simpa [dist_eq_norm] using hb1⟩
    have htri : ‖p - s₀ t‖ ≤ ‖γ_max τ_b - p‖ + ‖γ_max τ_b - γ_max τ_a‖ + ‖γ_max τ_a - s₀ t‖ := by
      have h1 : p - s₀ t = (p - γ_max τ_b) + (γ_max τ_b - γ_max τ_a) + (γ_max τ_a - s₀ t) := by ring
      rw [h1]
      calc ‖(p - γ_max τ_b) + (γ_max τ_b - γ_max τ_a) + (γ_max τ_a - s₀ t)‖
          ≤ ‖(p - γ_max τ_b) + (γ_max τ_b - γ_max τ_a)‖ + ‖γ_max τ_a - s₀ t‖ := norm_add_le _ _
        _ ≤ ‖p - γ_max τ_b‖ + ‖γ_max τ_b - γ_max τ_a‖ + ‖γ_max τ_a - s₀ t‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = ‖γ_max τ_b - p‖ + ‖γ_max τ_b - γ_max τ_a‖ + ‖γ_max τ_a - s₀ t‖ := by rw [norm_sub_rev]
    exact ⟨τ_max, γ_max, hγmax_desc, hτmax_le,
      fun τ₀ γ' hγ' => ⟨le_csSup hS_bdd ⟨γ', hγ'⟩, hγmax_eq τ₀ γ' hγ'⟩,
      τ_a, ⟨hτ_a_Ioo.1, lt_trans hτ_a_Ioo.2 (half_lt_self hτmax_pos)⟩,
      τ_b, hτ_b_Ioo, by linarith⟩
  -- Step C: Assemble the canonical injective holomorphic flow map `Φ_flow` on the open set `U_flow`!
  choose τ_max γ_of hdesc_of hτmax_le_of hmax_of τ_a_of hτa_of τ_b_of hτb_of hdisp_of using hex_good_rect
  let Y_good : Set ℝ := Set.Ioo y₁ y₂ \ F_bad_set
  let x_start : ∀ y ∈ Y_good, ℝ := fun y hy => (w_ray (t_of y hy.1)).re
  let U_flow : Set ℂ := {w : ℂ | ∃ hy : w.im ∈ Y_good,
    x_start w.im hy - τ_max w.im hy < w.re ∧ w.re < x_start w.im hy}
  let Φ_flow : ℂ → ℂ := fun w =>
    if h : w ∈ U_flow then
      γ_of w.im h.choose (x_start w.im h.choose - w.re)
    else 0
  have hΦ_maps : MapsTo Φ_flow U_flow (upperWedge ρ δ δ_p) := by
    intro w hw
    dsimp only [Φ_flow]; rw [dif_pos hw]
    exact ((hdesc_of w.im hw.choose).2.2.2 _ ⟨by linarith [hw.choose_spec.2], by linarith [hw.choose_spec.1]⟩).1
  have hΦ_F : ∀ w ∈ U_flow, F_s (Φ_flow w) = Complex.exp (-w) := by
    intro w hw
    dsimp only [Φ_flow]; rw [dif_pos hw]
    have hy := hw.choose
    have hsp := (hdesc_of w.im hy).2.2.2 (x_start w.im hy - w.re) ⟨by linarith [hw.choose_spec.2], by linarith [hw.choose_spec.1]⟩
    rw [hsp.2.1, ← hw_ray_exp (t_of w.im hy.1) ⟨(ht_Ioo w.im hy.1).1.le, (ht_Ioo w.im hy.1).2.le⟩, ← Complex.exp_add]
    congr 1
    have hdecomp : w_ray (t_of w.im hy.1) = ((x_start w.im hy : ℝ) : ℂ) + (w.im : ℂ) * Complex.I := by
      have h1 := Complex.re_add_im (w_ray (t_of w.im hy.1))
      dsimp [x_start, y_fn] at ht_eq ⊢; rw [ht_eq w.im hy.1] at h1; exact h1.symm
    have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
    rw [hdecomp]; conv_rhs => rw [hw_eq]
    push_cast; ring
  have hΦ_inj : InjOn Φ_flow U_flow := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hy₁ := hw₁.choose; have hy₂ := hw₂.choose
    set τ₁ := x_start w₁.im hy₁ - w₁.re
    set τ₂ := x_start w₂.im hy₂ - w₂.re
    have hτ₁_Ioo : τ₁ ∈ Set.Ioo 0 (τ_max w₁.im hy₁) := ⟨by linarith [hw₁.choose_spec.2], by linarith [hw₁.choose_spec.1]⟩
    have hτ₂_Ioo : τ₂ ∈ Set.Ioo 0 (τ_max w₂.im hy₂) := ⟨by linarith [hw₂.choose_spec.2], by linarith [hw₂.choose_spec.1]⟩
    dsimp only [Φ_flow] at heq; rw [dif_pos hw₁, dif_pos hw₂] at heq
    -- Ascending lifts `α₁(u) := γ₁(τ₁ - u)` on `[0, τ₁)` and `α₂(u) := γ₂(τ₂ - u)` on `[0, τ₂)` start at the SAME point `s = γ₁ τ₁ = γ₂ τ₂`!
    have hFs_ne : F_s (γ_of w₁.im hy₁ τ₁) ≠ 0 := by
      rw [← show Φ_flow w₁ = γ_of w₁.im hy₁ τ₁ by dsimp only [Φ_flow]; rw [dif_pos hw₁], hΦ_F w₁ hw₁]
      exact Complex.exp_ne_zero _
    let α₁ : ℝ → ℂ := fun u => γ_of w₁.im hy₁ (τ₁ - u)
    let α₂ : ℝ → ℂ := fun u => γ_of w₂.im hy₂ (τ₂ - u)
    have hα₁ : IsAscLift F_s R₀ (γ_of w₁.im hy₁ τ₁) τ₁ α₁ := by
      refine ⟨hτ₁_Ioo.1, by simp [α₁], ?_, fun u hu => ?_⟩
      · exact (hdesc_of w₁.im hy₁).2.2.1.comp (continuous_const.sub continuous_id).continuousOn
          (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1, hτ₁_Ioo.2]⟩)
      · have hsp := (hdesc_of w₁.im hy₁).2.2.2 (τ₁ - u) ⟨by linarith [hu.2], by linarith [hu.1, hτ₁_Ioo.2]⟩
        have hsp0 := (hdesc_of w₁.im hy₁).2.2.2 τ₁ hτ₁_Ioo
        refine ⟨by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hsp.1.2.1 h8ρ, ?_, hsp.2.2⟩
        rw [hsp.2.1, hsp0.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hα₂ : IsAscLift F_s R₀ (γ_of w₁.im hy₁ τ₁) τ₂ α₂ := by
      refine ⟨hτ₂_Ioo.1, by simp only [α₂, sub_zero]; exact heq.symm, ?_, fun u hu => ?_⟩
      · exact (hdesc_of w₂.im hy₂).2.2.1.comp (continuous_const.sub continuous_id).continuousOn
          (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1, hτ₂_Ioo.2]⟩)
      · have hsp := (hdesc_of w₂.im hy₂).2.2.2 (τ₂ - u) ⟨by linarith [hu.2], by linarith [hu.1, hτ₂_Ioo.2]⟩
        have hsp0 := (hdesc_of w₂.im hy₂).2.2.2 τ₂ hτ₂_Ioo
        refine ⟨by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hsp.1.2.1 h8ρ, ?_, hsp.2.2⟩
        rw [heq, hsp.2.1, hsp0.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hagree := ascLift_unique hF_diff hFs_ne hα₁ hα₂
    -- `τ₁ = τ₂` (otherwise e.g. `τ₁ < τ₂` forces `s₀(t₁) = lim_{u ↑ τ₁} α₁(u) = α₂(τ₁) ∈ upperWedge`, impossible since `Re(s₀ t₁) = ‖s₀ t₁‖ sin δ`!)
    have hτ_eq : τ₁ = τ₂ := by
      rcases lt_trichotomy τ₁ τ₂ with hlt | heqτ | hgt
      · exfalso
        have ht1 : Tendsto α₁ (𝓝[<] τ₁) (𝓝 (s₀ (t_of w₁.im hy₁.1))) := by
          have hc0 : Tendsto (γ_of w₁.im hy₁) (𝓝[Set.Ico 0 (τ_max w₁.im hy₁)] 0) (𝓝 (s₀ (t_of w₁.im hy₁.1))) := by
            have h := ((hdesc_of w₁.im hy₁).2.2.1 0 ⟨le_rfl, (hdesc_of w₁.im hy₁).1⟩).tendsto
            rwa [(hdesc_of w₁.im hy₁).2.1] at h
          have hsub_t : Tendsto (fun u : ℝ => τ₁ - u) (𝓝[<] τ₁) (𝓝[≥] (0 : ℝ)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin (fun u hu => by rw [Set.mem_Iio] at hu; rw [Set.mem_Ici]; linarith)⟩
            have h1 : Tendsto (fun u : ℝ => τ₁ - u) (𝓝 τ₁) (𝓝 (τ₁ - τ₁)) := tendsto_const_nhds.sub tendsto_id
            rw [sub_self] at h1
            exact h1.mono_left nhdsWithin_le_nhds
          exact (hc0.mono_left (nhdsWithin_le_iff.mpr (Ico_mem_nhdsGE (hdesc_of w₁.im hy₁).1))).comp hsub_t
        have ht2 : Tendsto α₂ (𝓝[<] τ₁) (𝓝 (α₂ τ₁)) := by
          have hcont2 : ContinuousAt (γ_of w₂.im hy₂) (τ₂ - τ₁) :=
            (hdesc_of w₂.im hy₂).2.2.1.continuousAt (Ico_mem_nhds (by linarith) (by linarith [hτ₁_Ioo.1, hτ₂_Ioo.2]))
          exact (ContinuousAt.comp (g := γ_of w₂.im hy₂) (f := fun u : ℝ => τ₂ - u)
            hcont2 (continuous_const.sub continuous_id).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
        have hEq_lim : s₀ (t_of w₁.im hy₁.1) = α₂ τ₁ :=
          tendsto_nhds_unique ht1 (ht2.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτ₁_Ioo.1)
            (fun u hu => (hagree u ⟨hu.1.le, lt_min hu.2 (lt_trans hu.2 hlt)⟩).symm)))
        have hinW := ((hdesc_of w₂.im hy₂).2.2.2 (τ₂ - τ₁) ⟨by linarith, by linarith [hτ₁_Ioo.1, hτ₂_Ioo.2]⟩).1.2.2.2.2
        rw [show γ_of w₂.im hy₂ (τ₂ - τ₁) = α₂ τ₁ from rfl, ← hEq_lim] at hinW
        have hs₀_eq : (s₀ (t_of w₁.im hy₁.1)).re = ‖s₀ (t_of w₁.im hy₁.1)‖ * Real.sin δ := by
          dsimp [s₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(ht_Ioo w₁.im hy₁.1).1]),
            hu_norm, mul_one]; simp [hu_re]
        linarith
      · exact heqτ
      · exfalso
        have ht2 : Tendsto α₂ (𝓝[<] τ₂) (𝓝 (s₀ (t_of w₂.im hy₂.1))) := by
          have hc0 : Tendsto (γ_of w₂.im hy₂) (𝓝[Set.Ico 0 (τ_max w₂.im hy₂)] 0) (𝓝 (s₀ (t_of w₂.im hy₂.1))) := by
            have h := ((hdesc_of w₂.im hy₂).2.2.1 0 ⟨le_rfl, (hdesc_of w₂.im hy₂).1⟩).tendsto
            rwa [(hdesc_of w₂.im hy₂).2.1] at h
          have hsub_t : Tendsto (fun u : ℝ => τ₂ - u) (𝓝[<] τ₂) (𝓝[≥] (0 : ℝ)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin (fun u hu => by rw [Set.mem_Iio] at hu; rw [Set.mem_Ici]; linarith)⟩
            have h1 : Tendsto (fun u : ℝ => τ₂ - u) (𝓝 τ₂) (𝓝 (τ₂ - τ₂)) := tendsto_const_nhds.sub tendsto_id
            rw [sub_self] at h1
            exact h1.mono_left nhdsWithin_le_nhds
          exact (hc0.mono_left (nhdsWithin_le_iff.mpr (Ico_mem_nhdsGE (hdesc_of w₂.im hy₂).1))).comp hsub_t
        have ht1 : Tendsto α₁ (𝓝[<] τ₂) (𝓝 (α₁ τ₂)) := by
          have hcont1 : ContinuousAt (γ_of w₁.im hy₁) (τ₁ - τ₂) :=
            (hdesc_of w₁.im hy₁).2.2.1.continuousAt (Ico_mem_nhds (by linarith) (by linarith [hτ₂_Ioo.1, hτ₁_Ioo.2]))
          exact (ContinuousAt.comp (g := γ_of w₁.im hy₁) (f := fun u : ℝ => τ₁ - u)
            hcont1 (continuous_const.sub continuous_id).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
        have hEq_lim : s₀ (t_of w₂.im hy₂.1) = α₁ τ₂ :=
          tendsto_nhds_unique ht2 (ht1.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτ₂_Ioo.1)
            (fun u hu => hagree u ⟨hu.1.le, lt_min (lt_trans hu.2 hgt) hu.2⟩)))
        have hinW := ((hdesc_of w₁.im hy₁).2.2.2 (τ₁ - τ₂) ⟨by linarith, by linarith [hτ₂_Ioo.1, hτ₁_Ioo.2]⟩).1.2.2.2.2
        rw [show γ_of w₁.im hy₁ (τ₁ - τ₂) = α₁ τ₂ from rfl, ← hEq_lim] at hinW
        have hs₀_eq : (s₀ (t_of w₂.im hy₂.1)).re = ‖s₀ (t_of w₂.im hy₂.1)‖ * Real.sin δ := by
          dsimp [s₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(ht_Ioo w₂.im hy₂.1).1]),
            hu_norm, mul_one]; simp [hu_re]
        linarith
    -- Since `τ₁ = τ₂`, `s₀(t₁) = lim α₁ = lim α₂ = s₀(t₂)` → `t₁ = t₂` → `w₁.im = w₂.im` → `w₁.re = w₂.re`!
    have hs₀_eq : s₀ (t_of w₁.im hy₁.1) = s₀ (t_of w₂.im hy₂.1) := by
      have ht1 : Tendsto α₁ (𝓝[<] τ₁) (𝓝 (s₀ (t_of w₁.im hy₁.1))) := by
        have hc0 : Tendsto (γ_of w₁.im hy₁) (𝓝[Set.Ico 0 (τ_max w₁.im hy₁)] 0) (𝓝 (s₀ (t_of w₁.im hy₁.1))) := by
          have h := ((hdesc_of w₁.im hy₁).2.2.1 0 ⟨le_rfl, (hdesc_of w₁.im hy₁).1⟩).tendsto
          rwa [(hdesc_of w₁.im hy₁).2.1] at h
        have hsub_t : Tendsto (fun u : ℝ => τ₁ - u) (𝓝[<] τ₁) (𝓝[≥] (0 : ℝ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin (fun u hu => by rw [Set.mem_Iio] at hu; rw [Set.mem_Ici]; linarith)⟩
          have h1 : Tendsto (fun u : ℝ => τ₁ - u) (𝓝 τ₁) (𝓝 (τ₁ - τ₁)) := tendsto_const_nhds.sub tendsto_id
          rw [sub_self] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        exact (hc0.mono_left (nhdsWithin_le_iff.mpr (Ico_mem_nhdsGE (hdesc_of w₁.im hy₁).1))).comp hsub_t
      have ht2 : Tendsto α₂ (𝓝[<] τ₁) (𝓝 (s₀ (t_of w₂.im hy₂.1))) := by
        rw [hτ_eq]
        have hc0 : Tendsto (γ_of w₂.im hy₂) (𝓝[Set.Ico 0 (τ_max w₂.im hy₂)] 0) (𝓝 (s₀ (t_of w₂.im hy₂.1))) := by
          have h := ((hdesc_of w₂.im hy₂).2.2.1 0 ⟨le_rfl, (hdesc_of w₂.im hy₂).1⟩).tendsto
          rwa [(hdesc_of w₂.im hy₂).2.1] at h
        have hsub_t : Tendsto (fun u : ℝ => τ₂ - u) (𝓝[<] τ₂) (𝓝[≥] (0 : ℝ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin (fun u hu => by rw [Set.mem_Iio] at hu; rw [Set.mem_Ici]; linarith)⟩
          have h1 : Tendsto (fun u : ℝ => τ₂ - u) (𝓝 τ₂) (𝓝 (τ₂ - τ₂)) := tendsto_const_nhds.sub tendsto_id
          rw [sub_self] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        exact (hc0.mono_left (nhdsWithin_le_iff.mpr (Ico_mem_nhdsGE (hdesc_of w₂.im hy₂).1))).comp hsub_t
      exact tendsto_nhds_unique ht1 (ht2.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτ₁_Ioo.1)
        (fun u hu => (hagree u ⟨hu.1.le, by rw [← hτ_eq, min_self]; exact hu.2⟩).symm)))
    have ht_eq12 : t_of w₁.im hy₁.1 = t_of w₂.im hy₂.1 := by
      have h1 := congrArg norm hs₀_eq
      dsimp [s₀] at h1
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [(ht_Ioo w₁.im hy₁.1).1]),
        Real.norm_of_nonneg (by linarith [(ht_Ioo w₂.im hy₂.1).1]), hu_norm, mul_one, mul_one] at h1
      exact h1
    have him_eq : w₁.im = w₂.im := by
      rw [← ht_eq w₁.im hy₁.1, ← ht_eq w₂.im hy₂.1, ht_eq12]
    have hre_eq : w₁.re = w₂.re := by
      dsimp [τ₁, τ₂, x_start] at hτ_eq
      rw [ht_eq12] at hτ_eq; linarith
    exact Complex.ext hre_eq him_eq
  exact ⟨{
    w_ray := w_ray
    y₁ := y₁
    y₂ := y₂
    F_bad_set := F_bad_set
    Y_good := Y_good
    t_of := t_of
    τ_max := τ_max
    γ_of := γ_of
    τ_a_of := τ_a_of
    τ_b_of := τ_b_of
    x_start := x_start
    U_flow := U_flow
    Φ_flow := Φ_flow
    hw_ray_eq := rfl
    hw'_cont_ray := hw'_cont_ray
    hw_ray_exp := hw_ray_exp
    hy_mono := hy_mono
    hy₁_eq := rfl
    hy₂_eq := rfl
    hy_span := hy_span
    hray_dne := hray_dne
    hF_bad_fin := hF_bad_fin
    hY_good_eq := rfl
    ht_Ioo := ht_Ioo
    ht_eq := ht_eq
    hx_start_eq := fun _ _ => rfl
    hdesc_of := hdesc_of
    hτmax_le_of := hτmax_le_of
    hmax_of := hmax_of
    hτa_of := hτa_of
    hτb_of := hτb_of
    hdisp_of := hdisp_of
    hU_flow_eq := rfl
    hΦ_flow_eq := fun w hw => by dsimp only [Φ_flow]; rw [dif_pos hw]
    hΦ_outside := fun w hw => by dsimp only [Φ_flow]; rw [dif_neg hw]
    hΦ_maps := hΦ_maps
    hΦ_F := hΦ_F
    hΦ_inj := hΦ_inj
  }⟩

end DualSmale.Proofs
end
end
