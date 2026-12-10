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
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Barrier5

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

set_option maxHeartbeats 3000000 in
/-- **Lemma 6.4, Part 2 (`lem:mark-B`) — Univalent Holomorphic Logarithm `w_B` on `ℬ`:**
    On the extended right sector `Σ_ext = {ρ_in / 2 < ‖s‖ < 2 R₀, ‖s‖ * sin(δ / 2) < s.re}`
    (`δ = 1 / 100`), given `F_s` holomorphic on `B(0, 2 R₀)` with `F_s ≠ 0` and
    `‖(-deriv F_s s / F_s s) - 1‖ ≤ δ / 100` on `Σ_ext`:
    (1) Every ascending trajectory starting in `Σ = rightSector ρ_in R₀ δ` exits `Σ` through
        `{‖s‖ = R₀}` (never hits a zero or critical point, hence `hB_no_zero` holds!);
    (2) There exists a holomorphic logarithm `w_Σ` on `Σ_ext` with `exp(-w_Σ s) = F_s s` and
        `θ ↦ (w_Σ (R₀ * exp(θ * I))).im` strictly increasing on `[-(π/2 - δ), π/2 - δ]`;
    (3) Pulling back `w_Σ` along ascending trajectories defines a **univalent holomorphic map**
        `w_B : ℂ → ℂ` on `ℬ = posPhaseBasin F_s ρ_in R₀ δ` with `exp(-w_B s) = F_s s`,
        `(w_B s).re = -Real.log ‖F_s s‖ > 0`, `deriv w_B s = -deriv F_s s / F_s s`,
        `InjOn w_B ℬ`, and `|(w_B s).im - (w_Σ s_anchor).im| ≤ 4 * R₀` for any anchor `s_anchor ∈ Σ`! -/
theorem lemma_6_4_univalent_log_on_basin
    {F_s : ℂ → ℂ} {ρ_in R₀ δ : ℝ}
    (hρ_in : 0 < ρ_in) (hρR : 2 * ρ_in < R₀) (hδ : δ = 1 / 100)
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 (2 * R₀)))
    (hSig_Fne : ∀ s ∈ rightSector (ρ_in / 2) (2 * R₀) (δ / 2), F_s s ≠ 0)
    (hSig_w' : ∀ s ∈ rightSector (ρ_in / 2) (2 * R₀) (δ / 2),
      ‖(-deriv F_s s / F_s s) - 1‖ ≤ δ / 100)
    (s_anchor : ℂ) (hs_anc : s_anchor ∈ rightSector ρ_in R₀ δ) (hanc_g : ‖F_s s_anchor‖ < 1) (y_anc : ℝ)
    (hanc_exp : Complex.exp (-(((-Real.log ‖F_s s_anchor‖ : ℝ) : ℂ) + (y_anc : ℂ) * Complex.I)) = F_s s_anchor) :
    let ℬ := posPhaseBasin F_s ρ_in R₀ δ
    (∀ s ∈ ℬ, ¬ ∃ (γ : ℝ → ℂ) (q : ℂ), (∀ T > 0, IsAscLift F_s R₀ s T γ) ∧
      q ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s q = 0 ∧ Tendsto γ atTop (𝓝 q)) ∧
    ∃ w_B : ℂ → ℂ,
      DifferentiableOn ℂ w_B ℬ ∧
      InjOn w_B ℬ ∧
      w_B s_anchor = ((-Real.log ‖F_s s_anchor‖ : ℝ) : ℂ) + (y_anc : ℂ) * Complex.I ∧
      (∀ s ∈ ℬ, Complex.exp (-w_B s) = F_s s ∧ (w_B s).re = -Real.log ‖F_s s‖ ∧
        deriv w_B s = -deriv F_s s / F_s s ∧ |(w_B s).im - y_anc| ≤ 6 * R₀) ∧
      (∀ s ∈ rightSector ρ_in R₀ δ, s ∈ ℬ →
        ∀ s' ∈ rightSector ρ_in R₀ δ, s' ∈ ℬ →
        ‖(w_B s' - w_B s) - (s' - s)‖ ≤ (δ / 100) * (‖s'‖ + ‖s‖) * 4) := by
  intro ℬ
  have hδ0 : 0 < δ := by rw [hδ]; norm_num
  have hR₀ : 0 < R₀ := by linarith
  let Sig_ext := rightSector (ρ_in / 2) (2 * R₀) (δ / 2)
  let rect := Set.Ioo (Real.log (ρ_in / 2)) (Real.log (2 * R₀)) ×ℂ
              Set.Ioo (-(Real.pi / 2 - δ / 2)) (Real.pi / 2 - δ / 2)
  have hlog_lt : Real.log (ρ_in / 2) < Real.log (2 * R₀) := Real.log_lt_log (by positivity) (by linarith)
  have hang_lt : -(Real.pi / 2 - δ / 2) < Real.pi / 2 - δ / 2 := by rw [hδ]; linarith [Real.pi_gt_three]
  -- Step 1: Construct global holomorphic logarithm `w_Σ` on `Σ_ext` via `hasNoHoles_rect` + `exists_primitive_of_hasNoHoles`!
  have hexp_maps : MapsTo Complex.exp rect Sig_ext := by
    intro ζ ⟨hre, him⟩
    have hn : ‖Complex.exp ζ‖ = Real.exp ζ.re := Complex.norm_exp ζ
    have hre_e : (Complex.exp ζ).re = Real.exp ζ.re * Real.cos ζ.im := Complex.exp_re ζ
    have hlo : ρ_in / 2 < Real.exp ζ.re := by rw [← Real.exp_log (by positivity : 0 < ρ_in / 2)]; exact Real.exp_lt_exp.mpr hre.1
    have hhi : Real.exp ζ.re < 2 * R₀ := by rw [← Real.exp_log (by positivity : 0 < 2 * R₀)]; exact Real.exp_lt_exp.mpr hre.2
    have hcos_gt : Real.sin (δ / 2) < Real.cos ζ.im := by
      by_cases h0 : 0 ≤ ζ.im
      · have h1 := Real.strictAntiOn_cos ⟨h0, by linarith [him.2]⟩ ⟨by rw [hδ]; linarith [Real.pi_gt_three], by linarith⟩ him.2
        rwa [Real.cos_pi_div_two_sub] at h1
      · rw [← Real.cos_neg]
        have h1 := Real.strictAntiOn_cos (a := -ζ.im) (b := Real.pi / 2 - δ / 2)
          ⟨by linarith, by linarith [him.1]⟩ ⟨by rw [hδ]; linarith [Real.pi_gt_three], by linarith⟩ (by linarith [him.1])
        rwa [Real.cos_pi_div_two_sub] at h1
    exact ⟨by rwa [hn], by rwa [hn], by rw [hn, hre_e]; exact mul_lt_mul_of_pos_left hcos_gt (Real.exp_pos _)⟩
  have hlog_maps : MapsTo Complex.log Sig_ext rect := by
    intro s ⟨hlo, hhi, hre⟩
    have hs_pos : 0 < ‖s‖ := lt_trans (by positivity) hlo
    have hsin_nn : 0 ≤ Real.sin (δ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [hδ]; linarith [Real.pi_gt_three])
    have hs_re_pos : 0 < s.re := lt_of_le_of_lt (mul_nonneg hs_pos.le hsin_nn) hre
    refine ⟨⟨by rw [Complex.log_re]; exact Real.log_lt_log (by positivity) hlo,
             by rw [Complex.log_re]; exact Real.log_lt_log hs_pos hhi⟩, ?_⟩
    rw [Set.mem_preimage, Complex.log_im]
    -- `cos (arg s) = s.re / ‖s‖ > sin (δ / 2) = cos (π/2 - δ/2)` and `|arg s| < π/2`!
    have harg_abs : |Complex.arg s| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs_re_pos)
    have hcos_gt : Real.cos (Real.pi / 2 - δ / 2) < Real.cos (Complex.arg s) := by
      rw [Real.cos_pi_div_two_sub, Complex.cos_arg (norm_ne_zero_iff.mp hs_pos.ne')]
      exact (lt_div_iff₀ hs_pos).mpr (by linarith)
    have hlt_ang : |Complex.arg s| < Real.pi / 2 - δ / 2 := by
      by_contra hge; push_neg at hge
      rw [← Real.cos_abs (Complex.arg s)] at hcos_gt
      have hle := Real.strictAntiOn_cos.antitoneOn ⟨by rw [hδ]; linarith [Real.pi_gt_three], by linarith⟩
        ⟨abs_nonneg _, by linarith [harg_abs, Real.pi_pos]⟩ hge
      linarith
    exact abs_lt.mp hlt_ang
  have hG_diff : DifferentiableOn ℂ (fun ζ => (-deriv F_s (Complex.exp ζ) / F_s (Complex.exp ζ)) * Complex.exp ζ) rect := by
    have hd_diff : DifferentiableOn ℂ (deriv F_s) (Metric.ball 0 (2 * R₀)) :=
      ((hF_diff.analyticOnNhd Metric.isOpen_ball).deriv).differentiableOn
    have hSig_ball : Sig_ext ⊆ Metric.ball (0 : ℂ) (2 * R₀) := fun s hs => by simpa [Metric.mem_ball, dist_zero_right] using hs.2.1
    exact (((hd_diff.comp Complex.differentiable_exp.differentiableOn (hexp_maps.mono_right hSig_ball)).neg.div
      (hF_diff.comp Complex.differentiable_exp.differentiableOn (hexp_maps.mono_right hSig_ball))
      (fun ζ hζ => hSig_Fne _ (hexp_maps hζ)))).mul Complex.differentiable_exp.differentiableOn
  obtain ⟨W_raw, hW_raw⟩ := exists_primitive_of_hasNoHoles (hasNoHoles_rect hlog_lt hang_lt) hG_diff
  -- Normalize `w_Σ(s) := W_raw (Complex.log s) - W_raw (Complex.log s_anchor) + (-log ‖F_s s_anchor‖ + i y_anc)`!
  let w_anc : ℂ := ((-Real.log ‖F_s s_anchor‖ : ℝ) : ℂ) + (y_anc : ℂ) * Complex.I
  let w_Sig : ℂ → ℂ := fun s => W_raw (Complex.log s) - W_raw (Complex.log s_anchor) + w_anc
  have hSig_sub_ext : rightSector ρ_in R₀ δ ⊆ Sig_ext := fun s ⟨h1, h2, h3⟩ => by
    have hsin_lt : Real.sin (δ / 2) < Real.sin δ :=
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by rw [hδ]; linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_pos], by rw [hδ]; linarith [Real.pi_gt_three]⟩ (by linarith)
    exact ⟨by linarith, by linarith, lt_trans (mul_lt_mul_of_pos_left hsin_lt (lt_trans hρ_in h1)) h3⟩
  have hwSig_deriv : ∀ s ∈ Sig_ext, HasDerivAt w_Sig (-deriv F_s s / F_s s) s := by
    intro s hs
    have hs_re_pos : 0 < s.re := lt_of_le_of_lt (mul_nonneg (norm_nonneg s)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [hδ]; linarith [Real.pi_gt_three]))) hs.2.2
    have hlog_d : HasDerivAt Complex.log s⁻¹ s := Complex.hasDerivAt_log (Or.inl hs_re_pos)
    have hW_d := hW_raw (Complex.log s) (hlog_maps hs)
    have hcomp := (hW_d.comp s hlog_d).sub_const (W_raw (Complex.log s_anchor)) |>.add_const w_anc
    refine hcomp.congr_deriv ?_
    have hs_ne : s ≠ 0 := norm_pos_iff.mp (lt_trans (by positivity) hs.1)
    rw [Complex.exp_log hs_ne]; field_simp [hs_ne, hSig_Fne s hs]
  have hwSig_exp : ∀ s ∈ Sig_ext, Complex.exp (-w_Sig s) = F_s s := by
    -- `H(ζ) := F_s (exp ζ) * exp(w_Σ (exp ζ))` has `H' = 0` on convex `rect` and `H (log s_anchor) = 1`!
    let H : ℂ → ℂ := fun ζ => F_s (Complex.exp ζ) * Complex.exp (w_Sig (Complex.exp ζ))
    have hH_d0 : ∀ ζ ∈ rect, HasDerivAt H 0 ζ := by
      intro ζ hζ
      have he_in : Complex.exp ζ ∈ Sig_ext := hexp_maps hζ
      have he_ball : Complex.exp ζ ∈ Metric.ball (0 : ℂ) (2 * R₀) := by simpa [Metric.mem_ball, dist_zero_right] using he_in.2.1
      have h1 : HasDerivAt (fun z => F_s (Complex.exp z)) (deriv F_s (Complex.exp ζ) * Complex.exp ζ) ζ :=
        (hF_diff.differentiableAt (Metric.isOpen_ball.mem_nhds he_ball)).hasDerivAt.comp ζ (Complex.hasDerivAt_exp ζ)
      have h2 : HasDerivAt (fun z => Complex.exp (w_Sig (Complex.exp z)))
          (Complex.exp (w_Sig (Complex.exp ζ)) * ((-deriv F_s (Complex.exp ζ) / F_s (Complex.exp ζ)) * Complex.exp ζ)) ζ :=
        (Complex.hasDerivAt_exp _).comp ζ ((hwSig_deriv _ he_in).comp ζ (Complex.hasDerivAt_exp ζ))
      refine (h1.mul h2).congr_deriv ?_
      field_simp [hSig_Fne _ he_in]; ring
    intro s hs
    have heq : H (Complex.log s) = H (Complex.log s_anchor) :=
      Convex.is_const_of_fderivWithin_eq_zero (convex_reProdIm_Ioo _ _ _ _)
        (fun ζ hζ => (hH_d0 ζ hζ).differentiableAt.differentiableWithinAt)
        (fun ζ hζ => by
          rw [(hH_d0 ζ hζ).hasFDerivAt.hasFDerivWithinAt.fderivWithin ((isOpen_Ioo.reProdIm isOpen_Ioo).uniqueDiffOn ζ hζ)]
          simp)
        (hlog_maps hs) (hlog_maps (hSig_sub_ext hs_anc))
    have hs_ne : s ≠ 0 := norm_pos_iff.mp (lt_trans (by positivity) hs.1)
    have hanc_ne : s_anchor ≠ 0 := norm_pos_iff.mp (lt_trans hρ_in hs_anc.1)
    dsimp [H] at heq
    rw [Complex.exp_log hs_ne, Complex.exp_log hanc_ne] at heq
    have hH_anc : F_s s_anchor * Complex.exp (w_Sig s_anchor) = 1 := by
      dsimp [w_Sig]; rw [sub_self, zero_add, ← hanc_exp, Complex.exp_neg, inv_mul_cancel₀ (Complex.exp_ne_zero _)]
    rw [hH_anc] at heq
    calc Complex.exp (-w_Sig s) = (Complex.exp (w_Sig s))⁻¹ := Complex.exp_neg _
      _ = F_s s := (eq_inv_of_mul_eq_one_right (by rwa [mul_comm])).symm
  -- Step 2: Strict monotonicity of `θ ↦ (w_Σ (R₀ * exp(θ * I))).im` on `[-(π/2 - δ), π/2 - δ]`!
  let α_R : ℝ := Real.pi / 2 - δ
  have houter_mono : StrictMonoOn (fun θ : ℝ => (w_Sig ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im)
      (Set.Icc (-α_R) α_R) := by
    have hmem_ext : ∀ θ ∈ Set.Icc (-α_R) α_R, (R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Sig_ext := fun θ hθ => by
      have hn : ‖(R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = R₀ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR₀.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hre : ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = R₀ * Real.cos θ := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
      have hcos_gt : Real.sin (δ / 2) < Real.cos θ := by
        have hsin_lt : Real.sin (δ / 2) < Real.sin δ :=
          Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by rw [hδ]; linarith [Real.pi_gt_three]⟩
            ⟨by linarith [Real.pi_pos], by rw [hδ]; linarith [Real.pi_gt_three]⟩ (by linarith)
        have hcos_ge : Real.sin δ ≤ Real.cos θ := by
          rw [← Real.cos_abs, ← Real.cos_pi_div_two_sub]
          exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by dsimp [α_R] at hθ; rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, Real.pi_gt_three]⟩
            ⟨by rw [hδ]; linarith [Real.pi_gt_three], by linarith⟩ (abs_le.mpr hθ)
        linarith
      exact ⟨by rw [hn]; linarith, by rw [hn]; linarith, by rw [hn, hre]; exact mul_lt_mul_of_pos_left hcos_gt hR₀⟩
    have hderiv_pos : ∀ θ ∈ Set.Icc (-α_R) α_R,
        0 < (( -deriv F_s ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / F_s ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          ((R₀ : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))).im := by
      intro θ hθ
      set z := (R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hz_ext : z ∈ Sig_ext := hmem_ext θ hθ
      have hw'_est := hSig_w' z hz_ext
      have hrew : ((-deriv F_s z / F_s z) * (z * Complex.I)).im =
          (z * Complex.I).im + (((-deriv F_s z / F_s z) - 1) * (z * Complex.I)).im := by
        rw [← Complex.add_im]; congr 1; ring
      have hmul_eq : (R₀ : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I) = z * Complex.I := by dsimp [z]; ring
      rw [hmul_eq, hrew]
      have h1 : (z * Complex.I).im = R₀ * Real.cos θ := by
        dsimp [z]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
      have h2 : |(((-deriv F_s z / F_s z) - 1) * (z * Complex.I)).im| ≤ (δ / 100) * R₀ := by
        have ha := Complex.abs_im_le_norm (((-deriv F_s z / F_s z) - 1) * (z * Complex.I))
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one,
          show ‖z‖ = R₀ by dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR₀.le, Complex.norm_exp_ofReal_mul_I, mul_one] ] at ha
        exact ha.trans (mul_le_mul_of_nonneg_right hw'_est hR₀.le)
      have hcos_ge : Real.sin δ ≤ Real.cos θ := by
        rw [← Real.cos_abs, ← Real.cos_pi_div_two_sub]
        exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by dsimp [α_R] at hθ; rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, Real.pi_gt_three]⟩
          ⟨by rw [hδ]; linarith [Real.pi_gt_three], by linarith⟩ (abs_le.mpr hθ)
      have hsin_ge : δ / 2 < Real.sin δ := by
        have h1 := Real.sin_gt_sub_cube hδ0
        rw [hδ] at h1 ⊢; linarith
      rw [h1]; nlinarith [(abs_le.mp h2).1, hcos_ge, hsin_ge, hR₀, hδ0]
    intro θ₁ hθ₁ θ₂ hθ₂ hlt
    have hcont : ContinuousOn (fun θ : ℝ => (w_Sig ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im) (Set.Icc θ₁ θ₂) := by
      refine Complex.continuous_im.comp_continuousOn ?_
      have hwSig_c : ContinuousOn w_Sig Sig_ext := fun s hs => (hwSig_deriv s hs).differentiableAt.continuousAt.continuousWithinAt
      exact hwSig_c.comp
        (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).continuousOn
        (fun θ hθ => hmem_ext θ ⟨le_trans hθ₁.1 hθ.1, le_trans hθ.2 hθ₂.2⟩)
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun θ : ℝ => (w_Sig ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im)
      (fun θ => ((-deriv F_s ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / F_s ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
        ((R₀ : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))).im) hlt hcont (fun θ hθ => by
          have hz_ext := hmem_ext θ ⟨le_trans hθ₁.1 hθ.1.le, le_trans hθ.2.le hθ₂.2⟩
          have he_d : HasDerivAt (fun τ : ℝ => (R₀ : ℂ) * Complex.exp ((τ : ℂ) * Complex.I))
              ((R₀ : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) θ := by
            have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ) * Complex.I) Complex.I θ := by
              simpa using (hasDerivAt_id θ).ofReal_comp.mul_const Complex.I
            have h2 := ((Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).comp θ h1).const_mul (R₀ : ℂ)
            exact (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))).congr_deriv (by ring)
          have hw_d := ((hwSig_deriv _ hz_ext).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ he_d
          simpa [Function.comp_def, Complex.imCLM_apply, mul_comm] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hw_d)
    have hpos := hderiv_pos c ⟨le_trans hθ₁.1 hc.1.le, le_trans hc.2.le hθ₂.2⟩
    rw [hmv, div_pos_iff_of_pos_right (sub_pos.mpr hlt)] at hpos
    linarith
  -- Step 3: Every ascending trajectory starting in `Σ = rightSector ρ_in R₀ δ` moves rightward (`Re γ' ≥ 1 - δ / 50`)
  -- and stays in `Σ` until exiting through `{‖s‖ = R₀}` (at a unique time `T_exit ≤ 2 R₀` and point `R₀ e^{i θ_exit}`)!
  have hSig_exit : ∀ s ∈ rightSector ρ_in R₀ δ,
      ∃ (T_e : ℝ) (θ_e : ℝ) (γ : ℝ → ℂ),
        0 < T_e ∧ T_e ≤ 2 * R₀ ∧ θ_e ∈ Set.Ioo (-α_R) α_R ∧
        IsAscLift F_s R₀ s T_e γ ∧
        (∀ t ∈ Set.Ico 0 T_e, γ t ∈ rightSector ρ_in R₀ δ) ∧
        Tendsto γ (𝓝[<] T_e) (𝓝 ((R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I))) ∧
        (w_Sig ((R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I))).im = (w_Sig s).im := by
    intro s hs
    -- Along any ascending lift `γ` staying in `Σ_ext`, `γ'(t) = 1 / w_Σ'(γ t) = 1 + O(δ / 50)`:
    -- (a) `d/dt Re(γ t) ≥ 1 - δ / 50 > 9/10` → time inside `B(0, R₀)` is `≤ 2 R₀`!
    -- (b) `d/dt ‖γ t‖ = (Re(γ) * Re(γ') + Im(γ) * Im(γ')) / ‖γ‖ ≥ sin δ * (1 - δ/50) - δ/50 > 0` → `‖γ t‖` is STRICTLY INCREASING (`> ρ_in`)!
    -- (c) `d/dt (Re(γ) - ‖γ‖ * sin δ) > 0` whenever `Re(γ) = ‖γ‖ * sin δ` → NEVER exits through `arg s = ±α_R`!
    -- (d) `F_s ≠ 0` and `deriv F_s ≠ 0` on `Σ_ext` → maximal lift in `Σ` MUST exit through `{‖s‖ = R₀, |arg| < α_R}`!
    let S_Sig : Set ℝ := {T : ℝ | ∃ γ, IsAscLift F_s R₀ s T γ ∧ ∀ t ∈ Set.Ico 0 T, γ t ∈ rightSector ρ_in R₀ δ}
    have hs_ext : s ∈ Sig_ext := hSig_sub_ext hs
    have hFs_ne : F_s s ≠ 0 := hSig_Fne s hs_ext
    have hds_ne : deriv F_s s ≠ 0 := by
      intro hd0; have h1 := hSig_w' s hs_ext; rw [hd0, neg_zero, zero_div, zero_sub, norm_neg, norm_one, hδ] at h1; norm_num at h1
    have hF_diff_R0 : DifferentiableOn ℂ F_s (Metric.ball 0 R₀) :=
      hF_diff.mono (Metric.ball_subset_ball (by linarith))
    obtain ⟨ε₀, Φ₀, hε₀, hΦ₀_d, hΦ₀_0, hΦ₀_prop, _⟩ :=
      ascLift_local_holomorphic hF_diff_R0 (by rw [Metric.mem_ball, dist_zero_right]; exact hs.2.1) hFs_ne hds_ne
    have hinit_Sig : ∃ T₀ > 0, T₀ ∈ S_Sig := by
      have hΦ₀_c : ContinuousAt Φ₀ ((0 : ℝ) : ℂ) := by
        simpa using hΦ₀_d.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε₀)
      have hc : ContinuousAt (fun t : ℝ => Φ₀ (t : ℂ)) 0 := hΦ₀_c.comp Complex.continuous_ofReal.continuousAt
      obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.eventually_nhds_iff_ball.mp
        (hc.eventually (by dsimp only; rw [Complex.ofReal_zero, hΦ₀_0]; exact (isOpen_rightSector ρ_in R₀ δ).mem_nhds hs))
      set T₀ := min (δ₁ / 2) (ε₀ / 2)
      refine ⟨T₀, lt_min (half_pos hδ₁) (half_pos hε₀), fun t => Φ₀ (t : ℂ), ⟨lt_min (half_pos hδ₁) (half_pos hε₀), by simp [hΦ₀_0],
        hΦ₀_d.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun t ht => by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (by linarith))),
        fun t ht => let h := hΦ₀_prop (t : ℂ) (by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1]; exact lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (by linarith))); ⟨h.1, h.2.1, h.2.2.1⟩⟩,
        fun t ht => hsub t (by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1]; exact lt_of_lt_of_le ht.2 ((min_le_left _ _).trans (by linarith)))⟩
    have hS_ne : S_Sig.Nonempty := let ⟨T₀, _, h⟩ := hinit_Sig; ⟨T₀, h⟩
    have hre_deriv_ge : ∀ z ∈ Sig_ext, (9 / 10 : ℝ) ≤ (-F_s z / deriv F_s z).re ∧ |(-F_s z / deriv F_s z).im| ≤ δ / 50 := by
      intro z hz
      have hw' := hSig_w' z hz
      have hFz : F_s z ≠ 0 := hSig_Fne z hz
      have hdz : deriv F_s z ≠ 0 := by intro h0; rw [h0, neg_zero, zero_div, zero_sub, norm_neg, norm_one, hδ] at hw'; norm_num at hw'
      have hge : (1 / 2 : ℝ) ≤ ‖-deriv F_s z / F_s z‖ := by
        have h1 := norm_sub_norm_le (1 : ℂ) (-deriv F_s z / F_s z); rw [norm_sub_rev, norm_one] at h1; rw [hδ] at hw'; linarith
      have hcl : ‖(-F_s z / deriv F_s z) - 1‖ ≤ δ / 50 := by
        have heq : (-F_s z / deriv F_s z) - 1 = (1 - (-deriv F_s z / F_s z)) / (-deriv F_s z / F_s z) := by field_simp [hFz, hdz]; ring
        rw [heq, norm_div, norm_sub_rev]
        exact (div_le_div_of_nonneg_right hw' (by positivity)).trans (by rw [div_le_iff₀ (by positivity)]; nlinarith [hδ0, hge])
      have h1 := (Complex.abs_re_le_norm _).trans hcl; simp only [Complex.sub_re, Complex.one_re] at h1
      have h2 := (Complex.abs_im_le_norm _).trans hcl; simp only [Complex.sub_im, Complex.one_im, sub_zero] at h2
      rw [hδ] at h1; exact ⟨by linarith [(abs_le.mp h1).1], h2⟩
    have hS_bdd : BddAbove S_Sig := by
      refine ⟨2 * R₀, fun T ⟨γ, hγ, hγSig⟩ => ?_⟩
      by_contra hgt; push_neg at hgt
      -- On `[0, 2 R₀]`, `Re(γ t)` increases at rate `≥ 9/10`, so `Re(γ (2 R₀)) ≥ Re(s) + 1.8 R₀ > R₀`, contradicting `‖γ (2 R₀)‖ < R₀`!
      have hftc : (γ (2 * R₀)).re - (γ 0).re ≥ (9 / 10 : ℝ) * (2 * R₀) := by
        have hcont_re : ContinuousOn (fun t => (γ t).re) (Set.Icc 0 (2 * R₀)) :=
          Complex.continuous_re.comp_continuousOn (hγ.2.2.1.mono (fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hgt⟩))
        obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t => (γ t).re)
          (fun t => (-F_s (γ t) / deriv F_s (γ t)).re) (by linarith) hcont_re
          (fun t ht => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
            (ascLift_hasDerivAt (hF_diff.mono (Metric.ball_subset_ball (by linarith))) hFs_ne hγ ⟨ht.1, lt_trans ht.2 hgt⟩))
        have hge := (hre_deriv_ge (γ c) (hSig_sub_ext (hγSig c ⟨hc.1.le, lt_trans hc.2 hgt⟩))).1
        rw [hmv, le_div_iff₀ (by linarith)] at hge; linarith [sub_zero (2 * R₀)]
      have hs_re_nn : 0 ≤ (γ 0).re := by
        rw [hγ.2.1]; exact le_trans (mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hδ0.le (by rw [hδ]; linarith [Real.pi_gt_three]))) hs.2.2.le
      have hlt_R0 : (γ (2 * R₀)).re < R₀ := lt_of_le_of_lt (Complex.re_le_norm _) (hγSig (2 * R₀) ⟨by linarith, hgt⟩).2.1
      linarith
    set T_e := sSup S_Sig
    have hTe_pos : 0 < T_e := let ⟨T₀, hT₀, hmem⟩ := hinit_Sig; lt_of_lt_of_le hT₀ (le_csSup hS_bdd hmem)
    have hTe_le : T_e ≤ 2 * R₀ := csSup_le hS_ne (fun T ⟨γ, hγ, hγSig⟩ => by
      by_contra hgt; push_neg at hgt
      have hcont_re : ContinuousOn (fun t => (γ t).re) (Set.Icc 0 (2 * R₀)) :=
        Complex.continuous_re.comp_continuousOn (hγ.2.2.1.mono (fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hgt⟩))
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t => (γ t).re)
        (fun t => (-F_s (γ t) / deriv F_s (γ t)).re) (by linarith) hcont_re
        (fun t ht => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
          (ascLift_hasDerivAt (hF_diff.mono (Metric.ball_subset_ball (by linarith))) hFs_ne hγ ⟨ht.1, lt_trans ht.2 hgt⟩))
      have hge := (hre_deriv_ge (γ c) (hSig_sub_ext (hγSig c ⟨hc.1.le, lt_trans hc.2 hgt⟩))).1
      rw [hmv, le_div_iff₀ (by linarith)] at hge
      have hs_re_nn : 0 ≤ (γ 0).re := by
        rw [hγ.2.1]; exact le_trans (mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hδ0.le (by rw [hδ]; linarith [Real.pi_gt_three]))) hs.2.2.le
      have hlt_R0 : (γ (2 * R₀)).re < R₀ := lt_of_le_of_lt (Complex.re_le_norm _) (hγSig (2 * R₀) ⟨by linarith, hgt⟩).2.1
      linarith [sub_zero (2 * R₀)])
    -- Build canonical maximal lift `γ` on `[0, T_e)` in `Σ`!
    have hex_t : ∀ t : ℝ, 0 ≤ t → t < T_e → ∃ T > t, ∃ γ', IsAscLift F_s R₀ s T γ' ∧ ∀ u ∈ Set.Ico 0 T, γ' u ∈ rightSector ρ_in R₀ δ := by
      intro t _ hlt; obtain ⟨T, ⟨γ', h1, h2⟩, hT⟩ := exists_lt_of_lt_csSup hS_ne hlt; exact ⟨T, hT, γ', h1, h2⟩
    let γ : ℝ → ℂ := fun t => if h : 0 ≤ t ∧ t < T_e then (hex_t t h.1 h.2).choose_spec.2.choose t else s
    have hγ_eq' : ∀ T γ', IsAscLift F_s R₀ s T γ' → (∀ u ∈ Set.Ico 0 T, γ' u ∈ rightSector ρ_in R₀ δ) →
        ∀ t ∈ Set.Ico 0 T, γ' t = γ t := by
      intro T γ' h1 h2 t ht
      have hlt : t < T_e := lt_of_lt_of_le ht.2 (le_csSup hS_bdd ⟨γ', h1, h2⟩)
      dsimp [γ]; rw [dif_pos ⟨ht.1, hlt⟩]
      exact ascLift_unique (hF_diff.mono (Metric.ball_subset_ball (by linarith))) hFs_ne h1
        (hex_t t ht.1 hlt).choose_spec.2.choose_spec.1 t ⟨ht.1, lt_min ht.2 (hex_t t ht.1 hlt).choose_spec.1⟩
    have hγ_lift : IsAscLift F_s R₀ s T_e γ ∧ ∀ t ∈ Set.Ico 0 T_e, γ t ∈ rightSector ρ_in R₀ δ := by
      obtain ⟨T₀, hT₀_pos, γ₀, hγ₀, hγ₀Sig⟩ := hinit_Sig
      refine ⟨⟨hTe_pos, (hγ_eq' T₀ γ₀ hγ₀ hγ₀Sig 0 ⟨le_rfl, hT₀_pos⟩).symm.trans hγ₀.2.1, ?_, ?_⟩, ?_⟩
      · intro t ht
        obtain ⟨T, hT, γ', h1, h2⟩ := hex_t t ht.1 ht.2
        have hnh : Set.Ico 0 (min T_e T) ∈ 𝓝[Set.Ico 0 T_e] t := by
          rw [mem_nhdsWithin]; exact ⟨Set.Iio (min T_e T), isOpen_Iio, lt_min ht.2 hT, fun u ⟨a, b⟩ => ⟨b.1, a⟩⟩
        exact ((h1.2.2.1.mono (Set.Ico_subset_Ico_right (min_le_right T_e T)) t ⟨ht.1, lt_min ht.2 hT⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnh (fun u hu => (hγ_eq' T γ' h1 h2 u ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_right _ _)⟩).symm))
          (hγ_eq' T γ' h1 h2 t ⟨ht.1, hT⟩).symm
      · intro t ht
        obtain ⟨T, hT, γ', h1, h2⟩ := hex_t t ht.1 ht.2
        rw [← hγ_eq' T γ' h1 h2 t ⟨ht.1, hT⟩]; exact h1.2.2.2 t ⟨ht.1, hT⟩
      · intro t ht
        obtain ⟨T, hT, γ', h1, h2⟩ := hex_t t ht.1 ht.2
        rw [← hγ_eq' T γ' h1 h2 t ⟨ht.1, hT⟩]; exact h2 t ⟨ht.1, hT⟩
    -- Since `‖γ' t‖ ≤ 2` on `[0, T_e)`, `γ` is 2-Lipschitz on `[0, T_e)`, so `γ` is Cauchy as `t ↑ T_e` and converges to a limit `p ∈ closure Σ`!
    have hγ_lip : ∀ t₁ ∈ Set.Ico 0 T_e, ∀ t₂ ∈ Set.Ico 0 T_e, t₁ ≤ t₂ → ‖γ t₂ - γ t₁‖ ≤ 2 * (t₂ - t₁) := by
      intro t₁ ht₁ t₂ ht₂ hle
      have hcont : ContinuousOn γ (Set.Icc t₁ t₂) := hγ_lift.1.2.2.1.mono (fun t ht => ⟨le_trans ht₁.1 ht.1, lt_of_le_of_lt ht.2 ht₂.2⟩)
      have hd : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt γ (-F_s (γ t) / deriv F_s (γ t)) t := fun t ht =>
        ascLift_hasDerivAt (hF_diff.mono (Metric.ball_subset_ball (by linarith))) hFs_ne hγ_lift.1
          ⟨lt_of_le_of_lt ht₁.1 ht.1, lt_trans ht.2 ht₂.2⟩
      have hbd : ∀ t ∈ Set.Ioo t₁ t₂, ‖-F_s (γ t) / deriv F_s (γ t)‖ ≤ 2 := fun t ht => by
        have hz := hSig_sub_ext (hγ_lift.2 t ⟨le_trans ht₁.1 ht.1.le, lt_trans ht.2 ht₂.2⟩)
        have h1 := hre_deriv_ge (γ t) hz
        -- `‖(-F_s / F_s') - 1‖ ≤ δ / 50` gives `‖-F_s / F_s'‖ ≤ 1 + δ / 50 ≤ 2`!
        have hw' := hSig_w' (γ t) hz
        have hFz := hSig_Fne (γ t) hz
        have hdz : deriv F_s (γ t) ≠ 0 := (hγ_lift.1.2.2.2 t ⟨le_trans ht₁.1 ht.1.le, lt_trans ht.2 ht₂.2⟩).2.2
        have hge : (1 / 2 : ℝ) ≤ ‖-deriv F_s (γ t) / F_s (γ t)‖ := by
          have ha := norm_sub_norm_le (1 : ℂ) (-deriv F_s (γ t) / F_s (γ t)); rw [norm_sub_rev, norm_one] at ha; rw [hδ] at hw'; linarith
        have hcl : ‖(-F_s (γ t) / deriv F_s (γ t)) - 1‖ ≤ δ / 50 := by
          have heq : (-F_s (γ t) / deriv F_s (γ t)) - 1 = (1 - (-deriv F_s (γ t) / F_s (γ t))) / (-deriv F_s (γ t) / F_s (γ t)) := by field_simp [hFz, hdz]; ring
          rw [heq, norm_div, norm_sub_rev]
          exact (div_le_div_of_nonneg_right hw' (by positivity)).trans (by rw [div_le_iff₀ (by positivity)]; nlinarith [hδ0, hge])
        have htri := norm_sub_norm_le (-F_s (γ t) / deriv F_s (γ t)) 1
        rw [norm_one] at htri; rw [hδ] at hcl; linarith
      -- Cleanly via FTC `γ t₂ - γ t₁ = ∫ t in t₁..t₂, -F_s (γ t) / deriv F_s (γ t)`:
      have hcont' : ContinuousOn (fun t => -F_s (γ t) / deriv F_s (γ t)) (Set.Icc t₁ t₂) := by
        have hγ_ball : ∀ t ∈ Set.Icc t₁ t₂, γ t ∈ Metric.ball (0 : ℂ) (2 * R₀) := fun t ht => by
          rw [Metric.mem_ball, dist_zero_right]; linarith [(hγ_lift.2 t ⟨le_trans ht₁.1 ht.1, lt_of_le_of_lt ht.2 ht₂.2⟩).2.1]
        exact (hF_diff.continuousOn.comp hcont hγ_ball).neg.div
          (((hF_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn.comp hcont hγ_ball)
          (fun t ht => (hγ_lift.1.2.2.2 t ⟨le_trans ht₁.1 ht.1, lt_of_le_of_lt ht.2 ht₂.2⟩).2.2)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont hd
        ((hcont'.mono (by rw [Set.uIcc_of_le hle])).intervalIntegrable)
      rw [← hftc]
      have hbi := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂)
        (f := fun t => -F_s (γ t) / deriv F_s (γ t)) (C := 2) (fun t ht => by
        rw [Set.uIoc_of_le hle] at ht
        by_cases ht2 : t = t₂
        · subst ht2
          have hz := hSig_sub_ext (hγ_lift.2 t ⟨le_trans ht₁.1 hle, ht₂.2⟩)
          have hw' := hSig_w' (γ t) hz; have hFz := hSig_Fne (γ t) hz
          have hdz := (hγ_lift.1.2.2.2 t ⟨le_trans ht₁.1 hle, ht₂.2⟩).2.2
          have hge : (1 / 2 : ℝ) ≤ ‖-deriv F_s (γ t) / F_s (γ t)‖ := by
            have ha := norm_sub_norm_le (1 : ℂ) (-deriv F_s (γ t) / F_s (γ t)); rw [norm_sub_rev, norm_one] at ha; rw [hδ] at hw'; linarith
          have hcl : ‖(-F_s (γ t) / deriv F_s (γ t)) - 1‖ ≤ δ / 50 := by
            have heq : (-F_s (γ t) / deriv F_s (γ t)) - 1 = (1 - (-deriv F_s (γ t) / F_s (γ t))) / (-deriv F_s (γ t) / F_s (γ t)) := by field_simp [hFz, hdz]; ring
            rw [heq, norm_div, norm_sub_rev]
            exact (div_le_div_of_nonneg_right hw' (by positivity)).trans (by rw [div_le_iff₀ (by positivity)]; nlinarith [hδ0, hge])
          have htri := norm_sub_norm_le (-F_s (γ t) / deriv F_s (γ t)) 1; rw [norm_one] at htri; rw [hδ] at hcl; linarith
        · exact hbd t ⟨ht.1, lt_of_le_of_ne ht.2 ht2⟩)
      rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hbi
    -- Since `γ` is 2-Lipschitz on `[0, T_e)` and `ℂ` is complete, `∃ p, Tendsto γ (𝓝[<] T_e) (𝓝 p)`!
    have hγ_cauchy : Cauchy (Filter.map γ (𝓝[<] T_e)) := by
      rw [Metric.cauchy_iff]
      haveI : (𝓝[<] T_e).NeBot := nhdsWithin_Iio_neBot (le_refl T_e)
      refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
      refine ⟨γ '' Set.Ioo (max 0 (T_e - ε / 4)) T_e,
        Filter.image_mem_map (Ioo_mem_nhdsLT (show max (0 : ℝ) (T_e - ε / 4) < T_e from max_lt hTe_pos (by linarith))), ?_⟩
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
      rw [dist_eq_norm]
      have ht₁' : t₁ ∈ Set.Ico 0 T_e := ⟨le_trans (le_max_left _ _) ht₁.1.le, ht₁.2⟩
      have ht₂' : t₂ ∈ Set.Ico 0 T_e := ⟨le_trans (le_max_left _ _) ht₂.1.le, ht₂.2⟩
      rcases le_total t₁ t₂ with hle | hle
      · rw [norm_sub_rev]; exact (hγ_lip t₁ ht₁' t₂ ht₂' hle).trans_lt (by linarith [le_max_right (0 : ℝ) (T_e - ε / 4), ht₁.1, ht₂.2])
      · exact (hγ_lip t₂ ht₂' t₁ ht₁' hle).trans_lt (by linarith [le_max_right (0 : ℝ) (T_e - ε / 4), ht₂.1, ht₁.2])
    obtain ⟨p, hp_tend⟩ := CompleteSpace.complete hγ_cauchy
    -- Show `‖γ t‖` is STRICTLY INCREASING on `[0, T_e)` and `(γ t).re - ‖γ t‖ * sin δ` is STRICTLY INCREASING on `[0, T_e)`!
    have hnorm_strict : ∀ t ∈ Set.Ioo 0 T_e, HasDerivAt (fun u => ‖γ u‖)
        (((γ t).re / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).re + ((γ t).im / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).im) t ∧
        0 < ((γ t).re / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).re + ((γ t).im / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).im := by
      intro t ht
      have hγ_d := ascLift_hasDerivAt hF_diff_R0 hFs_ne hγ_lift.1 ht
      have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hγ_d
      have him_d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hγ_d
      have hγSig := hγ_lift.2 t ⟨ht.1.le, ht.2⟩
      have hγ_pos : 0 < ‖γ t‖ := lt_trans hρ_in hγSig.1
      have hsq_d : HasDerivAt (fun u => (γ u).re ^ 2 + (γ u).im ^ 2)
          (2 * (γ t).re * (-F_s (γ t) / deriv F_s (γ t)).re + 2 * (γ t).im * (-F_s (γ t) / deriv F_s (γ t)).im) t := by
        exact ((hre_d.fun_pow 2).fun_add (him_d.fun_pow 2)).congr_deriv
          (by simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply]; ring)
      have hpos0 : (γ t).re ^ 2 + (γ t).im ^ 2 ≠ 0 := by
        rw [show (γ t).re ^ 2 + (γ t).im ^ 2 = ‖γ t‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
        exact pow_ne_zero 2 hγ_pos.ne'
      have hnd : HasDerivAt (fun u => ‖γ u‖)
          (((γ t).re / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).re + ((γ t).im / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).im) t := by
        have hrew : (fun u => ‖γ u‖) = fun u => Real.sqrt ((γ u).re ^ 2 + (γ u).im ^ 2) := by
          ext u; rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
        have hsqrt_d : HasDerivAt (fun u => Real.sqrt ((γ u).re ^ 2 + (γ u).im ^ 2))
            ((2 * Real.sqrt ((γ t).re ^ 2 + (γ t).im ^ 2))⁻¹ *
              (2 * (γ t).re * (-F_s (γ t) / deriv F_s (γ t)).re + 2 * (γ t).im * (-F_s (γ t) / deriv F_s (γ t)).im)) t := by
          simpa [Function.comp_def] using (Real.hasDerivAt_sqrt hpos0).comp t hsq_d
        rw [hrew]; refine hsqrt_d.congr_deriv ?_
        rw [show (γ t).re ^ 2 + (γ t).im ^ 2 = ‖γ t‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring,
          Real.sqrt_sq hγ_pos.le]; field_simp [hγ_pos.ne']; all_goals ring
      refine ⟨hnd, ?_⟩
      have hbd := hre_deriv_ge (γ t) (hSig_sub_ext hγSig)
      have hre_div : Real.sin δ < (γ t).re / ‖γ t‖ := (lt_div_iff₀ hγ_pos).mpr (by linarith [hγSig.2.2])
      have him_div : |(γ t).im / ‖γ t‖| ≤ 1 := by
        rw [abs_div, abs_of_pos hγ_pos]; exact (div_le_one hγ_pos).mpr (Complex.abs_im_le_norm _)
      have hsin_gt : δ / 2 < Real.sin δ := by have := Real.sin_gt_sub_cube hδ0; rw [hδ] at this ⊢; linarith
      have hterm2 : |((γ t).im / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).im| ≤ δ / 50 := by
        rw [abs_mul]; exact (mul_le_mul him_div hbd.2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      linarith [mul_lt_mul_of_pos_right (lt_trans hsin_gt hre_div) (show (0 : ℝ) < 9 / 10 by norm_num),
        mul_le_mul_of_nonneg_left hbd.1 (le_trans (by positivity) (lt_trans hsin_gt hre_div).le), (abs_le.mp hterm2).1]
    have hcone_strict : ∀ t ∈ Set.Ioo 0 T_e,
        0 < (-F_s (γ t) / deriv F_s (γ t)).re -
          (((γ t).re / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).re + ((γ t).im / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).im) * Real.sin δ := by
      intro t ht
      have hγSig := hγ_lift.2 t ⟨ht.1.le, ht.2⟩
      have hγ_pos : 0 < ‖γ t‖ := lt_trans hρ_in hγSig.1
      have hbd := hre_deriv_ge (γ t) (hSig_sub_ext hγSig)
      have hre_div : |(γ t).re / ‖γ t‖| ≤ 1 := by rw [abs_div, abs_of_pos hγ_pos]; exact (div_le_one hγ_pos).mpr (Complex.abs_re_le_norm _)
      have him_div : |(γ t).im / ‖γ t‖| ≤ 1 := by rw [abs_div, abs_of_pos hγ_pos]; exact (div_le_one hγ_pos).mpr (Complex.abs_im_le_norm _)
      have hw' := hSig_w' (γ t) (hSig_sub_ext hγSig)
      have hFz := hSig_Fne (γ t) (hSig_sub_ext hγSig); have hdz := (hγ_lift.1.2.2.2 t ⟨ht.1.le, ht.2⟩).2.2
      have hge : (1 / 2 : ℝ) ≤ ‖-deriv F_s (γ t) / F_s (γ t)‖ := by
        have ha := norm_sub_norm_le (1 : ℂ) (-deriv F_s (γ t) / F_s (γ t)); rw [norm_sub_rev, norm_one] at ha; rw [hδ] at hw'; linarith
      have hre_abs : |(-F_s (γ t) / deriv F_s (γ t)).re| ≤ 2 := by
        have hcl : ‖(-F_s (γ t) / deriv F_s (γ t)) - 1‖ ≤ δ / 50 := by
          have heq : (-F_s (γ t) / deriv F_s (γ t)) - 1 = (1 - (-deriv F_s (γ t) / F_s (γ t))) / (-deriv F_s (γ t) / F_s (γ t)) := by field_simp [hFz, hdz]; ring
          rw [heq, norm_div, norm_sub_rev]
          exact (div_le_div_of_nonneg_right hw' (by positivity)).trans (by rw [div_le_iff₀ (by positivity)]; nlinarith [hδ0, hge])
        have h1 := (Complex.abs_re_le_norm _).trans hcl; simp only [Complex.sub_re, Complex.one_re] at h1
        rw [hδ] at h1; rw [abs_le]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
      have hsum_le : |((γ t).re / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).re + ((γ t).im / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).im| ≤ 3 := by
        calc _ ≤ |((γ t).re / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).re| + |((γ t).im / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).im| := abs_add_le _ _
          _ = |(γ t).re / ‖γ t‖| * |(-F_s (γ t) / deriv F_s (γ t)).re| + |(γ t).im / ‖γ t‖| * |(-F_s (γ t) / deriv F_s (γ t)).im| := by rw [abs_mul, abs_mul]
          _ ≤ 1 * 2 + 1 * (δ / 50) := add_le_add (mul_le_mul hre_div hre_abs (abs_nonneg _) zero_le_one) (mul_le_mul him_div hbd.2 (abs_nonneg _) zero_le_one)
          _ ≤ 3 := by rw [hδ]; norm_num
      have hsin_le : |Real.sin δ| ≤ δ := (Real.abs_sin_le_abs).trans (by rw [abs_of_pos hδ0])
      have hprod : |(((γ t).re / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).re + ((γ t).im / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).im) * Real.sin δ| ≤ 3 * δ := by
        rw [abs_mul]; exact (mul_le_mul hsum_le hsin_le (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      rw [hδ] at hprod ⊢; linarith [hbd.1, (abs_le.mp hprod).2]
    -- Hence `‖s‖ < ‖p‖` and `s.re - ‖s‖ sin δ < p.re - ‖p‖ sin δ`, so `ρ_in < ‖p‖` and `‖p‖ sin δ < p.re`!
    -- Therefore `‖p‖ = R₀` (else `p ∈ rightSector ρ_in R₀ δ` and we could extend `γ` past `T_e`, contradicting maximality of `T_e`!)!
    have hp_norm_gt : ‖s‖ < ‖p‖ := by
      have hge_all : ∀ t ∈ Set.Ioo 0 T_e, ‖s‖ < ‖γ t‖ := fun t ht => by
        obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun u => ‖γ u‖) _ ht.1
          (continuous_norm.comp_continuousOn (hγ_lift.1.2.2.1.mono (fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩)))
          (fun u hu => (hnorm_strict u ⟨hu.1, lt_trans hu.2 ht.2⟩).1)
        have hpos := (hnorm_strict c ⟨hc.1, lt_trans hc.2 ht.2⟩).2
        rw [hmv, hγ_lift.1.2.1, sub_zero, div_pos_iff_of_pos_right ht.1] at hpos; linarith
      have hmid := hge_all (T_e / 2) ⟨half_pos hTe_pos, half_lt_self hTe_pos⟩
      have hmono : ∀ t ∈ Set.Ico (T_e / 2) T_e, ‖γ (T_e / 2)‖ ≤ ‖γ t‖ := fun t ht => by
        rcases eq_or_lt_of_le ht.1 with rfl | hlt
        · exact le_rfl
        · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun u => ‖γ u‖) _ hlt
            (continuous_norm.comp_continuousOn (hγ_lift.1.2.2.1.mono (fun u hu => ⟨le_trans (half_pos hTe_pos).le hu.1, lt_of_le_of_lt hu.2 ht.2⟩)))
            (fun u hu => (hnorm_strict u ⟨lt_trans (half_pos hTe_pos) hu.1, lt_trans hu.2 ht.2⟩).1)
          have hpos := (hnorm_strict c ⟨lt_trans (half_pos hTe_pos) hc.1, lt_trans hc.2 ht.2⟩).2
          rw [hmv, div_pos_iff_of_pos_right (sub_pos.mpr hlt)] at hpos; linarith
      exact lt_of_lt_of_le hmid (ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp hp_tend)
        (Filter.eventually_of_mem (Ico_mem_nhdsLT (half_lt_self hTe_pos)) hmono))
    have hp_cone_gt : ‖p‖ * Real.sin δ < p.re := by
      let φ : ℝ → ℝ := fun u => (γ u).re - ‖γ u‖ * Real.sin δ
      have hφ_pos : ∀ t ∈ Set.Ioo 0 T_e, 0 < φ t := fun t ht => by
        obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope φ _ ht.1
          ((Complex.continuous_re.comp_continuousOn (hγ_lift.1.2.2.1.mono (fun u (hu : u ∈ Set.Icc 0 t) => ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩))).sub
            ((continuous_norm.comp_continuousOn (hγ_lift.1.2.2.1.mono (fun u (hu : u ∈ Set.Icc 0 t) => ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩))).mul continuousOn_const))
          (fun u hu => (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
              (ascLift_hasDerivAt hF_diff_R0 hFs_ne hγ_lift.1 ⟨hu.1, lt_trans hu.2 ht.2⟩)).sub
            ((hnorm_strict u ⟨hu.1, lt_trans hu.2 ht.2⟩).1.mul_const (Real.sin δ)))
        have hpos := hcone_strict c ⟨hc.1, lt_trans hc.2 ht.2⟩
        have hφ0 : 0 < φ 0 := by dsimp [φ]; rw [hγ_lift.1.2.1]; linarith [hs.2.2]
        simp only [Complex.reCLM_apply] at hmv
        rw [hmv, sub_zero, div_pos_iff_of_pos_right ht.1] at hpos; linarith
      have hmid := hφ_pos (T_e / 2) ⟨half_pos hTe_pos, half_lt_self hTe_pos⟩
      have hmono : ∀ t ∈ Set.Ico (T_e / 2) T_e, φ (T_e / 2) ≤ φ t := fun t ht => by
        rcases eq_or_lt_of_le ht.1 with rfl | hlt
        · exact le_rfl
        · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope φ _ hlt
            ((Complex.continuous_re.comp_continuousOn (hγ_lift.1.2.2.1.mono (fun u (hu : u ∈ Set.Icc (T_e / 2) t) => ⟨le_trans (half_pos hTe_pos).le hu.1, lt_of_le_of_lt hu.2 ht.2⟩))).sub
              ((continuous_norm.comp_continuousOn (hγ_lift.1.2.2.1.mono (fun u (hu : u ∈ Set.Icc (T_e / 2) t) => ⟨le_trans (half_pos hTe_pos).le hu.1, lt_of_le_of_lt hu.2 ht.2⟩))).mul continuousOn_const))
            (fun u hu => (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
                (ascLift_hasDerivAt hF_diff_R0 hFs_ne hγ_lift.1 ⟨lt_trans (half_pos hTe_pos) hu.1, lt_trans hu.2 ht.2⟩)).sub
              ((hnorm_strict u ⟨lt_trans (half_pos hTe_pos) hu.1, lt_trans hu.2 ht.2⟩).1.mul_const (Real.sin δ)))
          have hpos := hcone_strict c ⟨lt_trans (half_pos hTe_pos) hc.1, lt_trans hc.2 ht.2⟩
          simp only [Complex.reCLM_apply] at hmv
          rw [hmv, div_pos_iff_of_pos_right (sub_pos.mpr hlt)] at hpos; linarith
      have hlim := ge_of_tendsto (((Complex.continuous_re.sub (continuous_norm.mul continuous_const)).continuousAt.tendsto).comp hp_tend)
        (Filter.eventually_of_mem (Ico_mem_nhdsLT (half_lt_self hTe_pos)) hmono)
      dsimp at hlim; linarith
    have hp_norm_eq : ‖p‖ = R₀ := by
      have hle : ‖p‖ ≤ R₀ := le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hp_tend)
        (Filter.eventually_of_mem (Ico_mem_nhdsLT hTe_pos) (fun t ht => (hγ_lift.2 t ht).2.1.le))
      by_contra hne
      have hlt : ‖p‖ < R₀ := lt_of_le_of_ne hle hne
      have hp_Sig : p ∈ rightSector ρ_in R₀ δ := ⟨lt_trans hs.1 hp_norm_gt, hlt, hp_cone_gt⟩
      -- Extend `γ` past `T_e` inside `rightSector ρ_in R₀ δ`, contradicting maximality of `T_e`!
      have hp_ext := hSig_sub_ext hp_Sig
      have hFp_ne := hSig_Fne p hp_ext
      have hdp_ne : deriv F_s p ≠ 0 := by intro h0; have h1 := hSig_w' p hp_ext; rw [h0, neg_zero, zero_div, zero_sub, norm_neg, norm_one, hδ] at h1; norm_num at h1
      obtain ⟨ε_p, Φ_p, hε_p, hΦ_p_d, hΦ_p_0, hΦ_p_prop, _⟩ :=
        ascLift_local_holomorphic hF_diff_R0 (by rw [Metric.mem_ball, dist_zero_right]; exact hlt) hFp_ne hdp_ne
      have hΦ_p_c : ContinuousAt Φ_p ((0 : ℝ) : ℂ) := by
        simpa using hΦ_p_d.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε_p)
      have hc_p : ContinuousAt (fun t : ℝ => Φ_p (t : ℂ)) 0 := hΦ_p_c.comp Complex.continuous_ofReal.continuousAt
      obtain ⟨δ_e, hδ_e, hδ_sub⟩ := Metric.eventually_nhds_iff_ball.mp
        (hc_p.eventually (by dsimp only; rw [Complex.ofReal_zero, hΦ_p_0]; exact (isOpen_rightSector ρ_in R₀ δ).mem_nhds hp_Sig))
      set η_e := min (δ_e / 2) (ε_p / 2)
      have hηe_pos : 0 < η_e := lt_min (half_pos hδ_e) (half_pos hε_p)
      let γ_ext : ℝ → ℂ := fun t => if t < T_e then γ t else Φ_p ((t - T_e : ℝ) : ℂ)
      have hFp_eq : F_s p = Complex.exp (-(T_e : ℂ)) * F_s s := by
        have hcF := hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))
        exact tendsto_nhds_unique (hcF.tendsto.comp hp_tend)
          ((((Complex.continuous_exp.comp Complex.continuous_ofReal.neg).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
            (Filter.eventually_of_mem (Ico_mem_nhdsLT hTe_pos) (fun t ht => (hγ_lift.1.2.2.2 t ht).2.1.symm)))
      have hext_mem : T_e + η_e ∈ S_Sig := by
        refine ⟨γ_ext, ⟨by linarith, by simp [γ_ext, hTe_pos, hγ_lift.1.2.1], ?_, ?_⟩, ?_⟩
        · intro t ht
          by_cases hlt' : t < T_e
          · have hnh : Set.Ico 0 T_e ∈ 𝓝[Set.Ico 0 (T_e + η_e)] t := by
              rw [mem_nhdsWithin]; exact ⟨Set.Iio T_e, isOpen_Iio, hlt', fun u ⟨a, b⟩ => ⟨b.1, a⟩⟩
            exact ((hγ_lift.1.2.2.1 t ⟨ht.1, hlt'⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnh (fun u hu => by simp [γ_ext, hu.2])) (by simp [γ_ext, hlt'])
          · by_cases heq : t = T_e
            · subst heq; rw [Metric.continuousWithinAt_iff]; intro ε hε
              obtain ⟨d1, hd1, hb1⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hTe_pos).mp (Metric.tendsto_nhds.mp hp_tend ε hε)
              have hc2 : ContinuousOn (fun u : ℝ => Φ_p ((u - T_e : ℝ) : ℂ)) (Set.Ico T_e (T_e + η_e)) :=
                hΦ_p_d.continuousOn.comp (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
                  (fun u hu => by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2, min_le_right (δ_e / 2) (ε_p / 2)])
              obtain ⟨d2, hd2, hb2⟩ := Metric.continuousWithinAt_iff.mp (hc2 T_e ⟨le_rfl, by linarith⟩) ε hε
              refine ⟨min (T_e - d1) d2, lt_min (sub_pos.mpr hd1) hd2, fun u hu hd => ?_⟩
              simp only [γ_ext, lt_irrefl, ite_false, sub_self, Complex.ofReal_zero, hΦ_p_0]
              by_cases hu_lt : u < T_e
              · rw [if_pos hu_lt]; rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu_lt.le)] at hd
                exact hb1 ⟨by linarith [min_le_left (T_e - d1) d2], hu_lt⟩
              · rw [if_neg hu_lt, ← hΦ_p_0]
                simpa [sub_self] using hb2 ⟨not_lt.mp hu_lt, hu.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
            · have hgt : T_e < t := lt_of_le_of_ne (not_lt.mp hlt') (Ne.symm heq)
              have hnh : Set.Ico T_e (T_e + η_e) ∈ 𝓝[Set.Ico 0 (T_e + η_e)] t := by
                rw [mem_nhdsWithin]; exact ⟨Set.Ioi T_e, isOpen_Ioi, hgt, fun u ⟨a, b⟩ => ⟨a.le, b.2⟩⟩
              have hc2 : ContinuousOn (fun u : ℝ => Φ_p ((u - T_e : ℝ) : ℂ)) (Set.Ico T_e (T_e + η_e)) :=
                hΦ_p_d.continuousOn.comp (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
                  (fun u hu => by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2, min_le_right (δ_e / 2) (ε_p / 2)])
              exact ((hc2 t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                (Filter.eventually_of_mem hnh (fun u hu => by simp [γ_ext, not_lt.mpr hu.1])) (by simp [γ_ext, hlt'])
        · intro t ht; dsimp [γ_ext]; split_ifs with hlt'
          · exact hγ_lift.1.2.2.2 t ⟨ht.1, hlt'⟩
          · have hge : T_e ≤ t := not_lt.mp hlt'
            have hw : ((t - T_e : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε_p := by
              rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hge)]
              linarith [ht.2, min_le_right (δ_e / 2) (ε_p / 2)]
            rcases hΦ_p_prop _ hw with ⟨h1, h2, h3, _⟩
            refine ⟨h1, ?_, h3⟩
            rw [h2, hFp_eq, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        · intro t ht; dsimp [γ_ext]; split_ifs with hlt'
          · exact hγ_lift.2 t ⟨ht.1, hlt'⟩
          · have hge : T_e ≤ t := not_lt.mp hlt'
            exact hδ_sub (t - T_e) (by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (sub_nonneg.mpr hge)]; linarith [ht.2, min_le_left (δ_e / 2) (ε_p / 2)])
      linarith [le_csSup hS_bdd hext_mem]
    -- Write `p = R₀ * exp(θ_e * I)` with `θ_e = Complex.arg p ∈ (-α_R, α_R)`, and verify `(w_Σ p).im = (w_Σ s).im`!
    set θ_e := Complex.arg p
    have hp_polar : p = (R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I) := by
      rw [← hp_norm_eq]; exact (Complex.norm_mul_exp_arg_mul_I p).symm
    have hθe_Ioo : θ_e ∈ Set.Ioo (-α_R) α_R := by
      have hp_re_pos : 0 < p.re := lt_of_le_of_lt (mul_nonneg (norm_nonneg p)
        (Real.sin_nonneg_of_nonneg_of_le_pi hδ0.le (by rw [hδ]; linarith [Real.pi_gt_three]))) hp_cone_gt
      have harg_abs : |θ_e| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp_re_pos)
      have hcos_gt : Real.cos α_R < Real.cos θ_e := by
        dsimp [α_R]; rw [Real.cos_pi_div_two_sub, Complex.cos_arg (norm_ne_zero_iff.mp (by rw [hp_norm_eq]; exact hR₀.ne'))]
        exact (lt_div_iff₀ (by rw [hp_norm_eq]; exact hR₀)).mpr (by linarith)
      have hlt_a : |θ_e| < α_R := by
        by_contra hge; push_neg at hge
        rw [← Real.cos_abs θ_e] at hcos_gt
        have hle := Real.strictAntiOn_cos.antitoneOn ⟨by dsimp [α_R]; rw [hδ]; linarith [Real.pi_gt_three], by dsimp [α_R]; linarith⟩
          ⟨abs_nonneg _, by linarith [Real.pi_gt_three, harg_abs]⟩ hge
        linarith
      exact abs_lt.mp hlt_a
    have hw_im_eq : (w_Sig p).im = (w_Sig s).im := by
      -- Along `[0, T_e)`, `t ↦ w_Σ (γ t) - t` has derivative `0`, so `(w_Σ (γ t)).im = (w_Σ s).im`, then let `t ↑ T_e`!
      have hconst_im : ∀ t ∈ Set.Ico 0 T_e, (w_Sig (γ t)).im = (w_Sig s).im := by
        intro t ht
        rcases eq_or_lt_of_le ht.1 with rfl | hpos
        · rw [hγ_lift.1.2.1]
        · have hcont_w : ContinuousOn (fun u => w_Sig (γ u) - (u : ℂ)) (Set.Icc 0 t) := by
            have hwSig_c : ContinuousOn w_Sig Sig_ext := fun z hz => (hwSig_deriv z hz).differentiableAt.continuousAt.continuousWithinAt
            exact (hwSig_c.comp
              (hγ_lift.1.2.2.1.mono (fun u (hu : u ∈ Set.Icc 0 t) => ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩))
              (fun u (hu : u ∈ Set.Icc 0 t) => hSig_sub_ext (hγ_lift.2 u ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩))).sub Complex.continuous_ofReal.continuousOn
          have hd0 : ∀ u ∈ Set.Ioo 0 t, HasDerivAt (fun v => w_Sig (γ v) - (v : ℂ)) 0 u := fun u hu => by
            have hγ_d := ascLift_hasDerivAt hF_diff_R0 hFs_ne hγ_lift.1 ⟨hu.1, lt_trans hu.2 ht.2⟩
            have hw_d := ((hwSig_deriv _ (hSig_sub_ext (hγ_lift.2 u ⟨hu.1.le, lt_trans hu.2 ht.2⟩))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hγ_d
            refine (hw_d.fun_sub (hasDerivAt_id u).ofReal_comp).congr_deriv ?_
            have hF_u := hSig_Fne _ (hSig_sub_ext (hγ_lift.2 u ⟨hu.1.le, lt_trans hu.2 ht.2⟩))
            have hd_u := (hγ_lift.1.2.2.2 u ⟨hu.1.le, lt_trans hu.2 ht.2⟩).2.2
            change (-F_s (γ u) / deriv F_s (γ u)) * (-deriv F_s (γ u) / F_s (γ u)) - 1 = 0
            field_simp [hF_u, hd_u]; all_goals ring
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont_w hd0 (intervalIntegrable_const (μ := volume))
          simp only [intervalIntegral.integral_zero, Complex.ofReal_zero, sub_zero, hγ_lift.1.2.1] at hftc
          have heq : w_Sig (γ t) - (t : ℂ) = w_Sig s := sub_eq_zero.mp hftc.symm
          have him := congrArg Complex.im heq
          simpa using him
      have hp_ext : p ∈ Sig_ext := by
        have hsin_lt : Real.sin (δ / 2) < Real.sin δ :=
          Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by rw [hδ]; linarith [Real.pi_gt_three]⟩
            ⟨by linarith [Real.pi_pos], by rw [hδ]; linarith [Real.pi_gt_three]⟩ (by linarith)
        exact ⟨by rw [hp_norm_eq]; linarith, by rw [hp_norm_eq]; linarith,
          lt_trans (mul_lt_mul_of_pos_left hsin_lt (by rw [hp_norm_eq]; exact hR₀)) hp_cone_gt⟩
      have hc_w := (hwSig_deriv p hp_ext).continuousAt
      exact tendsto_nhds_unique ((Complex.continuous_im.continuousAt.comp hc_w).tendsto.comp hp_tend)
        (tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ico_mem_nhdsLT hTe_pos) (fun t ht => (hconst_im t ht).symm)))
    exact ⟨T_e, θ_e, γ, hTe_pos, hTe_le, hθe_Ioo, hγ_lift.1, hγ_lift.2, hp_polar ▸ hp_tend, hp_polar ▸ hw_im_eq⟩
  -- Step 4: Prove `hB_no_zero` (consequence 1): if `s ∈ ℬ`, its maximal lift enters `Σ` and then exits `B(0, R₀)` in finite time!
  have hB_no_zero : ∀ s ∈ ℬ, ¬ ∃ (γ : ℝ → ℂ) (q : ℂ), (∀ T > 0, IsAscLift F_s R₀ s T γ) ∧
      q ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s q = 0 ∧ Tendsto γ atTop (𝓝 q) := by
    rintro s ⟨_, hFs_ne, _, hreach⟩ ⟨γ, q, hγ_all, hq_ball, hFq, hγ_q⟩
    -- Obtain `t₀ ≥ 0` with `γ t₀ ∈ rightSector ρ_in R₀ δ`!
    obtain ⟨t₀, ht₀_nn, hγt0_Sig⟩ : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ γ t₀ ∈ rightSector ρ_in R₀ δ := by
      rcases hreach with hs_Sig | ⟨T_e, T, γ', hTe_pos, hTe_lt, hγ', hγ'_Sig⟩
      · exact ⟨0, le_rfl, by rw [(hγ_all 1 one_pos).2.1]; exact hs_Sig⟩
      · have hagree := ascLift_unique (hF_diff.mono (Metric.ball_subset_ball (by linarith))) hFs_ne
          hγ' (hγ_all T hγ'.1) T_e ⟨hTe_pos.le, by rw [min_self]; exact hTe_lt⟩
        exact ⟨T_e, hTe_pos.le, hagree ▸ hγ'_Sig⟩
    obtain ⟨T_exit, θ_e, γ_e, hTe_pos, _, _, hγe_lift, _, hγe_tend, _⟩ := hSig_exit (γ t₀) hγt0_Sig
    -- Shifted `u ↦ γ (t₀ + u)` is an `IsAscLift` from `γ t₀` on `[0, T_exit + 1)`, so it agrees with `γ_e` on `[0, T_exit)`!
    have hshift : IsAscLift F_s R₀ (γ t₀) (T_exit + 1) (fun u => γ (t₀ + u)) := by
      have hl := hγ_all (t₀ + T_exit + 2) (by linarith)
      refine ⟨by linarith, by simp, hl.2.2.1.comp (continuous_const.add continuous_id).continuousOn (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩),
        fun u hu => ?_⟩
      have h1 := hl.2.2.2 (t₀ + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h0 := hl.2.2.2 t₀ ⟨ht₀_nn, by linarith⟩
      refine ⟨h1.1, ?_, h1.2.2⟩
      rw [h1.2.1, h0.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hFt0_ne : F_s (γ t₀) ≠ 0 := hSig_Fne _ (hSig_sub_ext hγt0_Sig)
    have hagree := ascLift_unique (hF_diff.mono (Metric.ball_subset_ball (by linarith))) hFt0_ne hγe_lift hshift
    have hlim_eq : γ (t₀ + T_exit) = (R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I) := by
      have hc : ContinuousAt γ (t₀ + T_exit) :=
        (hγ_all (t₀ + T_exit + 2) (by linarith)).2.2.1.continuousAt (Ico_mem_nhds (by linarith) (by linarith))
      have h1 : Tendsto (fun u => γ (t₀ + u)) (𝓝[<] T_exit) (𝓝 (γ (t₀ + T_exit))) :=
        (hc.comp (continuous_const.add continuous_id).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique h1 (hγe_tend.congr' (Filter.eventually_of_mem (Ico_mem_nhdsLT hTe_pos)
        (fun u hu => hagree u ⟨hu.1, lt_min hu.2 (by linarith [hu.2])⟩)))
    have hnorm_in := ((hγ_all (t₀ + T_exit + 2) (by linarith)).2.2.2 (t₀ + T_exit) ⟨by linarith, by linarith⟩).1
    rw [Metric.mem_ball, dist_zero_right, hlim_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR₀.le,
      Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm_in
    exact lt_irrefl R₀ hnorm_in
  -- Step 5: Define `w_B : ℂ → ℂ` on `ℬ` by pulling back `w_Σ` along ascending trajectories!
  have hreach_all : ∀ s ∈ ℬ, ∃ (t_Sig : ℝ) (T : ℝ) (γ : ℝ → ℂ),
      0 ≤ t_Sig ∧ t_Sig < T ∧ IsAscLift F_s R₀ s T γ ∧ γ t_Sig ∈ rightSector ρ_in R₀ δ := by
    intro s hs
    rcases hs.2.2.2 with hs_Sig | ⟨T_e, T, γ, hTe_pos, hTe_lt, hγ, hγ_Sig⟩
    · obtain ⟨T_exit, _, γ_e, hTe_pos, _, _, hγe_lift, _, _, _⟩ := hSig_exit s hs_Sig
      exact ⟨0, T_exit, γ_e, le_rfl, hTe_pos, hγe_lift, by rw [hγe_lift.2.1]; exact hs_Sig⟩
    · exact ⟨T_e, T, γ, hTe_pos.le, hTe_lt, hγ, hγ_Sig⟩
  let w_B : ℂ → ℂ := fun s =>
    if hs : s ∈ ℬ then
      let t_Sig := (hreach_all s hs).choose
      let γ := (hreach_all s hs).choose_spec.choose_spec.choose
      w_Sig (γ t_Sig) - (t_Sig : ℂ)
    else 0
  -- Key invariance: for ANY `s ∈ ℬ` and ANY lift `γ` of `s` with `γ t ∈ Σ`, `w_B s = w_Σ (γ t) - t`!
  have hwB_eq_any : ∀ s ∈ ℬ, ∀ (t T : ℝ) (γ : ℝ → ℂ), 0 ≤ t → t < T →
      IsAscLift F_s R₀ s T γ → γ t ∈ rightSector ρ_in R₀ δ → w_B s = w_Sig (γ t) - (t : ℂ) := by
    intro s hs t T γ ht htT hγ hγSig
    -- Helper: two points `γ t₁, γ t₂ ∈ Σ` on the same ascending lift satisfy `w_Σ (γ t₁) - t₁ = w_Σ (γ t₂) - t₂`!
    -- Indeed, from the smaller time `t₁`, `hΣ_exit (γ t₁)` stays in `Σ` up to exit, and by `ascLift_unique`, `γ` agrees with it,
    -- so `w_Σ (γ u) - u` is constant between `t₁` and `t₂`!
    have hpair : ∀ (t₁ T₁ : ℝ) (γ₁ : ℝ → ℂ) (t₂ T₂ : ℝ) (γ₂ : ℝ → ℂ),
        0 ≤ t₁ → t₁ < T₁ → IsAscLift F_s R₀ s T₁ γ₁ → γ₁ t₁ ∈ rightSector ρ_in R₀ δ →
        0 ≤ t₂ → t₂ < T₂ → IsAscLift F_s R₀ s T₂ γ₂ → γ₂ t₂ ∈ rightSector ρ_in R₀ δ →
        w_Sig (γ₁ t₁) - (t₁ : ℂ) = w_Sig (γ₂ t₂) - (t₂ : ℂ) := by
      intro t₁ T₁ γ₁ t₂ T₂ γ₂ ht₁ ht₁T hγ₁ hSig₁ ht₂ ht₂T hγ₂ hSig₂
      suffices hle_case : ∀ (a Ta : ℝ) (γa : ℝ → ℂ) (b Tb : ℝ) (γb : ℝ → ℂ),
          0 ≤ a → a < Ta → IsAscLift F_s R₀ s Ta γa → γa a ∈ rightSector ρ_in R₀ δ →
          0 ≤ b → b < Tb → IsAscLift F_s R₀ s Tb γb → γb b ∈ rightSector ρ_in R₀ δ →
          a ≤ b → w_Sig (γa a) - (a : ℂ) = w_Sig (γb b) - (b : ℂ) by
        rcases le_total t₁ t₂ with h | h
        · exact hle_case t₁ T₁ γ₁ t₂ T₂ γ₂ ht₁ ht₁T hγ₁ hSig₁ ht₂ ht₂T hγ₂ hSig₂ h
        · exact (hle_case t₂ T₂ γ₂ t₁ T₁ γ₁ ht₂ ht₂T hγ₂ hSig₂ ht₁ ht₁T hγ₁ hSig₁ h).symm
      intro a Ta γa b Tb γb ha haT hγa hSiga hb hbT hγb hSigb hab
      have hagree := ascLift_unique (hF_diff.mono (Metric.ball_subset_ball (by linarith))) hs.2.1 hγa hγb
      have hγb_a : γb a = γa a := (hagree a ⟨ha, lt_min haT (lt_of_le_of_lt hab hbT)⟩).symm
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rw [hγb_a]
      · -- From `γb a ∈ Σ`, `hΣ_exit (γb a)` exits `B(0, R₀)` at `T_exit`, while `u ↦ γb (a + u)` stays in `B(0, R₀)` on `[0, b - a]`,
        -- forcing `b - a < T_exit` and `γb (a + u) ∈ Σ` for ALL `u ∈ [0, b - a]`!
        obtain ⟨T_exit, θ_e, γ_e, hTe_pos, _, _, hγe_lift, hγe_Sig, hγe_tend, _⟩ := hSig_exit (γb a) (hγb_a ▸ hSiga)
        have hshift : IsAscLift F_s R₀ (γb a) (Tb - a) (fun u => γb (a + u)) := by
          refine ⟨by linarith, by simp, hγb.2.2.1.comp (continuous_const.add continuous_id).continuousOn (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩),
            fun u hu => ?_⟩
          have h1 := hγb.2.2.2 (a + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have h0 := hγb.2.2.2 a ⟨ha, lt_trans hlt hbT⟩
          refine ⟨h1.1, ?_, h1.2.2⟩
          rw [h1.2.1, h0.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        have hFba_ne : F_s (γb a) ≠ 0 := hSig_Fne _ (hSig_sub_ext (hγb_a ▸ hSiga))
        have hlt_exit : b - a < T_exit := by
          by_contra hge; push_neg at hge
          have hagree2 := ascLift_unique (hF_diff.mono (Metric.ball_subset_ball (by linarith))) hFba_ne hγe_lift hshift
          have hc : ContinuousAt γb (a + T_exit) :=
            hγb.2.2.1.continuousAt (Ico_mem_nhds (by linarith) (by linarith))
          have hlim : γb (a + T_exit) = (R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I) :=
            tendsto_nhds_unique
              ((ContinuousAt.comp (g := γb) (f := fun u : ℝ => a + u) hc (continuous_const.add continuous_id).continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
              (hγe_tend.congr' (Filter.eventually_of_mem (Ico_mem_nhdsLT hTe_pos) (fun u hu => hagree2 u ⟨hu.1, lt_min hu.2 (by linarith [hu.2])⟩)))
          have hin := (hγb.2.2.2 (a + T_exit) ⟨by linarith, by linarith⟩).1
          rw [Metric.mem_ball, dist_zero_right, hlim, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR₀.le,
            Complex.norm_exp_ofReal_mul_I, mul_one] at hin
          exact lt_irrefl R₀ hin
        have hagree2 := ascLift_unique (hF_diff.mono (Metric.ball_subset_ball (by linarith))) hFba_ne hγe_lift hshift
        have hinSig : ∀ u ∈ Set.Icc 0 (b - a), γb (a + u) ∈ rightSector ρ_in R₀ δ := fun u hu => by
          rw [← hagree2 u ⟨hu.1, lt_min (lt_of_le_of_lt hu.2 hlt_exit) (by linarith [hu.2])⟩]
          exact hγe_Sig u ⟨hu.1, lt_of_le_of_lt hu.2 hlt_exit⟩
        -- FTC on `u ↦ w_Σ (γb (a + u)) - u` on `[0, b - a]`: derivative `0`!
        have hcont_w : ContinuousOn (fun u : ℝ => w_Sig (γb (a + u)) - (u : ℂ)) (Set.Icc 0 (b - a)) := by
          have hwSig_c : ContinuousOn w_Sig Sig_ext := fun z hz => (hwSig_deriv z hz).differentiableAt.continuousAt.continuousWithinAt
          exact (hwSig_c.comp
            (hγb.2.2.1.comp (continuous_const.add continuous_id).continuousOn
              (fun u hu => by dsimp only [Pi.add_apply, id_eq]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩))
            (fun u hu => hSig_sub_ext (hinSig u hu))).sub Complex.continuous_ofReal.continuousOn
        have hd0 : ∀ u ∈ Set.Ioo 0 (b - a), HasDerivAt (fun v : ℝ => w_Sig (γb (a + v)) - (v : ℂ)) 0 u := fun u hu => by
          have hγ_d : HasDerivAt γb (-F_s (γb (a + u)) / deriv F_s (γb (a + u))) (a + u) :=
            ascLift_hasDerivAt (hF_diff.mono (Metric.ball_subset_ball (by linarith))) hs.2.1 hγb ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have hγ_sh : HasDerivAt (fun v : ℝ => γb (a + v)) (-F_s (γb (a + u)) / deriv F_s (γb (a + u))) u := by
            have hadd : HasDerivAt (fun v : ℝ => a + v) 1 u := (hasDerivAt_id u).const_add a
            exact ((hγ_d.hasFDerivAt.comp_hasDerivAt u hadd).congr_of_eventuallyEq
              (Filter.Eventually.of_forall (fun _ => rfl))).congr_deriv (by simp)
          have hw_d := ((hwSig_deriv _ (hSig_sub_ext (hinSig u ⟨hu.1.le, hu.2.le⟩))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hγ_sh
          refine (hw_d.fun_sub (hasDerivAt_id u).ofReal_comp).congr_deriv ?_
          have hFu := hSig_Fne _ (hSig_sub_ext (hinSig u ⟨hu.1.le, hu.2.le⟩))
          have hdu := (hγb.2.2.2 (a + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩).2.2
          change (-F_s (γb (a + u)) / deriv F_s (γb (a + u))) * (-deriv F_s (γb (a + u)) / F_s (γb (a + u))) - 1 = 0
          field_simp [hFu, hdu]; all_goals ring
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (sub_nonneg.mpr hab) hcont_w hd0 (intervalIntegrable_const (μ := volume))
        simp only [intervalIntegral.integral_zero, add_sub_cancel, add_zero, Complex.ofReal_zero, sub_zero] at hftc
        have heq := sub_eq_zero.mp hftc.symm
        rw [hγb_a] at heq; push_cast at heq; linear_combination -heq
    dsimp [w_B]; rw [dif_pos hs]
    exact hpair _ _ _ t T γ (hreach_all s hs).choose_spec.choose_spec.choose_spec.1
      (hreach_all s hs).choose_spec.choose_spec.choose_spec.2.1
      (hreach_all s hs).choose_spec.choose_spec.choose_spec.2.2.1
      (hreach_all s hs).choose_spec.choose_spec.choose_spec.2.2.2 ht htT hγ hγSig
  have hwB_on_Sig : ∀ s ∈ rightSector ρ_in R₀ δ, s ∈ ℬ → w_B s = w_Sig s := fun s hsSig hsB => by
    obtain ⟨T_exit, _, γ_e, hTe_pos, _, _, hγe_lift, _, _, _⟩ := hSig_exit s hsSig
    simpa [hγe_lift.2.1] using hwB_eq_any s hsB 0 T_exit γ_e le_rfl hTe_pos hγe_lift (by rw [hγe_lift.2.1]; exact hsSig)
  -- Verify `exp(-w_B s) = F_s s`, `(w_B s).re = -log ‖F_s s‖`, `DifferentiableOn ℂ w_B ℬ`, `deriv w_B s = -F_s' s / F_s s`, `InjOn w_B ℬ`, and `|Im w_B s - y_anc| ≤ 6 R₀`!
  have hwB_exp : ∀ s ∈ ℬ, Complex.exp (-w_B s) = F_s s := by
    intro s hs
    obtain ⟨t_Sig, T, γ, ht_nn, htT, hγ, hγSig⟩ := hreach_all s hs
    rw [hwB_eq_any s hs t_Sig T γ ht_nn htT hγ hγSig]
    have h1 := hwSig_exp (γ t_Sig) (hSig_sub_ext hγSig)
    have h2 := (hγ.2.2.2 t_Sig ⟨ht_nn, htT⟩).2.1
    calc Complex.exp (-(w_Sig (γ t_Sig) - (t_Sig : ℂ))) = Complex.exp (-w_Sig (γ t_Sig)) * Complex.exp (t_Sig : ℂ) := by
          rw [← Complex.exp_add]; congr 1; ring
      _ = F_s (γ t_Sig) * Complex.exp (t_Sig : ℂ) := by rw [h1]
      _ = (Complex.exp (-(t_Sig : ℂ)) * F_s s) * Complex.exp (t_Sig : ℂ) := by rw [h2]
      _ = F_s s := by rw [mul_right_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have hwB_re : ∀ s ∈ ℬ, (w_B s).re = -Real.log ‖F_s s‖ := fun s hs => by
    have h1 := congrArg (fun z => Real.log ‖z‖) (hwB_exp s hs)
    rw [Complex.norm_exp, Complex.neg_re, Real.log_exp] at h1; linarith
  -- `w_B` is locally holomorphic at EVERY `s₀ ∈ ℬ` with `HasDerivAt w_B (-deriv F_s s₀ / F_s s₀) s₀`:
  have hwB_hasDeriv : ∀ s₀ ∈ ℬ, HasDerivAt w_B (-deriv F_s s₀ / F_s s₀) s₀ := by
    intro s₀ hs₀
    obtain ⟨t_Sig, T, γ, ht_nn, htT, hγ, hγSig⟩ := hreach_all s₀ hs₀
    -- Near `s₀`, `w_loc(s) := w_B s₀ - Complex.log (F_s s / F_s s₀)` satisfies `exp(-w_loc s) = F_s s` and agrees with `w_B`!
    have hF₀_ne : F_s s₀ ≠ 0 := hs₀.2.1
    let w_loc : ℂ → ℂ := fun s => w_B s₀ - Complex.log (F_s s / F_s s₀)
    have hw_loc_d : HasDerivAt w_loc (-deriv F_s s₀ / F_s s₀) s₀ := by
      have hF_d := (hF_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hs₀.1))).hasDerivAt
      have hq_d : HasDerivAt (fun s => F_s s / F_s s₀) (deriv F_s s₀ / F_s s₀) s₀ := hF_d.div_const (F_s s₀)
      have hl_d := (Complex.hasDerivAt_log (Or.inl (by rw [div_self hF₀_ne]; simp : (0 : ℝ) < (F_s s₀ / F_s s₀).re))).comp s₀ hq_d
      refine (hl_d.const_sub (w_B s₀)).congr_deriv ?_
      rw [div_self hF₀_ne]; field_simp [hF₀_ne]; all_goals ring
    -- Show `w_B =ᶠ[𝓝 s₀] w_loc` (since `s ↦ w_B s - w_loc s` is continuous at `s₀` and `2πi ℤ`-valued!):
    -- Wait: to see `w_B` is continuous at `s₀`, use `ascLift_open_reach` (or `hwB_eq_any` on the ball from `ascLift_open_reach`!)
    -- Actually `hwB_eq_any` shows `w_B s = w_Σ (γ_s t_Σ) - t_Σ`, and when `t_Σ > 0`, `ascLift_open_reach` gives `γ_s t_Σ → γ t_Σ`!
    -- Even better: for `s` near `s₀` inside open `ℬ`:
    -- If `s₀ ∈ Σ`: `w_B = w_Σ` on `Σ ∩ ℬ` (open neighborhood of `s₀`!), so `HasDerivAt w_B = HasDerivAt w_Σ` directly!
    -- If `t_Σ > 0`: by `ascLift_open_reach` (Wait: `ascLift_open_reach` gave `γ_s t_Σ ∈ V` for ANY open `V ∋ γ t_Σ` —
    -- take `V = Σ ∩ ball (γ t_Σ) r` where `w_Σ` varies by `< π`! Then `|w_B s - w_B s₀| < π`, while `exp(-(w_B s - w_loc s)) = 1`,
    -- forcing **`w_B s = w_loc s`**!!).
    -- OH!! WHAT A 5-LINE PROOF OF `w_B =ᶠ[𝓝 s₀] w_loc`!!
    by_cases h0 : t_Sig = 0
    · subst h0
      have hs₀_Sig : s₀ ∈ rightSector ρ_in R₀ δ := by rwa [hγ.2.1] at hγSig
      have hnh : rightSector ρ_in R₀ δ ∩ ℬ ∈ 𝓝 s₀ :=
        ((isOpen_rightSector ρ_in R₀ δ).inter (posPhaseBasin_isOpen (hF_diff.mono (Metric.ball_subset_ball (by linarith))))).mem_nhds ⟨hs₀_Sig, hs₀⟩
      exact (hwSig_deriv s₀ (hSig_sub_ext hs₀_Sig)).congr_of_eventuallyEq (Filter.eventually_of_mem hnh (fun s ⟨h1, h2⟩ => hwB_on_Sig s h1 h2))
    · have ht_pos : 0 < t_Sig := lt_of_le_of_ne ht_nn (Ne.symm h0)
      have hc_wSig := (hwSig_deriv (γ t_Sig) (hSig_sub_ext hγSig)).continuousAt
      have hV_open : IsOpen (rightSector ρ_in R₀ δ ∩ w_Sig ⁻¹' Metric.ball (w_Sig (γ t_Sig)) 1) := by
        have hwSig_c : ContinuousOn w_Sig Sig_ext := fun z hz => (hwSig_deriv z hz).continuousAt.continuousWithinAt
        have h1 : IsOpen (Sig_ext ∩ w_Sig ⁻¹' Metric.ball (w_Sig (γ t_Sig)) 1) :=
          hwSig_c.isOpen_inter_preimage
            (isOpen_rightSector (ρ_in / 2) (2 * R₀) (δ / 2)) Metric.isOpen_ball
        have heq : rightSector ρ_in R₀ δ ∩ w_Sig ⁻¹' Metric.ball (w_Sig (γ t_Sig)) 1 =
            rightSector ρ_in R₀ δ ∩ (Sig_ext ∩ w_Sig ⁻¹' Metric.ball (w_Sig (γ t_Sig)) 1) := by
          ext z; exact ⟨fun ⟨a, b⟩ => ⟨a, hSig_sub_ext a, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩
        rw [heq]; exact (isOpen_rightSector ρ_in R₀ δ).inter h1
      obtain ⟨η₁, hη₁, _, hopen⟩ := ascLift_open_reach (hF_diff.mono (Metric.ball_subset_ball (by linarith))) hF₀_ne
        ht_pos htT hγ hV_open ⟨hγSig, Set.mem_preimage.mpr (Metric.mem_ball_self one_pos)⟩
      have hev_loc : ∀ᶠ s in 𝓝 s₀, s ∈ ℬ ∧ s ∈ Metric.ball s₀ η₁ ∧ ‖w_loc s - w_B s₀‖ < 1 := by
        have h1 : ∀ᶠ s in 𝓝 s₀, s ∈ ℬ := (posPhaseBasin_isOpen (hF_diff.mono (Metric.ball_subset_ball (by linarith)))).mem_nhds hs₀
        have h2 : ∀ᶠ s in 𝓝 s₀, s ∈ Metric.ball s₀ η₁ := Metric.ball_mem_nhds s₀ hη₁
        have h3 : ∀ᶠ s in 𝓝 s₀, ‖w_loc s - w_B s₀‖ < 1 := by
          have h0_eq : w_loc s₀ = w_B s₀ := by dsimp [w_loc]; rw [div_self hF₀_ne, Complex.log_one, sub_zero]
          have := hw_loc_d.continuousAt.eventually (by rw [h0_eq]; exact Metric.ball_mem_nhds (w_B s₀) one_pos)
          simpa [Metric.mem_ball, dist_eq_norm] using this
        exact h1.and (h2.and h3)
      refine hw_loc_d.congr_of_eventuallyEq ?_
      filter_upwards [hev_loc] with s ⟨hsB, hs_b, hloc_near⟩
      obtain ⟨T', hT', γ_s, hls, hγs_V⟩ := hopen s hs_b
      have hwBs_eq : w_B s = w_Sig (γ_s t_Sig) - (t_Sig : ℂ) := hwB_eq_any s hsB t_Sig T' γ_s ht_pos.le hT' hls hγs_V.1
      have hwB0_eq : w_B s₀ = w_Sig (γ t_Sig) - (t_Sig : ℂ) := hwB_eq_any s₀ hs₀ t_Sig T γ ht_pos.le htT hγ hγSig
      have hwB_near : ‖w_B s - w_B s₀‖ < 1 := by
        rw [hwBs_eq, hwB0_eq, sub_sub_sub_cancel_right]
        simpa [Metric.mem_ball, dist_eq_norm] using hγs_V.2
      have hexp1 : Complex.exp (w_loc s - w_B s) = 1 := by
        have hwl_exp : Complex.exp (-w_loc s) = F_s s := by
          dsimp [w_loc]; rw [neg_sub, Complex.exp_sub, Complex.exp_log (div_ne_zero hsB.2.1 hF₀_ne),
            show Complex.exp (w_B s₀) = (F_s s₀)⁻¹ by rw [← hwB_exp s₀ hs₀, Complex.exp_neg, inv_inv] ]
          field_simp [hF₀_ne]
        calc Complex.exp (w_loc s - w_B s) = Complex.exp (-w_B s) / Complex.exp (-w_loc s) := by
              rw [← Complex.exp_sub]; congr 1; ring
          _ = F_s s / F_s s := by rw [hwB_exp s hsB, hwl_exp]
          _ = 1 := div_self hsB.2.1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
      have hdist_lt2 : ‖w_loc s - w_B s‖ < 2 := by
        have htri : ‖w_loc s - w_B s‖ ≤ ‖w_loc s - w_B s₀‖ + ‖w_B s - w_B s₀‖ := by
          rw [show w_loc s - w_B s = (w_loc s - w_B s₀) - (w_B s - w_B s₀) by ring]; exact norm_sub_le _ _
        linarith
      rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at hdist_lt2
      have hk0 : k = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        nlinarith [Real.pi_gt_three]
      rw [hk0, Int.cast_zero, zero_mul] at hk
      exact (sub_eq_zero.mp hk).symm
  -- Step 6: Injectivity `InjOn w_B ℬ` via `hΣ_exit` + `houter_mono`!
  have hwB_inj : InjOn w_B ℬ := by
    intro s₁ hs₁ s₂ hs₂ hweq
    -- Both `s₁, s₂` have ascending lifts reaching `Σ` and then exiting `B(0, R₀)` at `R₀ e^{i θ₁}` and `R₀ e^{i θ₂}`
    -- with `(w_Σ (R₀ e^{i θ_j})).im = (w_B s_j).im`, so `θ₁ = θ₂` by `houter_mono`!
    have hex_full : ∀ s ∈ ℬ, ∃ (T_tot : ℝ) (θ_e : ℝ) (γ : ℝ → ℂ),
        0 < T_tot ∧ θ_e ∈ Set.Ioo (-α_R) α_R ∧ IsAscLift F_s R₀ s T_tot γ ∧
        Tendsto γ (𝓝[<] T_tot) (𝓝 ((R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I))) ∧
        (w_Sig ((R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I))).im = (w_B s).im ∧
        (w_Sig ((R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I))).re = (w_B s).re + T_tot := by
      intro s hs
      obtain ⟨t_Sig, T, γ₁, ht_nn, htT, hγ₁, hγ₁Sig⟩ := hreach_all s hs
      obtain ⟨T_e, θ_e, γ₂, hTe_pos, _, hθe, hγ₂, _, hγ₂_tend, hγ₂_im⟩ := hSig_exit (γ₁ t_Sig) hγ₁Sig
      let γ : ℝ → ℂ := fun u => if u < t_Sig then γ₁ u else γ₂ (u - t_Sig)
      have hlg : IsAscLift F_s R₀ s (t_Sig + T_e) γ := by
        refine ⟨by linarith, ?_, ?_, ?_⟩
        · dsimp [γ]; by_cases h0 : (0 : ℝ) < t_Sig
          · rw [if_pos h0]; exact hγ₁.2.1
          · have ht0 : t_Sig = 0 := le_antisymm (not_lt.mp h0) ht_nn; subst ht0; simp [hγ₂.2.1, hγ₁.2.1]
        · have hc1 : ContinuousOn γ₁ (Set.Icc 0 t_Sig) := hγ₁.2.2.1.mono (fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 htT⟩)
          have hc2 : ContinuousOn (fun u : ℝ => γ₂ (u - t_Sig)) (Set.Ico t_Sig (t_Sig + T_e)) :=
            hγ₂.2.2.1.comp (continuous_id.sub continuous_const).continuousOn (fun u hu => ⟨sub_nonneg.mpr hu.1, by linarith [hu.2]⟩)
          intro u hu
          by_cases hlt : u < t_Sig
          · have hnh : Set.Ico 0 t_Sig ∈ 𝓝[Set.Ico 0 (t_Sig + T_e)] u := by
              rw [mem_nhdsWithin]; exact ⟨Set.Iio t_Sig, isOpen_Iio, hlt, fun v ⟨a, b⟩ => ⟨b.1, a⟩⟩
            exact ((hc1.mono Set.Ico_subset_Icc_self u ⟨hu.1, hlt⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnh (fun v hv => by simp [γ, hv.2])) (by simp [γ, hlt])
          · by_cases heq : u = t_Sig
            · subst u; rw [Metric.continuousWithinAt_iff]; intro ε hε
              obtain ⟨d1, hd1, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 t_Sig ⟨ht_nn, le_rfl⟩) ε hε
              obtain ⟨d2, hd2, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 t_Sig ⟨le_rfl, by linarith⟩) ε hε
              refine ⟨min d1 d2, lt_min hd1 hd2, fun v hv hd => ?_⟩
              simp only [γ, lt_irrefl, ite_false, sub_self, hγ₂.2.1]
              by_cases hv_lt : v < t_Sig
              · rw [if_pos hv_lt]; exact hL ⟨hv.1, hv_lt.le⟩ (lt_of_lt_of_le hd (min_le_left _ _))
              · rw [if_neg hv_lt]
                have h1 := hR ⟨not_lt.mp hv_lt, hv.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
                rwa [sub_self, hγ₂.2.1] at h1
            · have hgt : t_Sig < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
              have hnh : Set.Ico t_Sig (t_Sig + T_e) ∈ 𝓝[Set.Ico 0 (t_Sig + T_e)] u := by
                rw [mem_nhdsWithin]; exact ⟨Set.Ioi t_Sig, isOpen_Ioi, hgt, fun v ⟨a, b⟩ => ⟨a.le, b.2⟩⟩
              exact ((hc2 u ⟨hgt.le, hu.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                (Filter.eventually_of_mem hnh (fun v hv => by simp [γ, not_lt.mpr hv.1])) (by simp [γ, hlt])
        · intro u hu; dsimp [γ]; split_ifs with hlt
          · exact hγ₁.2.2.2 u ⟨hu.1, lt_trans hlt htT⟩
          · have hge : t_Sig ≤ u := not_lt.mp hlt
            have h2 := hγ₂.2.2.2 (u - t_Sig) ⟨sub_nonneg.mpr hge, by linarith [hu.2]⟩
            refine ⟨h2.1, ?_, h2.2.2⟩
            rw [h2.2.1, (hγ₁.2.2.2 t_Sig ⟨ht_nn, htT⟩).2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      have htend : Tendsto γ (𝓝[<] (t_Sig + T_e)) (𝓝 ((R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I))) := by
        have hsub_t : Tendsto (fun u : ℝ => u - t_Sig) (𝓝[<] (t_Sig + T_e)) (𝓝[<] T_e) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin (fun u hu => by rw [Set.mem_Iio] at hu ⊢; linarith)⟩
          have h1 : Tendsto (fun u : ℝ => u - t_Sig) (𝓝 (t_Sig + T_e)) (𝓝 ((t_Sig + T_e) - t_Sig)) :=
            tendsto_id.sub tendsto_const_nhds
          rw [add_sub_cancel_left] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        exact (hγ₂_tend.comp hsub_t).congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT (show t_Sig < t_Sig + T_e by linarith))
          (fun u hu => by simp [γ, not_lt.mpr hu.1.le]))
      have him_eq : (w_Sig ((R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I))).im = (w_B s).im := by
        rw [hγ₂_im, hwB_eq_any s hs t_Sig T γ₁ ht_nn htT hγ₁ hγ₁Sig]; simp
      have hre_eq : (w_Sig ((R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I))).re = (w_B s).re + (t_Sig + T_e) := by
        -- From `exp(-w_Σ p) = F_s p = exp(-(t_Σ + T_e)) * F_s s`!
        have hp_ext : (R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I) ∈ Sig_ext := by
          have hn : ‖(R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I)‖ = R₀ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR₀.le, Complex.norm_exp_ofReal_mul_I, mul_one]
          have hre_p : ((R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I)).re = R₀ * Real.cos θ_e := by
            rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
            simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
          have hcos_gt : Real.sin (δ / 2) < Real.cos θ_e := by
            have hsin_lt : Real.sin (δ / 2) < Real.sin δ :=
              Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by rw [hδ]; linarith [Real.pi_gt_three]⟩
                ⟨by linarith [Real.pi_pos], by rw [hδ]; linarith [Real.pi_gt_three]⟩ (by linarith)
            have hcos_ge : Real.sin δ ≤ Real.cos θ_e := by
              rw [← Real.cos_abs, ← Real.cos_pi_div_two_sub]
              exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by dsimp [α_R] at hθe; rw [abs_le]; constructor <;> linarith [hθe.1, hθe.2, Real.pi_gt_three]⟩
                ⟨by rw [hδ]; linarith [Real.pi_gt_three], by linarith⟩ (abs_le.mpr ⟨hθe.1.le, hθe.2.le⟩)
            linarith
          exact ⟨by rw [hn]; linarith, by rw [hn]; linarith, by rw [hn, hre_p]; exact mul_lt_mul_of_pos_left hcos_gt hR₀⟩
        have hFp_eq : F_s ((R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I)) = Complex.exp (-((t_Sig + T_e : ℝ) : ℂ)) * F_s s := by
          have hcF : ContinuousAt F_s ((R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I)) :=
            hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hp_ext.2.1))
          exact tendsto_nhds_unique (hcF.tendsto.comp htend)
            ((((Complex.continuous_exp.comp Complex.continuous_ofReal.neg).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
              (Filter.eventually_of_mem (Ico_mem_nhdsLT (by linarith)) (fun u hu => (hlg.2.2.2 u hu).2.1.symm)))
        have h1 := congrArg (fun z => Real.log ‖z‖) (hwSig_exp _ hp_ext)
        rw [Complex.norm_exp, Complex.neg_re, Real.log_exp, hFp_eq, norm_mul, Complex.norm_exp, Complex.neg_re,
          Complex.ofReal_re, Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hs.2.1), Real.log_exp] at h1
        rw [hwB_re s hs]; linarith
      exact ⟨t_Sig + T_e, θ_e, γ, by linarith, hθe, hlg, htend, him_eq, hre_eq⟩
    obtain ⟨T₁, θ₁, γ₁, hT₁, hθ₁, hγ₁, htend₁, him₁, hre₁⟩ := hex_full s₁ hs₁
    obtain ⟨T₂, θ₂, γ₂, hT₂, hθ₂, hγ₂, htend₂, him₂, hre₂⟩ := hex_full s₂ hs₂
    have hθ_eq : θ₁ = θ₂ := by
      have him_eq : (w_Sig ((R₀ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I))).im =
          (w_Sig ((R₀ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I))).im := by rw [him₁, him₂, hweq]
      exact houter_mono.injOn ⟨hθ₁.1.le, hθ₁.2.le⟩ ⟨hθ₂.1.le, hθ₂.2.le⟩ him_eq
    subst hθ_eq
    have hT_eq : T₁ = T₂ := by
      have hre_eq : (w_B s₁).re = (w_B s₂).re := congrArg Complex.re hweq
      linarith
    subst hT_eq
    -- Reverse both trajectories from the SAME exit point `p := R₀ * exp(θ₁ * I)` (where `F_s p ≠ 0`, `deriv F_s p ≠ 0`)!
    set p : ℂ := (R₀ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)
    have hp_ext : p ∈ Sig_ext := by
      have hn : ‖p‖ = R₀ := by dsimp [p]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR₀.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hre_p : p.re = R₀ * Real.cos θ₁ := by
        dsimp [p]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
      have hcos_gt : Real.sin (δ / 2) < Real.cos θ₁ := by
        have hsin_lt : Real.sin (δ / 2) < Real.sin δ :=
          Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by rw [hδ]; linarith [Real.pi_gt_three]⟩
            ⟨by linarith [Real.pi_pos], by rw [hδ]; linarith [Real.pi_gt_three]⟩ (by linarith)
        have hcos_ge : Real.sin δ ≤ Real.cos θ₁ := by
          rw [← Real.cos_abs, ← Real.cos_pi_div_two_sub]
          exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by dsimp [α_R] at hθ₁; rw [abs_le]; constructor <;> linarith [hθ₁.1, hθ₁.2, Real.pi_gt_three]⟩
            ⟨by rw [hδ]; linarith [Real.pi_gt_three], by linarith⟩ (abs_le.mpr ⟨hθ₁.1.le, hθ₁.2.le⟩)
        linarith
      exact ⟨by rw [hn]; linarith, by rw [hn]; linarith, by rw [hn, hre_p]; exact mul_lt_mul_of_pos_left hcos_gt hR₀⟩
    have hF12 : F_s s₁ = F_s s₂ := by rw [← hwB_exp s₁ hs₁, ← hwB_exp s₂ hs₂, hweq]
    let β₁ : ℝ → ℂ := fun u => if u = 0 then p else γ₁ (T₁ - u)
    let β₂ : ℝ → ℂ := fun u => if u = 0 then p else γ₂ (T₁ - u)
    -- `β₁ 0 = β₂ 0 = p`, both continuous on `[0, T₁]`, both lift `exp(u) * F_s p` with `deriv F_s ≠ 0` → `β₁ T₁ = β₂ T₁`, i.e., `s₁ = s₂`!
    have hβ_cont : ∀ (γ : ℝ → ℂ) (s : ℂ), IsAscLift F_s R₀ s T₁ γ → Tendsto γ (𝓝[<] T₁) (𝓝 p) →
        ContinuousOn (fun u => if u = 0 then p else γ (T₁ - u)) (Set.Icc 0 T₁) := by
      intro γ s hγ htend u hu
      by_cases h0 : u = 0
      · subst h0; rw [Metric.continuousWithinAt_iff]; intro ε hε
        obtain ⟨d, hd, hball⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hT₁).mp (Metric.tendsto_nhds.mp htend ε hε)
        refine ⟨T₁ - d, sub_pos.mpr hd, fun v hv hdist => ?_⟩
        simp only [ite_true]
        by_cases hv0 : v = 0
        · simp [hv0, hε]
        · rw [if_neg hv0]
          have hv_pos : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
          rw [Real.dist_eq, sub_zero, abs_of_pos hv_pos] at hdist
          exact hball ⟨by linarith, by linarith⟩
      · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm h0)
        have hnh : Set.Ioc 0 T₁ ∈ 𝓝[Set.Icc 0 T₁] u := by
          rw [mem_nhdsWithin]; exact ⟨Set.Ioi 0, isOpen_Ioi, hu_pos, fun v ⟨a, b⟩ => ⟨a, b.2⟩⟩
        have hc : ContinuousOn (fun v : ℝ => γ (T₁ - v)) (Set.Ioc 0 T₁) :=
          hγ.2.2.1.comp (continuous_const.sub continuous_id).continuousOn
            (fun v hv => ⟨sub_nonneg.mpr hv.2, by linarith [hv.1]⟩)
        exact ((hc u ⟨hu_pos, hu.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnh (fun v hv => by simp [hv.1.ne'])) (by simp [h0])
    have hβ₁_c := hβ_cont γ₁ s₁ hγ₁ htend₁
    have hβ₂_c := hβ_cont γ₂ s₂ hγ₂ htend₂
    have hFp_eq : F_s p = Complex.exp (-(T₁ : ℂ)) * F_s s₁ := by
      have hcF : ContinuousAt F_s p :=
        hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hp_ext.2.1))
      exact tendsto_nhds_unique (hcF.tendsto.comp htend₁)
        ((((Complex.continuous_exp.comp Complex.continuous_ofReal.neg).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (Filter.eventually_of_mem (Ico_mem_nhdsLT hT₁) (fun t ht => (hγ₁.2.2.2 t ht).2.1.symm)))
    have hdp_ne : deriv F_s p ≠ 0 := by intro h0; have h1 := hSig_w' p hp_ext; rw [h0, neg_zero, zero_div, zero_sub, norm_neg, norm_one, hδ] at h1; norm_num at h1
    by_contra hne
    let A := {u ∈ Set.Icc 0 T₁ | β₁ u = β₂ u}
    let B := {u ∈ Set.Icc 0 T₁ | β₁ u ≠ β₂ u}
    have hA_o : ∃ U, IsOpen U ∧ A = Set.Icc 0 T₁ ∩ U := by
      have hloc : ∀ u ∈ A, ∃ r > 0, Set.Icc 0 T₁ ∩ Metric.ball u r ⊆ A := by
        intro u ⟨hu, hueq⟩
        have hbu_prop : β₁ u ∈ Metric.ball (0 : ℂ) (2 * R₀) ∧ F_s (β₁ u) = Complex.exp (u : ℂ) * F_s p ∧ deriv F_s (β₁ u) ≠ 0 := by
          by_cases h0 : u = 0
          · subst h0; dsimp only [β₁]; rw [if_pos rfl, Complex.ofReal_zero, Complex.exp_zero, one_mul]
            exact ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hp_ext.2.1, rfl, hdp_ne⟩
          · simp only [β₁, if_neg h0]
            have hsp := hγ₁.2.2.2 (T₁ - u) ⟨sub_nonneg.mpr hu.2, by linarith [lt_of_le_of_ne hu.1 (Ne.symm h0)]⟩
            refine ⟨Metric.ball_subset_ball (by linarith) hsp.1, ?_, hsp.2.2⟩
            rw [hsp.2.1, hFp_eq, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        have hFu_ne : F_s (β₁ u) ≠ 0 := by rw [hbu_prop.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) (hSig_Fne p hp_ext)
        obtain ⟨ε_u, Φ_u, hε_u, _, _, _, η_u, hη_u, _, huniq_u⟩ :=
          ascLift_local_holomorphic hF_diff hbu_prop.1 hFu_ne hbu_prop.2.2
        obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hβ₁_c u hu) η_u hη_u
        obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hβ₂_c u hu) η_u hη_u
        refine ⟨min ε_u (min δ₁ δ₂), lt_min hε_u (lt_min hδ₁ hδ₂), fun v ⟨hv, hb⟩ => ⟨hv, ?_⟩⟩
        have hd := Metric.mem_ball.mp hb
        have h1m : β₁ v ∈ Metric.ball (β₁ u) η_u := Metric.mem_ball.mpr (hb₁ hv (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _))))
        have h2m : β₂ v ∈ Metric.ball (β₁ u) η_u := by rw [hueq]; exact Metric.mem_ball.mpr (hb₂ hv (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _))))
        have hwm : (-((v - u : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) ε_u := by
          rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs]; simpa [Real.dist_eq] using lt_of_lt_of_le hd (min_le_left _ _)
        have hF1 : F_s (β₁ v) = Complex.exp (-(-((v - u : ℝ) : ℂ))) * F_s (β₁ u) := by
          have hFv : F_s (β₁ v) = Complex.exp (v : ℂ) * F_s p := by
            by_cases h0 : v = 0
            · subst h0; simp [β₁]
            · simp only [β₁, if_neg h0]
              rw [(hγ₁.2.2.2 (T₁ - v) ⟨sub_nonneg.mpr hv.2, by linarith [lt_of_le_of_ne hv.1 (Ne.symm h0)]⟩).2.1, hFp_eq, ← mul_assoc, ← Complex.exp_add]
              congr 2; push_cast; ring
          rw [hFv, hbu_prop.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        have hF2 : F_s (β₂ v) = Complex.exp (-(-((v - u : ℝ) : ℂ))) * F_s (β₁ u) := by
          have hFv : F_s (β₂ v) = Complex.exp (v : ℂ) * F_s p := by
            by_cases h0 : v = 0
            · subst h0; simp [β₂]
            · simp only [β₂, if_neg h0]
              rw [(hγ₂.2.2.2 (T₁ - v) ⟨sub_nonneg.mpr hv.2, by linarith [lt_of_le_of_ne hv.1 (Ne.symm h0)]⟩).2.1, ← hF12, hFp_eq, ← mul_assoc, ← Complex.exp_add]
              congr 2; push_cast; ring
          rw [hFv, hbu_prop.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [huniq_u (β₁ v) h1m _ hwm hF1, huniq_u (β₂ v) h2m _ hwm hF2]
      choose r hr hsub using hloc
      refine ⟨⋃ u : A, Metric.ball u.1 (r u.1 u.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
      ext u; constructor
      · intro hu; exact ⟨hu.1, Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hr u hu)⟩⟩
      · rintro ⟨hu, hU⟩; rcases Set.mem_iUnion.mp hU with ⟨w, hb⟩; exact hsub w.1 w.2 ⟨hu, hb⟩
    have hB_o : ∃ V, IsOpen V ∧ B = Set.Icc 0 T₁ ∩ V := by
      have hloc : ∀ u ∈ B, ∃ r > 0, Set.Icc 0 T₁ ∩ Metric.ball u r ⊆ B := by
        intro u ⟨hu, hune⟩
        obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hβ₁_c u hu) (dist (β₁ u) (β₂ u) / 3) (div_pos (dist_pos.mpr hune) (by norm_num))
        obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hβ₂_c u hu) (dist (β₁ u) (β₂ u) / 3) (div_pos (dist_pos.mpr hune) (by norm_num))
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v ⟨hv, hb⟩ => ⟨hv, fun heq => ?_⟩⟩
        have hd := Metric.mem_ball.mp hb
        have htri := dist_triangle (β₁ u) (β₁ v) (β₂ u); rw [dist_comm (β₁ u) (β₁ v)] at htri
        have h1 := hb₁ hv (lt_of_lt_of_le hd (min_le_left _ _))
        have h2 := hb₂ hv (lt_of_lt_of_le hd (min_le_right _ _))
        change dist (β₁ v) (β₁ u) < _ at h1
        change dist (β₂ v) (β₂ u) < _ at h2
        rw [← heq] at h2; linarith [dist_nonneg (x := β₁ u) (y := β₂ u)]
      choose r hr hsub using hloc
      refine ⟨⋃ u : B, Metric.ball u.1 (r u.1 u.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
      ext u; constructor
      · intro hu; exact ⟨hu.1, Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hr u hu)⟩⟩
      · rintro ⟨hu, hV⟩; rcases Set.mem_iUnion.mp hV with ⟨w, hb⟩; exact hsub w.1 w.2 ⟨hu, hb⟩
    rcases hA_o with ⟨U, hU, hAU⟩; rcases hB_o with ⟨V, hV, hBV⟩
    have hcov : Set.Icc 0 T₁ ⊆ U ∪ V := fun u hu => by
      by_cases h : β₁ u = β₂ u
      · left; exact (hAU ▸ ⟨hu, h⟩ : u ∈ Set.Icc 0 T₁ ∩ U).2
      · right; exact (hBV ▸ ⟨hu, h⟩ : u ∈ Set.Icc 0 T₁ ∩ V).2
    obtain ⟨u, huI, huU, huV⟩ := isPreconnected_Icc U V hU hV hcov
      ⟨0, by rw [← hAU]; exact ⟨⟨le_rfl, hT₁.le⟩, by simp [β₁, β₂]⟩⟩
      ⟨T₁, by rw [← hBV]; exact ⟨⟨hT₁.le, le_rfl⟩, by simp [β₁, β₂, hT₁.ne', hγ₁.2.1, hγ₂.2.1, hne]⟩⟩
    exact (hBV.symm ▸ ⟨huI, huV⟩ : u ∈ B).2 (hAU.symm ▸ ⟨huI, huU⟩ : u ∈ A).2
  -- Step 7: Quantitative `w_Σ` variation bound (`‖(w_Σ s' - w_Σ s) - (s' - s)‖ ≤ (δ/100) * 4 * (‖s'‖ + ‖s‖)`) and `|(w_B s).im - y_anc| ≤ 6 R₀`!
  have hwSig_var_le : ∀ s ∈ Sig_ext, ∀ s' ∈ Sig_ext, ‖s‖ ≤ ‖s'‖ →
      ‖(w_Sig s' - w_Sig s) - (s' - s)‖ ≤ (δ / 100) * (‖s'‖ + ‖s‖) * 4 := by
    intro s hs s' hs' hle_r
    set θ₁ := Complex.arg s; set θ₂ := Complex.arg s'
    set r₁ := ‖s‖; set r₂ := ‖s'‖
    have hr₁_pos : 0 < r₁ := lt_trans (by positivity) hs.1
    have hr₂_pos : 0 < r₂ := lt_trans (by positivity) hs'.1
    set s_mid : ℂ := (r₁ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)
    have hθ₁_in : |θ₁| < Real.pi / 2 - δ / 2 := abs_lt.mpr (by simpa [Complex.log_im] using (hlog_maps hs).2)
    have hθ₂_in : |θ₂| < Real.pi / 2 - δ / 2 := abs_lt.mpr (by simpa [Complex.log_im] using (hlog_maps hs').2)
    have hdiff_arc : ‖(w_Sig s_mid - w_Sig s) - (s_mid - s)‖ ≤ (δ / 100) * (r₁ * |θ₂ - θ₁|) := by
      let f : ℝ → ℂ := fun θ => w_Sig ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - (r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hseg_in : ∀ θ ∈ Set.uIcc θ₁ θ₂, (r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Sig_ext := fun θ hθ => by
        have habs_lt : |θ| < Real.pi / 2 - δ / 2 := by
          rw [abs_lt]; rcases Set.mem_uIcc.mp hθ with ⟨a, b⟩ | ⟨a, b⟩ <;>
            constructor <;> linarith [(abs_lt.mp hθ₁_in).1, (abs_lt.mp hθ₁_in).2, (abs_lt.mp hθ₂_in).1, (abs_lt.mp hθ₂_in).2]
        have hn : ‖(r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r₁ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        have hre_e : ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = r₁ * Real.cos θ := by
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
        have hcos_gt : Real.sin (δ / 2) < Real.cos θ := by
          rw [← Real.cos_abs, ← Real.cos_pi_div_two_sub]
          exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [Real.pi_gt_three, habs_lt]⟩
            ⟨by rw [hδ]; linarith [Real.pi_gt_three], by linarith⟩ habs_lt
        exact ⟨by rw [hn]; exact hs.1, by rw [hn]; exact hs.2.1, by rw [hn, hre_e]; exact mul_lt_mul_of_pos_left hcos_gt hr₁_pos⟩
      have hftc : f θ₂ - f θ₁ = ∫ θ in θ₁..θ₂,
          ((-deriv F_s ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / F_s ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) - 1) *
            ((r₁ : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) := by
        refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ hθ => ?_) ?_).symm
        · have he_d : HasDerivAt (fun τ : ℝ => (r₁ : ℂ) * Complex.exp ((τ : ℂ) * Complex.I))
              ((r₁ : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) θ := by
            have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ) * Complex.I) Complex.I θ := by
              simpa using (hasDerivAt_id θ).ofReal_comp.mul_const Complex.I
            have h2 := ((Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).comp θ h1).const_mul (r₁ : ℂ)
            exact (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))).congr_deriv (by ring)
          have hw_d := ((hwSig_deriv _ (hseg_in θ hθ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ he_d
          refine (hw_d.fun_sub he_d).congr_deriv ?_
          change ((r₁ : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) *
              (-deriv F_s ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / F_s ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) -
              ((r₁ : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) = _
          ring
        · have hc_path : ContinuousOn (fun θ : ℝ => (r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Set.uIcc θ₁ θ₂) :=
            (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).continuousOn
          have hball_in : ∀ θ ∈ Set.uIcc θ₁ θ₂, (r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) (2 * R₀) :=
            fun θ hθ => by rw [Metric.mem_ball, dist_zero_right]; exact (hseg_in θ hθ).2.1
          exact ((((((hF_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn.comp hc_path hball_in).neg.div
              (hF_diff.continuousOn.comp hc_path hball_in) (fun θ hθ => hSig_Fne _ (hseg_in θ hθ))).sub continuousOn_const).mul
              (continuousOn_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).continuousOn)).intervalIntegrable
      have hs_eq : (r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) = s := Complex.norm_mul_exp_arg_mul_I s
      have hrew : (w_Sig s_mid - w_Sig s) - (s_mid - s) = f θ₂ - f θ₁ := by dsimp [f, s_mid]; rw [hs_eq]; ring
      rw [hrew, hftc]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := θ₁) (b := θ₂)
        (f := fun θ => ((-deriv F_s ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / F_s ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) - 1) *
          ((r₁ : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)))
        (C := (δ / 100) * r₁) (fun θ hθ => by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le, Complex.norm_I, mul_one,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact mul_le_mul_of_nonneg_right (hSig_w' _ (hseg_in θ (Set.uIoc_subset_uIcc hθ))) hr₁_pos.le)
      exact hbd.trans_eq (by ring)
    have hdiff_rad : ‖(w_Sig s' - w_Sig s_mid) - (s' - s_mid)‖ ≤ (δ / 100) * (r₂ - r₁) := by
      let f : ℝ → ℂ := fun r => w_Sig ((r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) - (r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)
      have hseg_in : ∀ r ∈ Set.uIcc r₁ r₂, (r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) ∈ Sig_ext := fun r hr => by
        have hr_pos : 0 < r := by rcases Set.mem_uIcc.mp hr with ⟨a, _⟩ | ⟨a, _⟩ <;> linarith
        have hr_lo : ρ_in / 2 < r := by rcases Set.mem_uIcc.mp hr with ⟨a, _⟩ | ⟨a, _⟩ <;> linarith [hs.1, hs'.1]
        have hr_hi : r < 2 * R₀ := by rcases Set.mem_uIcc.mp hr with ⟨_, b⟩ | ⟨_, b⟩ <;> linarith [hs.2.1, hs'.2.1]
        have hn : ‖(r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)‖ = r := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        have hre_e : ((r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)).re = r * Real.cos θ₂ := by
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
        have hcos_gt : Real.sin (δ / 2) < Real.cos θ₂ := by
          rw [← Real.cos_abs, ← Real.cos_pi_div_two_sub]
          exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [Real.pi_gt_three, hθ₂_in]⟩
            ⟨by rw [hδ]; linarith [Real.pi_gt_three], by linarith⟩ hθ₂_in
        exact ⟨by rwa [hn], by rwa [hn], by rw [hn, hre_e]; exact mul_lt_mul_of_pos_left hcos_gt hr_pos⟩
      have hftc : f r₂ - f r₁ = ∫ r in r₁..r₂,
          ((-deriv F_s ((r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) / F_s ((r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I))) - 1) *
            Complex.exp ((θ₂ : ℂ) * Complex.I) := by
        refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => ?_) ?_).symm
        · have he_d : HasDerivAt (fun τ : ℝ => (τ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I))
              (Complex.exp ((θ₂ : ℂ) * Complex.I)) r := by simpa using (hasDerivAt_id r).ofReal_comp.mul_const _
          have hw_d := ((hwSig_deriv _ (hseg_in r hr)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r he_d
          refine (hw_d.fun_sub he_d).congr_deriv ?_
          change (Complex.exp ((θ₂ : ℂ) * Complex.I)) *
              (-deriv F_s ((r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) / F_s ((r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I))) -
              Complex.exp ((θ₂ : ℂ) * Complex.I) = _
          ring
        · have hc_path : ContinuousOn (fun r : ℝ => (r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) (Set.uIcc r₁ r₂) :=
            (Complex.continuous_ofReal.mul continuous_const).continuousOn
          have hball_in : ∀ r ∈ Set.uIcc r₁ r₂, (r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) (2 * R₀) :=
            fun r hr => by rw [Metric.mem_ball, dist_zero_right]; exact (hseg_in r hr).2.1
          exact ((((((hF_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn.comp hc_path hball_in).neg.div
              (hF_diff.continuousOn.comp hc_path hball_in) (fun r hr => hSig_Fne _ (hseg_in r hr))).sub continuousOn_const).mul
              continuousOn_const).intervalIntegrable
      have hs'_eq : (r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) = s' := Complex.norm_mul_exp_arg_mul_I s'
      have hrew : (w_Sig s' - w_Sig s_mid) - (s' - s_mid) = f r₂ - f r₁ := by dsimp [f, s_mid]; rw [hs'_eq]; ring
      rw [hrew, hftc]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := r₁) (b := r₂)
        (f := fun r => ((-deriv F_s ((r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) / F_s ((r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I))) - 1) *
          Complex.exp ((θ₂ : ℂ) * Complex.I))
        (C := δ / 100) (fun r hr => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hSig_w' _ (hseg_in r (Set.uIoc_subset_uIcc hr)))
      rwa [abs_of_nonneg (sub_nonneg.mpr hle_r)] at hbd
    have htri : ‖(w_Sig s' - w_Sig s) - (s' - s)‖ ≤ ‖(w_Sig s' - w_Sig s_mid) - (s' - s_mid)‖ + ‖(w_Sig s_mid - w_Sig s) - (s_mid - s)‖ := by
      rw [show (w_Sig s' - w_Sig s) - (s' - s) = ((w_Sig s' - w_Sig s_mid) - (s' - s_mid)) + ((w_Sig s_mid - w_Sig s) - (s_mid - s)) by ring]
      exact norm_add_le _ _
    have hang_le : |θ₂ - θ₁| ≤ 4 := by
      have h1 : |θ₂ - θ₁| ≤ |θ₂| + |θ₁| := abs_sub _ _
      linarith [Real.pi_lt_four]
    have hsum_le : (r₂ - r₁) + r₁ * |θ₂ - θ₁| ≤ (r₂ + r₁) * 4 := by nlinarith
    have hcomb := htri.trans (add_le_add hdiff_rad hdiff_arc)
    nlinarith [hδ0]
  have hwSig_var : ∀ s ∈ Sig_ext, ∀ s' ∈ Sig_ext,
      ‖(w_Sig s' - w_Sig s) - (s' - s)‖ ≤ (δ / 100) * (‖s'‖ + ‖s‖) * 4 := by
    intro s hs s' hs'
    rcases le_total ‖s‖ ‖s'‖ with h | h
    · exact hwSig_var_le s hs s' hs' h
    · have hsym : ‖(w_Sig s' - w_Sig s) - (s' - s)‖ = ‖(w_Sig s - w_Sig s') - (s - s')‖ := by
        rw [← norm_neg]; congr 1; ring
      rw [hsym, add_comm ‖s'‖ ‖s‖]; exact hwSig_var_le s' hs' s hs h
  have hwB_im_bound : ∀ s ∈ ℬ, |(w_B s).im - y_anc| ≤ 6 * R₀ := by
    intro s hs
    obtain ⟨t_Sig, T, γ, ht_nn, htT, hγ, hγSig⟩ := hreach_all s hs
    have h1 := hwSig_var s_anchor (hSig_sub_ext hs_anc) (γ t_Sig) (hSig_sub_ext hγSig)
    have h2 : ‖w_Sig (γ t_Sig) - w_Sig s_anchor‖ ≤ ‖γ t_Sig - s_anchor‖ + (δ / 100) * (‖γ t_Sig‖ + ‖s_anchor‖) * 4 := by
      have htri := norm_sub_norm_le (w_Sig (γ t_Sig) - w_Sig s_anchor) (γ t_Sig - s_anchor); linarith
    have h3 : ‖γ t_Sig - s_anchor‖ ≤ 2 * R₀ := (norm_sub_le _ _).trans (by linarith [hγSig.2.1, hs_anc.2.1])
    have h4 : ‖γ t_Sig‖ + ‖s_anchor‖ ≤ 2 * R₀ := by linarith [hγSig.2.1, hs_anc.2.1]
    have him_eq : (w_B s).im - y_anc = (w_Sig (γ t_Sig) - w_Sig s_anchor).im := by
      rw [hwB_eq_any s hs t_Sig T γ ht_nn htT hγ hγSig]
      have hanc_val : w_Sig s_anchor = w_anc := by simp [w_Sig]
      rw [hanc_val]; simp [w_anc]
    rw [him_eq]
    have h5 := (Complex.abs_im_le_norm (w_Sig (γ t_Sig) - w_Sig s_anchor)).trans h2
    rw [hδ] at h5; nlinarith
  refine ⟨hB_no_zero, w_B, fun s hs => (hwB_hasDeriv s hs).differentiableAt.differentiableWithinAt,
    hwB_inj, ?_, fun s hs => ⟨hwB_exp s hs, hwB_re s hs, (hwB_hasDeriv s hs).deriv, hwB_im_bound s hs⟩,
    fun s hsSig hsB s' hs'Sig hs'B => by rw [hwB_on_Sig s hsSig hsB, hwB_on_Sig s' hs'Sig hs'B]; exact hwSig_var s (hSig_sub_ext hsSig) s' (hSig_sub_ext hs'Sig)⟩
  -- `w_B s_anchor = w_anc`:
  have hanc_B : s_anchor ∈ ℬ :=
    ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hs_anc.2.1, hSig_Fne s_anchor (hSig_sub_ext hs_anc), hanc_g, Or.inl hs_anc⟩
  rw [hwB_on_Sig s_anchor hs_anc hanc_B]; simp [w_Sig, w_anc]

/-! ### Part 5: Lemma 6.5 (`lem:barrier`) — Boundary Labels, Harmonic Barrier `V`, & ACF Lower Bound -/

set_option maxHeartbeats 1200000 in
/-- Elementary complex logarithm proximity bound: if `‖u‖ ≤ 11 / 100`, then
    `‖Complex.log (1 + u)‖ ≤ (13 / 11) * ‖u‖` (via `log(1 + u) = ∫₀¹ u / (1 + t u) dt`). -/
lemma norm_clog_one_add_le_small {u : ℂ} (hu : ‖u‖ ≤ 11 / 100) :
    ‖Complex.log (1 + u)‖ ≤ (13 / 11 : ℝ) * ‖u‖ := by
  have hre : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (1 + (t : ℂ) * u).re := fun t ht => by
    have h1 : ‖(t : ℂ) * u‖ ≤ 11 / 100 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg u]
    have h2 := Complex.re_le_norm (-((t : ℂ) * u))
    rw [norm_neg, Complex.neg_re] at h2
    simp only [Complex.add_re, Complex.one_re]; linarith
  have hden : ∀ t ∈ Set.Icc (0 : ℝ) 1, (89 / 100 : ℝ) ≤ ‖1 + (t : ℂ) * u‖ := fun t ht => by
    have h1 := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * u))
    rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at h1
    nlinarith [ht.2, norm_nonneg u]
  have hftc : Complex.log (1 + u) = ∫ t in (0 : ℝ)..1, u / (1 + (t : ℂ) * u) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (f := fun t : ℝ => Complex.log (1 + (t : ℂ) * u)) (f' := fun t : ℝ => u / (1 + (t : ℂ) * u))
      (fun t ht => ContinuousAt.comp_continuousWithinAt (g := Complex.log) (f := fun τ : ℝ => 1 + (τ : ℂ) * u)
        (Complex.hasDerivAt_log (Or.inl (hre t ht))).continuousAt
        ((continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)) t ht))
      (fun t ht => by
        have h1 : HasDerivAt (fun τ : ℝ => 1 + (τ : ℂ) * u) u t := by
          simpa using ((hasDerivAt_id t).ofReal_comp.mul_const u).const_add (1 : ℂ)
        simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
          (Complex.hasDerivAt_log (Or.inl (hre t ⟨ht.1.le, ht.2.le⟩))).comp t h1)
      ((continuousOn_const.div (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
        (fun t ht => norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hden t ht)))).mono
        (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    simpa [Complex.log_one] using h.symm
  rw [hftc]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t => u / (1 + (t : ℂ) * u))
    (C := (13 / 11 : ℝ) * ‖u‖) (fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_div]
      have hd := hden t ⟨ht.1.le, ht.2⟩
      calc ‖u‖ / ‖1 + (t : ℂ) * u‖ ≤ ‖u‖ / (89 / 100) := div_le_div_of_nonneg_left (norm_nonneg u) (by norm_num) hd
        _ ≤ (13 / 11 : ℝ) * ‖u‖ := by nlinarith [norm_nonneg u])
  simpa using hbd


end DualSmale.Proofs
end
end




