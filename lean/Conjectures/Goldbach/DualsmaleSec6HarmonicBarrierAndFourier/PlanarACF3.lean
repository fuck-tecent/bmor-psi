import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.MultiphaseCore
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.MultiphasePlanar
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Connected.LocallyConnected
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.PlanarACF2

/-
Copyright (C) Dave Goel 2026-now. Licensed under the Apache License, Version 2.0.
Adapted from https://github.com/david44hello/paper_dual-mean-value-conjecture
Source file: lean/DualSmale/Proofs/PlanarACF.lean
-/

section
noncomputable section

namespace DualSmale.Proofs

open Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical

set_option maxHeartbeats 800000 in
/-- **Lemma 4.1(a) — Positive-Support Lower Bound:**
    If `w₁, w₂` are disjoint `IsSubharmonicPhase`s on `B(z₀, R)`, `0 < r < R`, `w₁(y₁) ≥ a > 0`
    for some `y₁ ∈ B(z₀, r/4)`, and `w₂(y₂) > 0` for some `y₂ ∈ B(z₀, r/4)`, then
    `I_{w₁}(z₀, r) ≥ (1 / (8 π)) * a²`. -/
theorem lemma_4_1_a_pos_support_lower {w₁ w₂ : ℂ → ℝ} {z₀ y₁ y₂ : ℂ} {R r a : ℝ}
    (hw₁ : IsSubharmonicPhase w₁ z₀ R) (hw₂ : IsSubharmonicPhase w₂ z₀ R)
    (hdisj : ∀ z ∈ Metric.ball z₀ R, w₁ z * w₂ z = 0)
    (hr0 : 0 < r) (hrR : r < R)
    (hy₁ : y₁ ∈ Metric.ball z₀ (r / 4)) (ha : 0 < a) (hwa : a ≤ w₁ y₁)
    (hy₂ : y₂ ∈ Metric.ball z₀ (r / 4)) (hw₂_pos : 0 < w₂ y₂) :
    (1 / (8 * Real.pi)) * a ^ 2 ≤ dirichletEnergy w₁ z₀ r := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  -- Step 1: Submean-square on `B(y₁, r/4) ⊆ B(z₀, r/2)` gives `m_{w₁}(z₀, r/2) ≥ (π/2) a²`!
  have hsub_ball : Metric.ball y₁ (r / 4) ⊆ Metric.ball z₀ (r / 2) := by
    intro z hz
    rw [Metric.mem_ball] at hz hy₁ ⊢
    exact (dist_triangle z y₁ z₀).trans_lt (by linarith)
  have hcb_sub_R : Metric.closedBall z₀ (r / 2) ⊆ Metric.ball z₀ R :=
    Metric.closedBall_subset_ball (by linarith)
  have hcb_y₁_sub : Metric.closedBall y₁ (r / 4) ⊆ Metric.closedBall z₀ (r / 2) := by
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    rw [Metric.mem_ball] at hy₁
    exact (dist_triangle z y₁ z₀).trans (by linarith)
  have hw₁_y₁ : IsSubharmonicPhase w₁ y₁ (r / 2) :=
    hw₁.shift_ball (by
      intro z hz
      rw [Metric.mem_ball] at hz hy₁ ⊢
      exact ((dist_triangle z y₁ z₀).trans_lt (by linarith)).trans hrR)
  have hdisc_y₁ : (Real.pi * (r / 4) ^ 2) * a ^ 2 ≤ ∫ z in Metric.ball y₁ (r / 4), w₁ z ^ 2 := by
    rw [integral_ball_eq_polar y₁ (by positivity) (g := fun z => w₁ z ^ 2) ((hw₁.continuousOn.mono (hcb_y₁_sub.trans hcb_sub_R)).pow 2)]
    have hpt : ∀ ρ ∈ Set.Icc (0 : ℝ) (r / 4),
        2 * Real.pi * a ^ 2 * ρ ≤
          ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), w₁ (y₁ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 := by
      intro ρ hρ
      rcases eq_or_lt_of_le hρ.1 with rfl | hρ0
      · simp
      · have hsq := hw₁_y₁.circleMeanSq_ge hρ0 (by linarith [hρ.2] : ρ < r / 2)
        have ha2 : a ^ 2 ≤ w₁ y₁ ^ 2 := pow_le_pow_left₀ ha.le hwa 2
        have hcm : 2 * Real.pi * a ^ 2 ≤ circleMeanSq w₁ y₁ ρ := by
          rw [← div_eq_inv_mul, le_div_iff₀ h2pi_pos] at hsq
          nlinarith
        unfold circleMeanSq at hcm
        nlinarith
    have hint_rhs : IntervalIntegrable (fun ρ =>
        ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), w₁ (y₁ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
        volume 0 (r / 4) := by
      have hmaps : MapsTo (fun p : ℝ × ℝ => y₁ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
          (Set.Icc 0 (r / 4) ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.closedBall y₁ (r / 4)) := by
        rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg h1, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact h2
      have hint_p : Integrable (fun p : ℝ × ℝ =>
          p.1 * w₁ (y₁ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ^ 2)
          ((volume.restrict (Set.Ioc 0 (r / 4))).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
        rw [Measure.prod_restrict]
        exact ((continuous_fst.continuousOn.mul
          (((hw₁.continuousOn.mono (hcb_y₁_sub.trans hcb_sub_R)).pow 2).comp (by fun_prop) hmaps)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
      refine IntegrableOn.congr_fun hint_p.integral_prod_left (fun ρ _ => ?_) measurableSet_Ioc
      rw [intervalIntegral.integral_of_le h2pi_pos.le, ← MeasureTheory.integral_const_mul]
    have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ r / 4)
      ((by fun_prop : Continuous (fun ρ : ℝ => 2 * Real.pi * a ^ 2 * ρ)).intervalIntegrable 0 (r / 4)) hint_rhs hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    have hint_id : (∫ ρ in (0 : ℝ)..(r / 4), ρ) = (r / 4) ^ 2 / 2 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => s ^ 2 / 2) (f' := fun s => s)
        (fun s _ => by have h := (hasDerivAt_pow 2 s).div_const 2; convert h using 1; ring)
        (continuous_id.intervalIntegrable 0 (r / 4))
      rw [hftc]; ring
    rw [hint_id] at hmono
    linarith
  have hdisc_mono : (∫ z in Metric.ball y₁ (r / 4), w₁ z ^ 2) ≤
      ∫ z in Metric.ball z₀ (r / 2), w₁ z ^ 2 := by
    have hint_z0 : IntegrableOn (fun z => w₁ z ^ 2) (Metric.ball z₀ (r / 2)) volume :=
      (((hw₁.continuousOn.mono hcb_sub_R).pow 2).integrableOn_compact
        (isCompact_closedBall z₀ (r / 2))).mono_set Metric.ball_subset_closedBall
    exact MeasureTheory.setIntegral_mono_set hint_z0
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ hx => hsub_ball hx)
  have hdisc_z0_upper : (∫ z in Metric.ball z₀ (r / 2), w₁ z ^ 2) ≤
      (r ^ 2 / 8) * circleMeanSq w₁ z₀ (r / 2) := by
    rw [integral_ball_eq_polar z₀ (half_pos hr0) (g := fun z => w₁ z ^ 2) ((hw₁.continuousOn.mono hcb_sub_R).pow 2)]
    have hpt : ∀ ρ ∈ Set.Icc (0 : ℝ) (r / 2),
        ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), w₁ (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 ≤
          ρ * circleMeanSq w₁ z₀ (r / 2) := by
      intro ρ hρ
      rcases eq_or_lt_of_le hρ.1 with rfl | hρ0
      · simp
      · exact mul_le_mul_of_nonneg_left (hw₁.circleMeanSq_mono hρ0 hρ.2 (by linarith)) hρ0.le
    have hint_lhs : IntervalIntegrable (fun ρ =>
        ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), w₁ (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
        volume 0 (r / 2) := by
      have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
          (Set.Icc 0 (r / 2) ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.closedBall z₀ (r / 2)) := by
        rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg h1, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact h2
      have hint_p : Integrable (fun p : ℝ × ℝ =>
          p.1 * w₁ (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ^ 2)
          ((volume.restrict (Set.Ioc 0 (r / 2))).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
        rw [Measure.prod_restrict]
        exact ((continuous_fst.continuousOn.mul
          (((hw₁.continuousOn.mono hcb_sub_R).pow 2).comp (by fun_prop) hmaps)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (half_pos hr0).le]
      refine IntegrableOn.congr_fun hint_p.integral_prod_left (fun ρ _ => ?_) measurableSet_Ioc
      rw [intervalIntegral.integral_of_le h2pi_pos.le, ← MeasureTheory.integral_const_mul]
    have hmono := intervalIntegral.integral_mono_on (half_pos hr0).le hint_lhs
      ((by fun_prop : Continuous (fun ρ : ℝ => ρ * circleMeanSq w₁ z₀ (r / 2))).intervalIntegrable 0 (r / 2)) hpt
    rw [intervalIntegral.integral_mul_const] at hmono
    have hint_id : (∫ ρ in (0 : ℝ)..(r / 2), ρ) = r ^ 2 / 8 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => s ^ 2 / 2) (f' := fun s => s)
        (fun s _ => by have h := (hasDerivAt_pow 2 s).div_const 2; convert h using 1; ring)
        (continuous_id.intervalIntegrable 0 (r / 2))
      rw [hftc]; ring
    rw [hint_id] at hmono
    exact hmono
  have hm_half : (Real.pi / 2) * a ^ 2 ≤ circleMeanSq w₁ z₀ (r / 2) := by
    have hcomb : (Real.pi * (r / 4) ^ 2) * a ^ 2 ≤ (r ^ 2 / 8) * circleMeanSq w₁ z₀ (r / 2) :=
      hdisc_y₁.trans (hdisc_mono.trans hdisc_z0_upper)
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr0
    nlinarith
  -- Step 2: On every circle `s ∈ [r/2, r]`, `w₂` is positive somewhere (by max principle), so `w₁`
  -- vanishes at some `θ₀`, hence `poincare_interval_zero_left` on `w₁_ε` gives
  -- `m_{w₁_ε}(s) ≤ 2 π² s e_{w₁_ε}(s)`! Pass `ε ↓ 0`!
  have hpoinc : ∀ s ∈ Set.Icc (r / 2) r,
      circleMeanSq w₁ z₀ s ≤ 2 * Real.pi ^ 2 * s * circleEnergyDensity w₁ z₀ s := by
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have hsR : s < R := lt_of_le_of_lt hs.2 hrR
    have hy₂_s : y₂ ∈ Metric.ball z₀ s := Metric.ball_subset_ball (by linarith [hs.1]) hy₂
    obtain ⟨θ₀, _, hθ₀_pos⟩ := hw₂.max_principle_pos hs0 hsR ⟨y₂, hy₂_s, hw₂_pos⟩
    have hzθ₀_ball : z₀ + (s : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hs0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hsR
    have hw₁_zero : w₁ (z₀ + (s : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) = 0 :=
      (mul_eq_zero.mp (hdisj _ hzθ₀_ball)).resolve_right hθ₀_pos.ne'
    have hreg_p : ∀ ε, 0 < ε →
        circleMeanSq (regPhase ε w₁) z₀ s ≤ 2 * Real.pi ^ 2 * s * circleEnergyDensity (regPhase ε w₁) z₀ s := by
      intro ε hε
      obtain ⟨hcd, hbounds, _, _⟩ := hw₁.reg_properties hε
      let f : ℝ → ℝ := fun θ => regPhase ε w₁ (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      let f' : ℝ → ℝ := fun θ =>
        s * (-Real.sin θ * partialX (regPhase ε w₁) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
             Real.cos θ * partialY (regPhase ε w₁) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      have hf_per : Function.Periodic f (2 * Real.pi) := fun θ => by
        dsimp [f]
        have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [Complex.ofReal_add, add_mul, Complex.exp_add]
          have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
            simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
          rw [h2pi, mul_one]
        rw [hexp]
      have hf'_per : Function.Periodic f' (2 * Real.pi) := fun θ => by
        dsimp [f']
        have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [Complex.ofReal_add, add_mul, Complex.exp_add]
          have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
            simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
          rw [h2pi, mul_one]
        rw [hexp, Real.sin_add_two_pi, Real.cos_add_two_pi]
      have hf_d : ∀ θ ∈ Set.Icc θ₀ (θ₀ + 2 * Real.pi), HasDerivAt f (f' θ) θ := fun θ _ => by
        have hz : z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hs0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hsR
        exact hasDerivAt_polar_angular ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num))
      have hf'_c : ContinuousOn f' (Set.Icc θ₀ (θ₀ + 2 * Real.pi)) := by
        have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w₁)) (Metric.ball z₀ R) := fun z hz =>
          ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
        have hvx_c : ContinuousOn (partialX (regPhase ε w₁)) (Metric.ball z₀ R) :=
          ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn
        have hvy_c : ContinuousOn (partialY (regPhase ε w₁)) (Metric.ball z₀ R) :=
          ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn
        have hmaps : MapsTo (fun θ : ℝ => z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            (Set.Icc θ₀ (θ₀ + 2 * Real.pi)) (Metric.ball z₀ R) := fun θ _ => by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hs0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hsR
        exact continuousOn_const.mul
          ((Real.continuous_sin.neg.continuousOn.mul (hvx_c.comp (by fun_prop) hmaps)).add
           (Real.continuous_cos.continuousOn.mul (hvy_c.comp (by fun_prop) hmaps)))
      have hf0 : f θ₀ = 0 := by
        dsimp [f, regPhase, smoothPosApprox]
        rw [hw₁_zero, if_pos hε.le]
      have hp := poincare_interval_zero_left (by linarith : θ₀ ≤ θ₀ + 2 * Real.pi) hf_d hf'_c hf0
      have hper1 : (∫ θ in θ₀..(θ₀ + 2 * Real.pi), f θ ^ 2) = circleMeanSq (regPhase ε w₁) z₀ s := by
        have h1 := (show Function.Periodic (fun θ => f θ ^ 2) (2 * Real.pi) from fun θ => by dsimp; rw [hf_per θ]).intervalIntegral_add_eq θ₀ 0
        simpa [zero_add, circleMeanSq, f] using h1
      have hper2 : (∫ θ in θ₀..(θ₀ + 2 * Real.pi), f' θ ^ 2) = ∫ θ in (0 : ℝ)..(2 * Real.pi), f' θ ^ 2 := by
        have h1 := (show Function.Periodic (fun θ => f' θ ^ 2) (2 * Real.pi) from fun θ => by dsimp; rw [hf'_per θ]).intervalIntegral_add_eq θ₀ 0
        simpa [zero_add] using h1
      rw [hper1, hper2] at hp
      have hcoef : ((θ₀ + 2 * Real.pi - θ₀) ^ 2 / 2 : ℝ) = 2 * Real.pi ^ 2 := by ring
      rw [hcoef] at hp
      -- Pointwise `f'(θ)² ≤ s² * phaseGradSq (regPhase ε w₁)`!
      have hpt_f' : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          f' θ ^ 2 ≤ s ^ 2 * phaseGradSq (regPhase ε w₁) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        intro θ _
        have hz : z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hs0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hsR
        set z : ℂ := z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
        have hphase_eq : phaseGradSq (regPhase ε w₁) z = gradSqReal (regPhase ε w₁) z := by
          unfold phaseGradSq; split_ifs with hpos
          · rfl
          · have hv0 : regPhase ε w₁ z = 0 := le_antisymm (not_lt.mp hpos) (hbounds z hz).1
            have hmin : IsLocalMin (regPhase ε w₁) z := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
              rw [hv0]; exact (hbounds u hu).1
            change (0 : ℝ) = gradSqReal (regPhase ε w₁) z
            rw [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]; simp
        rw [hphase_eq, gradSqReal]
        have hid := polar_grad_sq_eq θ
          (partialX (regPhase ε w₁) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (partialY (regPhase ε w₁) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        dsimp [f']
        have hnn_rad : 0 ≤ (Real.cos θ * partialX (regPhase ε w₁) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            Real.sin θ * partialY (regPhase ε w₁) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ 2 := sq_nonneg _
        nlinarith [sq_nonneg s]
      have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w₁)) (Metric.ball z₀ R) := fun z hz =>
        ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
      have hvx_c : ContinuousOn (partialX (regPhase ε w₁)) (Metric.ball z₀ R) :=
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn
      have hvy_c : ContinuousOn (partialY (regPhase ε w₁)) (Metric.ball z₀ R) :=
        ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn
      have hmaps0 : MapsTo (fun θ : ℝ => z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          (Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := fun θ _ => by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hs0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hsR
      have hi_f' : IntervalIntegrable (fun θ => f' θ ^ 2) volume 0 (2 * Real.pi) :=
        (((continuousOn_const.mul ((Real.continuous_sin.neg.continuousOn.mul (hvx_c.comp (by fun_prop) hmaps0)).add
          (Real.continuous_cos.continuousOn.mul (hvy_c.comp (by fun_prop) hmaps0)))).pow 2)).intervalIntegrable_of_Icc h2pi_pos.le
      have hi_g : IntervalIntegrable (fun θ =>
          s ^ 2 * phaseGradSq (regPhase ε w₁) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          volume 0 (2 * Real.pi) := by
        have hgs_c : ContinuousOn (gradSqReal (regPhase ε w₁)) (Metric.ball z₀ R) :=
          (hvx_c.pow 2).add (hvy_c.pow 2)
        have hc : ContinuousOn (fun θ : ℝ =>
            s ^ 2 * phaseGradSq (regPhase ε w₁) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            (Set.Icc 0 (2 * Real.pi)) := by
          refine ((continuousOn_const (c := s ^ 2)).mul (hgs_c.comp (by fun_prop) hmaps0)).congr (fun θ hθ => ?_)
          congr 1
          have hz := hmaps0 hθ
          set z : ℂ := z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          unfold phaseGradSq; split_ifs with hpos
          · rfl
          · have hv0 : regPhase ε w₁ z = 0 := le_antisymm (not_lt.mp hpos) (hbounds z hz).1
            have hmin : IsLocalMin (regPhase ε w₁) z := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
              rw [hv0]; exact (hbounds u hu).1
            dsimp only [Function.comp_def]
            change (0 : ℝ) = gradSqReal (regPhase ε w₁) z
            rw [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]; simp
        exact hc.intervalIntegrable_of_Icc h2pi_pos.le
      have hmono := intervalIntegral.integral_mono_on h2pi_pos.le hi_f' hi_g hpt_f'
      rw [intervalIntegral.integral_const_mul] at hmono
      unfold circleEnergyDensity
      nlinarith [sq_nonneg Real.pi]
    have hlim_l := (hw₁.reg_tendsto_all hs0 hsR).2.1
    have hlim_r := (tendsto_const_nhds (x := 2 * Real.pi ^ 2 * s)).mul (hw₁.reg_tendsto_all hs0 hsR).2.2.1
    exact le_of_tendsto_of_tendsto hlim_l hlim_r
      (Filter.eventually_of_mem self_mem_nhdsWithin hreg_p)
  -- Step 3: Integrate `circleEnergyDensity w₁ z₀ s ≥ (π/2) a² / (2 π² r) = a² / (4 π r)` over `[r/2, r]`!
  have hint_0r := (hw₁.reg_tendsto_all hr0 hrR).2.2.2.2
  have hint_0h : IntervalIntegrable (circleEnergyDensity w₁ z₀) volume 0 (r / 2) :=
    hint_0r.mono_set (by
      rw [Set.uIcc_of_le (half_pos hr0).le, Set.uIcc_of_le hr0.le]
      exact fun x hx => ⟨hx.1, hx.2.trans (by linarith)⟩)
  have hint_hr : IntervalIntegrable (circleEnergyDensity w₁ z₀) volume (r / 2) r :=
    hint_0r.mono_set (by
      rw [Set.uIcc_of_le (by linarith : r / 2 ≤ r), Set.uIcc_of_le hr0.le]
      exact fun x hx => ⟨(half_pos hr0).le.trans hx.1, hx.2⟩)
  have hpt_s : ∀ s ∈ Set.Icc (r / 2) r,
      a ^ 2 / (4 * Real.pi * r) ≤ circleEnergyDensity w₁ z₀ s := by
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have h1 := hpoinc s hs
    have h2 := hm_half.trans (hw₁.circleMeanSq_mono (half_pos hr0) hs.1 (lt_of_le_of_lt hs.2 hrR))
    have h3 : (Real.pi / 2) * a ^ 2 ≤ 2 * Real.pi ^ 2 * r * circleEnergyDensity w₁ z₀ s := by
      have hced_nn : 0 ≤ circleEnergyDensity w₁ z₀ s :=
        mul_nonneg hs0.le (intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _))
      have hmul : 2 * Real.pi ^ 2 * s * circleEnergyDensity w₁ z₀ s ≤
          2 * Real.pi ^ 2 * r * circleEnergyDensity w₁ z₀ s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2 (by positivity)) hced_nn
      linarith
    rw [div_le_iff₀ (by positivity : 0 < 4 * Real.pi * r)]
    nlinarith [Real.pi_pos]
  have hmono_int := intervalIntegral.integral_mono_on (by linarith : r / 2 ≤ r)
    (intervalIntegrable_const (μ := volume)) hint_hr hpt_s
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono_int
  have hcalc : (r - r / 2) * (a ^ 2 / (4 * Real.pi * r)) = (1 / (8 * Real.pi)) * a ^ 2 := by
    field_simp [hr0.ne', Real.pi_pos.ne']; ring
  have hnn_0h : 0 ≤ ∫ s in (0 : ℝ)..(r / 2), circleEnergyDensity w₁ z₀ s :=
    intervalIntegral.integral_nonneg (half_pos hr0).le (fun s hs =>
      mul_nonneg hs.1 (intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _)))
  unfold dirichletEnergy
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_0h hint_hr]
  linarith

/-! ### Part 5: Open-Set Wirtinger Inequality & Lemma 4.1(b) (Multiphase & 1-Phase Growth) -/

/-- **Open-Subset 1D Wirtinger Inequality:**
    If `f : ℝ → ℝ` is `C¹` and nonnegative on `[a₀, b₀]` with `f a₀ = f b₀ = 0`, and its positivity
    set `U = {t ∈ (a₀, b₀) : 0 < f t}` has Lebesgue measure `≤ θ` (`0 < θ`), then
    `∫_{a₀}^{b₀} f(t)² dt ≤ (θ / π)² * ∫_{a₀}^{b₀} f'(t)² dt`. -/
theorem wirtinger_open_subset_interval {a₀ b₀ θ : ℝ} (hab : a₀ < b₀) (hθ : 0 < θ)
    {f f' : ℝ → ℝ}
    (hf_nn : ∀ t ∈ Set.Icc a₀ b₀, 0 ≤ f t)
    (hf : ∀ t ∈ Set.Icc a₀ b₀, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc a₀ b₀))
    (hfa : f a₀ = 0) (hfb : f b₀ = 0)
    (hmeas : MeasureTheory.volume.real {t ∈ Set.Ioo a₀ b₀ | 0 < f t} ≤ θ) :
    (∫ t in a₀..b₀, f t ^ 2) ≤ (θ / Real.pi) ^ 2 * (∫ t in a₀..b₀, f' t ^ 2) := by
  have hf_cont : ContinuousOn f (Set.Icc a₀ b₀) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  let U : Set ℝ := {t ∈ Set.Ioo a₀ b₀ | 0 < f t}
  have hU_open : IsOpen U := by
    have h1 : IsOpen (Set.Ioo a₀ b₀ ∩ f ⁻¹' Set.Ioi 0) :=
      (hf_cont.mono Set.Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
    convert h1 using 1; ext t; simp [U]
  have hU_sub : U ⊆ Set.Ioo a₀ b₀ := fun _ ht => ht.1
  -- Connected components of `U` are open intervals `(l, u)` with `f l = f u = 0` and `u - l ≤ θ`!
  let ι := {S : Set ℝ // ∃ x ∈ U, S = connectedComponentIn U x}
  have hcomp_Ioo : ∀ S : ι, ∃ l u : ℝ,
      a₀ ≤ l ∧ l < u ∧ u ≤ b₀ ∧ S.1 = Set.Ioo l u ∧ f l = 0 ∧ f u = 0 ∧ u - l ≤ θ := by
    rintro ⟨S, x, hxU, rfl⟩
    have hS_open : IsOpen (connectedComponentIn U x) := hU_open.connectedComponentIn
    have hS_sub : connectedComponentIn U x ⊆ U := connectedComponentIn_subset U x
    have hS_ne : (connectedComponentIn U x).Nonempty := ⟨x, mem_connectedComponentIn hxU⟩
    have hS_bdd_below : BddBelow (connectedComponentIn U x) :=
      ⟨a₀, fun y hy => (hU_sub (hS_sub hy)).1.le⟩
    have hS_bdd_above : BddAbove (connectedComponentIn U x) :=
      ⟨b₀, fun y hy => (hU_sub (hS_sub hy)).2.le⟩
    set l : ℝ := sInf (connectedComponentIn U x)
    set u : ℝ := sSup (connectedComponentIn U x)
    have hl_ge : a₀ ≤ l := le_csInf hS_ne (fun y hy => (hU_sub (hS_sub hy)).1.le)
    have hu_le : u ≤ b₀ := csSup_le hS_ne (fun y hy => (hU_sub (hS_sub hy)).2.le)
    have hl_lt_x : l < x := by
      obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp hS_open x (mem_connectedComponentIn hxU)
      have hmem : x - δ / 2 ∈ connectedComponentIn U x :=
        hδ (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ0)]; linarith)
      exact lt_of_le_of_lt (csInf_le hS_bdd_below hmem) (by linarith)
    have hx_lt_u : x < u := by
      obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp hS_open x (mem_connectedComponentIn hxU)
      have hmem : x + δ / 2 ∈ connectedComponentIn U x :=
        hδ (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ0)]; linarith)
      exact lt_of_lt_of_le (by linarith) (le_csSup hS_bdd_above hmem)
    have hS_eq : connectedComponentIn U x = Set.Ioo l u := by
      ext y
      constructor
      · intro hy
        obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp hS_open y hy
        have h1 : y - δ / 2 ∈ connectedComponentIn U x :=
          hδ (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ0)]; linarith)
        have h2 : y + δ / 2 ∈ connectedComponentIn U x :=
          hδ (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ0)]; linarith)
        exact ⟨lt_of_le_of_lt (csInf_le hS_bdd_below h1) (by linarith),
               lt_of_lt_of_le (by linarith) (le_csSup hS_bdd_above h2)⟩
      · rintro ⟨hly, hyu⟩
        obtain ⟨y₁, hy₁, hy₁_lt⟩ := exists_lt_of_csInf_lt hS_ne hly
        obtain ⟨y₂, hy₂, hyu_lt⟩ := exists_lt_of_lt_csSup hS_ne hyu
        exact isPreconnected_connectedComponentIn.ordConnected.out hy₁ hy₂ ⟨hy₁_lt.le, hyu_lt.le⟩
    have hl_notU : l ∉ U := by
      intro hlU
      obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp hU_open l hlU
      obtain ⟨y, hyS, hylt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : l < l + δ / 2)
      have hy_ball : y ∈ Metric.ball l δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd_below hyS))]
        linarith
      have hconn_ball : IsPreconnected (Metric.ball l δ) := (convex_ball l δ).isPreconnected
      have hball_sub : Metric.ball l δ ⊆ connectedComponentIn U x := by
        have h1 : connectedComponentIn U x = connectedComponentIn U y :=
          connectedComponentIn_eq hyS
        rw [h1]
        exact hconn_ball.subset_connectedComponentIn hy_ball hδ
      have hmem : l - δ / 2 ∈ connectedComponentIn U x :=
        hball_sub (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ0)]; linarith)
      linarith [csInf_le hS_bdd_below hmem]
    have hu_notU : u ∉ U := by
      intro huU
      obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp hU_open u huU
      obtain ⟨y, hyS, hygt⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : u - δ / 2 < u)
      have hy_ball : y ∈ Metric.ball u δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_csSup hS_bdd_above hyS))]
        linarith
      have hconn_ball : IsPreconnected (Metric.ball u δ) := (convex_ball u δ).isPreconnected
      have hball_sub : Metric.ball u δ ⊆ connectedComponentIn U x := by
        have h1 : connectedComponentIn U x = connectedComponentIn U y :=
          connectedComponentIn_eq hyS
        rw [h1]
        exact hconn_ball.subset_connectedComponentIn hy_ball hδ
      have hmem : u + δ / 2 ∈ connectedComponentIn U x :=
        hball_sub (by rw [Metric.mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ0)]; linarith)
      linarith [le_csSup hS_bdd_above hmem]
    have hfl : f l = 0 := by
      rcases eq_or_lt_of_le hl_ge with heq | hl_gt
      · rw [← heq]; exact hfa
      · have hle : f l ≤ 0 := by
          by_contra hpos; push_neg at hpos
          exact hl_notU ⟨⟨hl_gt, lt_of_lt_of_le (lt_trans hl_lt_x hx_lt_u) hu_le⟩, hpos⟩
        exact le_antisymm hle (hf_nn l ⟨hl_ge, (lt_trans hl_lt_x hx_lt_u).le.trans hu_le⟩)
    have hfu : f u = 0 := by
      rcases eq_or_lt_of_le hu_le with heq | hu_lt
      · rw [heq]; exact hfb
      · have hle : f u ≤ 0 := by
          by_contra hpos; push_neg at hpos
          exact hu_notU ⟨⟨lt_of_le_of_lt hl_ge (lt_trans hl_lt_x hx_lt_u), hu_lt⟩, hpos⟩
        exact le_antisymm hle (hf_nn u ⟨hl_ge.trans (lt_trans hl_lt_x hx_lt_u).le, hu_le⟩)
    have hlen : u - l ≤ θ := by
      have hvol_le : volume (Set.Ioo l u) ≤ volume U := by
        rw [← hS_eq]; exact measure_mono hS_sub
      have hfin_U : volume U ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono hU_sub)
      have hr1 : volume.real (Set.Ioo l u) ≤ volume.real U :=
        ENNReal.toReal_mono hfin_U hvol_le
      rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)] at hr1
      exact hr1.trans hmeas
    exact ⟨l, u, hl_ge, lt_trans hl_lt_x hx_lt_u, hu_le, hS_eq, hfl, hfu, hlen⟩
  -- Pairwise disjointness & countability of `ι`:
  have hdisj_ι : Pairwise (fun S₁ S₂ : ι => Disjoint S₁.1 S₂.1) := by
    intro S₁ S₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rcases S₁.2 with ⟨x₁, _, hS₁⟩
    rcases S₂.2 with ⟨x₂, _, hS₂⟩
    have heq1 : connectedComponentIn U x₁ = connectedComponentIn U y :=
      connectedComponentIn_eq (hS₁ ▸ hy₁)
    have heq2 : connectedComponentIn U x₂ = connectedComponentIn U y :=
      connectedComponentIn_eq (hS₂ ▸ hy₂)
    apply hne
    exact Subtype.ext (by rw [hS₁, hS₂, heq1, heq2])
  have hcount_ι : Countable ι := by
    have hex_rat : ∀ S : ι, ∃ q : ℚ, (q : ℝ) ∈ S.1 := fun S => by
      obtain ⟨l, u, _, hlu, _, hSeq, _, _, _⟩ := hcomp_Ioo S
      obtain ⟨q, hql, hqu⟩ := exists_rat_btwn hlu
      exact ⟨q, hSeq ▸ ⟨hql, hqu⟩⟩
    choose g hg using hex_rat
    refine Function.Injective.countable (f := g) ?_
    intro S₁ S₂ hge
    by_contra hne
    have hdj := hdisj_ι hne
    exact Set.disjoint_left.mp hdj (hg S₁) (hge ▸ hg S₂)
  have hU_eq : U = ⋃ S : ι, S.1 := by
    ext x
    constructor
    · intro hxU
      exact Set.mem_iUnion.mpr ⟨⟨connectedComponentIn U x, x, hxU, rfl⟩, mem_connectedComponentIn hxU⟩
    · intro hx
      obtain ⟨⟨S, y, _, rfl⟩, hy⟩ := Set.mem_iUnion.mp hx
      exact connectedComponentIn_subset U y hy
  have hmeas_S : ∀ S : ι, MeasurableSet S.1 := fun S => by
    obtain ⟨l, u, _, _, _, hSeq, _, _, _⟩ := hcomp_Ioo S
    rw [hSeq]; exact measurableSet_Ioo
  -- Integrability on `U ⊆ (a₀, b₀)`:
  have hint_f2_Icc : IntegrableOn (fun t => f t ^ 2) (Set.Icc a₀ b₀) volume :=
    (hf_cont.pow 2).integrableOn_compact isCompact_Icc
  have hint_f'2_Icc : IntegrableOn (fun t => f' t ^ 2) (Set.Icc a₀ b₀) volume :=
    (hf'.pow 2).integrableOn_compact isCompact_Icc
  have hint_f2_U : IntegrableOn (fun t => f t ^ 2) (⋃ S : ι, S.1) volume :=
    hint_f2_Icc.mono_set (hU_eq ▸ hU_sub.trans Set.Ioo_subset_Icc_self)
  have hint_f'2_U : IntegrableOn (fun t => f' t ^ 2) (⋃ S : ι, S.1) volume :=
    hint_f'2_Icc.mono_set (hU_eq ▸ hU_sub.trans Set.Ioo_subset_Icc_self)
  -- `∫_{a₀}^{b₀} f² = ∫_U f²` because `f = 0` on `(a₀, b₀) \ U`!
  have hI_eq_U : (∫ t in a₀..b₀, f t ^ 2) = ∫ t in U, f t ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    have hsplit := MeasureTheory.setIntegral_union (s := U) (t := Set.Ioo a₀ b₀ \ U)
      disjoint_sdiff_self_right (measurableSet_Ioo.diff hU_open.measurableSet)
      (hint_f2_Icc.mono_set (hU_sub.trans Set.Ioo_subset_Icc_self))
      (hint_f2_Icc.mono_set (Set.diff_subset.trans Set.Ioo_subset_Icc_self))
    rw [Set.union_diff_cancel hU_sub] at hsplit
    have hzero : ∫ t in Set.Ioo a₀ b₀ \ U, f t ^ 2 = 0 := by
      refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun t ht => ?_)
      have hle : f t ≤ 0 := by
        by_contra hpos; push_neg at hpos
        exact ht.2 ⟨ht.1, hpos⟩
      have h0 : f t = 0 := le_antisymm hle (hf_nn t (Set.Ioo_subset_Icc_self ht.1))
      simp [h0]
    linarith
  -- Apply `wirtinger_interval` on each component `S ∈ ι` and sum!
  have hterm_le : ∀ S : ι,
      (∫ t in S.1, f t ^ 2) ≤ (θ / Real.pi) ^ 2 * (∫ t in S.1, f' t ^ 2) := by
    intro S
    obtain ⟨l, u, hla, hlu, hub, hSeq, hfl, hfu, hlen⟩ := hcomp_Ioo S
    rw [hSeq, MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hlu.le,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hlu.le]
    have hsub_lu : Set.Icc l u ⊆ Set.Icc a₀ b₀ := fun t ht => ⟨hla.trans ht.1, ht.2.trans hub⟩
    have hw := wirtinger_interval hlu (fun t ht => hf t (hsub_lu ht)) (hf'.mono hsub_lu) hfl hfu
    have hpow : ((u - l) / Real.pi) ^ 2 ≤ (θ / Real.pi) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hlen Real.pi_pos.le) 2
    have hnn_int : 0 ≤ ∫ t in l..u, f' t ^ 2 :=
      intervalIntegral.integral_nonneg hlu.le (fun _ _ => sq_nonneg _)
    exact hw.trans (mul_le_mul_of_nonneg_right hpow hnn_int)
  have hsum1 := MeasureTheory.hasSum_integral_iUnion hmeas_S hdisj_ι hint_f2_U
  have hsum2 := MeasureTheory.hasSum_integral_iUnion hmeas_S hdisj_ι hint_f'2_U
  have hle_U : (∫ t in U, f t ^ 2) ≤ (θ / Real.pi) ^ 2 * (∫ t in U, f' t ^ 2) := by
    rw [hU_eq, MeasureTheory.integral_iUnion hmeas_S hdisj_ι hint_f2_U,
      MeasureTheory.integral_iUnion hmeas_S hdisj_ι hint_f'2_U, ← tsum_mul_left]
    exact hsum1.summable.tsum_le_tsum hterm_le (hsum2.summable.mul_left _)
  have hU_le_all : (∫ t in U, f' t ^ 2) ≤ ∫ t in a₀..b₀, f' t ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    exact MeasureTheory.setIntegral_mono_set
      (hint_f'2_Icc.mono_set Set.Ioo_subset_Icc_self)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ hx => hU_sub hx)
  rw [hI_eq_U]
  exact hle_U.trans (mul_le_mul_of_nonneg_left hU_le_all (sq_nonneg _))

/-- Sum of positive angular measures of `k` pairwise disjoint phases on `∂B(z₀, r)` is `≤ 2π`. -/
theorem posAngleMeasure_sum_le {k : ℕ} {w : Fin k → ℂ → ℝ} {z₀ : ℂ} {R r : ℝ}
    (hw : ∀ i, IsSubharmonicPhase (w i) z₀ R)
    (hdisj : ∀ i j, i ≠ j → ∀ z ∈ Metric.ball z₀ R, w i z * w j z = 0)
    (hr0 : 0 < r) (hrR : r < R) :
    (∑ i : Fin k, posAngleMeasure (w i) z₀ r) ≤ 2 * Real.pi := by
  let U : Fin k → Set ℝ := fun i =>
    {θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) |
      0 < w i (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))}
  have hU_meas : ∀ i, MeasurableSet (U i) := fun i => by
    have hcont : ContinuousOn (fun θ : ℝ => w i (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (Set.Ioo 0 (2 * Real.pi)) :=
      (hw i).continuousOn.comp (by fun_prop) (fun θ _ => by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrR)
    have hopen : IsOpen (Set.Ioo 0 (2 * Real.pi) ∩
        (fun θ : ℝ => w i (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ⁻¹' Set.Ioi 0) :=
      hcont.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
    have hopen' : IsOpen (U i) := by convert hopen using 1; ext θ; simp [U]
    exact hopen'.measurableSet
  have hU_disj : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro θ hθi hθj
    have hz : z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrR
    have hprod := hdisj i j hij _ hz
    exact ne_of_gt (mul_pos hθi.2 hθj.2) hprod
  have hU_sub : (⋃ i : Fin k, U i) ⊆ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
    Set.iUnion_subset (fun _ _ h => h.1)
  have hvol_eq : ∑ i : Fin k, volume (U i) = volume (⋃ i : Fin k, U i) :=
    ((measure_iUnion hU_disj hU_meas).trans (tsum_fintype _)).symm
  have hvol_le : volume (⋃ i : Fin k, U i) ≤ volume (Set.Ioo (0 : ℝ) (2 * Real.pi)) :=
    measure_mono hU_sub
  have hfin : ∀ i : Fin k, volume (U i) ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono (fun _ h => h.1))
  unfold posAngleMeasure
  simp_rw [Measure.real]
  rw [← ENNReal.toReal_sum (fun i _ => hfin i), hvol_eq]
  have hfin_Ioo : volume (Set.Ioo (0 : ℝ) (2 * Real.pi)) ≠ ⊤ := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have h1 := ENNReal.toReal_mono hfin_Ioo hvol_le
  rwa [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)] at h1

/-- Circle-slice Wirtinger energy inequality for a regularized phase `regPhase ε w`:
    whenever `w` vanishes somewhere on `∂B(z₀, r)` and `posAngleMeasure w z₀ r ≤ θ` (`0 < θ`),
    `I_{w_ε}(z₀, r) ≤ (θ * r / (2 π)) * e_{w_ε}(z₀, r)`. -/
theorem reg_circle_energy_flux_wirtinger {w : ℂ → ℝ} {z₀ : ℂ} {R r θ ε : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hr0 : 0 < r) (hrR : r < R) (hθ : 0 < θ) (hε : 0 < ε)
    (hzero : ∃ θ₀ : ℝ, w (z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) = 0)
    (hmeas : posAngleMeasure w z₀ r ≤ θ) :
    dirichletEnergy (regPhase ε w) z₀ r ≤
      (θ * r / (2 * Real.pi)) * circleEnergyDensity (regPhase ε w) z₀ r := by
  obtain ⟨θ₀, hθ₀_zero⟩ := hzero
  obtain ⟨hcd, hbounds, _, hlap⟩ := hw.reg_properties hε
  have hcore := c2_subharmonic_core_bounds hcd (fun z hz => (hbounds z hz).1) hlap
  have hflux := hcore.2.1 r hr0 hrR
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  -- Define `f(φ) = w_ε(z₀ + r e^{iφ})`, `f'(φ) = ∂_φ f(φ)`, `g(φ) = r * ∂_r w_ε(z₀ + r e^{iφ})`.
  let f : ℝ → ℝ := fun φ => regPhase ε w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
  let f' : ℝ → ℝ := fun φ =>
    r * (-Real.sin φ * partialX (regPhase ε w) (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) +
         Real.cos φ * partialY (regPhase ε w) (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
  let g : ℝ → ℝ := fun φ =>
    r * (Real.cos φ * partialX (regPhase ε w) (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) +
         Real.sin φ * partialY (regPhase ε w) (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
  have hball_φ : ∀ φ : ℝ, z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := fun φ => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrR
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w)) (Metric.ball z₀ R) := fun z hz =>
    ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
  have hvx_c : ContinuousOn (partialX (regPhase ε w)) (Metric.ball z₀ R) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn
  have hvy_c : ContinuousOn (partialY (regPhase ε w)) (Metric.ball z₀ R) :=
    ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn
  have hcurve : Continuous (fun φ : ℝ => z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) := by fun_prop
  have hf_c : Continuous f := hcd.continuousOn.comp_continuous hcurve hball_φ
  have hf'_c : Continuous f' :=
    continuous_const.mul ((Real.continuous_sin.neg.mul (hvx_c.comp_continuous hcurve hball_φ)).add
      (Real.continuous_cos.mul (hvy_c.comp_continuous hcurve hball_φ)))
  have hg_c : Continuous g :=
    continuous_const.mul ((Real.continuous_cos.mul (hvx_c.comp_continuous hcurve hball_φ)).add
      (Real.continuous_sin.mul (hvy_c.comp_continuous hcurve hball_φ)))
  have h2pi_exp : ∀ φ : ℝ, Complex.exp (((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((φ : ℂ) * Complex.I) := fun φ => by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
    rw [h2pi, mul_one]
  have hf_per : Function.Periodic f (2 * Real.pi) := fun φ => by dsimp [f]; rw [h2pi_exp]
  have hf'_per : Function.Periodic f' (2 * Real.pi) := fun φ => by
    dsimp [f']; rw [h2pi_exp, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hg_per : Function.Periodic g (2 * Real.pi) := fun φ => by
    dsimp [g]; rw [h2pi_exp, Real.sin_add_two_pi, Real.cos_add_two_pi]
  -- Measure of `{φ ∈ (θ₀, θ₀ + 2π) | 0 < f φ}` is `≤ posAngleMeasure w z₀ r ≤ θ` (by periodicity + `f ≤ w`)!
  have hmeas_shift : MeasureTheory.volume.real {φ ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi) | 0 < f φ} ≤ θ := by
    have hsub1 : {φ ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi) | 0 < f φ} ⊆
        {φ ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi) | 0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} :=
      fun φ hφ => ⟨hφ.1, lt_of_lt_of_le hφ.2 (hbounds _ (hball_φ φ)).2⟩
    -- Prove `volume {φ ∈ Ioo θ₀ (θ₀ + 2π) | 0 < w(...)} = volume {φ ∈ Ioo 0 (2π) | 0 < w(...)}`
    -- via `∫ indicator` and `Function.Periodic.intervalIntegral_add_eq`!
    let ind : ℝ → ℝ := fun φ => if 0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) then 1 else 0
    have hind_per : Function.Periodic ind (2 * Real.pi) := fun φ => by dsimp [ind]; rw [h2pi_exp]
    have hopen_set : IsOpen {φ : ℝ | 0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} :=
      isOpen_lt continuous_const (ContinuousOn.comp_continuous hw.continuousOn hcurve hball_φ)
    have hind_int_eq : ∀ a : ℝ,
        (∫ φ in a..(a + 2 * Real.pi), ind φ) =
          volume.real {φ ∈ Set.Ioo a (a + 2 * Real.pi) |
            0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} := by
      intro a
      rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
      have hS_eq : {φ ∈ Set.Ioo a (a + 2 * Real.pi) |
            0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} =
          Set.Ioo a (a + 2 * Real.pi) ∩ {φ : ℝ | 0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} := by
        ext φ; simp
      have hset_eq : (Set.Ioo a (a + 2 * Real.pi)).indicator ind =
          (Set.Ioo a (a + 2 * Real.pi) ∩ {φ : ℝ | 0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))}).indicator (fun _ => (1 : ℝ)) := by
        ext φ
        by_cases h1 : φ ∈ Set.Ioo a (a + 2 * Real.pi)
        · by_cases h2 : 0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
          · have h12 : φ ∈ Set.Ioo a (a + 2 * Real.pi) ∩ {φ : ℝ | 0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} := ⟨h1, h2⟩
            rw [Set.indicator_of_mem h1, Set.indicator_of_mem h12]; simp [ind, h2]
          · have hnot12 : φ ∉ Set.Ioo a (a + 2 * Real.pi) ∩ {φ : ℝ | 0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} :=
              fun h => h2 h.2
            rw [Set.indicator_of_mem h1, Set.indicator_of_notMem hnot12]; simp [ind, h2]
        · have hnot12 : φ ∉ Set.Ioo a (a + 2 * Real.pi) ∩ {φ : ℝ | 0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} :=
            fun h => h1 h.1
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hnot12]
      rw [hS_eq, ← MeasureTheory.integral_indicator measurableSet_Ioo, hset_eq,
        MeasureTheory.integral_indicator (isOpen_Ioo.inter hopen_set).measurableSet,
        MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    have hvol_eq : volume.real {φ ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi) |
          0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} =
        posAngleMeasure w z₀ r := by
      rw [← hind_int_eq θ₀, hind_per.intervalIntegral_add_eq θ₀ 0, hind_int_eq 0, zero_add]
      rfl
    have hfin : volume {φ ∈ Set.Ioo θ₀ (θ₀ + 2 * Real.pi) |
          0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        (measure_mono (fun _ h => h.1))
    exact (ENNReal.toReal_mono hfin (measure_mono hsub1)).trans (hvol_eq.le.trans hmeas)
  -- Apply `wirtinger_open_subset_interval` on `[θ₀, θ₀ + 2π]`, then `wirtinger_flux_le_energy`!
  have hf0 : f θ₀ = 0 := by dsimp [f, regPhase, smoothPosApprox]; rw [hθ₀_zero, if_pos hε.le]
  have hf2pi : f (θ₀ + 2 * Real.pi) = 0 := by rw [hf_per θ₀, hf0]
  have hwirt := wirtinger_open_subset_interval (by linarith : θ₀ < θ₀ + 2 * Real.pi) hθ
    (fun φ _ => (hbounds _ (hball_φ φ)).1)
    (fun φ _ => hasDerivAt_polar_angular ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds (hball_φ φ))).differentiableAt (by norm_num)))
    hf'_c.continuousOn hf0 hf2pi hmeas_shift
  have hwf := wirtinger_flux_le_energy (by linarith : θ₀ ≤ θ₀ + 2 * Real.pi) hθ
    hf_c.continuousOn hf'_c.continuousOn hg_c.continuousOn hwirt
  -- Shift integrals back from `[θ₀, θ₀ + 2π]` to `[0, 2π]`!
  have hfg_eq : (∫ φ in θ₀..(θ₀ + 2 * Real.pi), f φ * g φ) =
      r * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        regPhase ε w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
          (Real.cos φ * partialX (regPhase ε w) (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) +
           Real.sin φ * partialY (regPhase ε w) (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) := by
    have hper := (show Function.Periodic (fun φ => f φ * g φ) (2 * Real.pi) from
      fun φ => by dsimp; rw [hf_per φ, hg_per φ]).intervalIntegral_add_eq θ₀ 0
    rw [hper, zero_add, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun φ _ => by dsimp [f, g]; ring)
  have he_eq : (∫ φ in θ₀..(θ₀ + 2 * Real.pi), (g φ ^ 2 + f' φ ^ 2)) =
      r * circleEnergyDensity (regPhase ε w) z₀ r := by
    have hper := (show Function.Periodic (fun φ => g φ ^ 2 + f' φ ^ 2) (2 * Real.pi) from
      fun φ => by dsimp; rw [hg_per φ, hf'_per φ]).intervalIntegral_add_eq θ₀ 0
    rw [hper, zero_add]
    unfold circleEnergyDensity
    rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun φ _ => ?_)
    have hz := hball_φ φ
    set z : ℂ := z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
    have hphase_eq : phaseGradSq (regPhase ε w) z = gradSqReal (regPhase ε w) z := by
      unfold phaseGradSq; split_ifs with hpos
      · rfl
      · have hv0 : regPhase ε w z = 0 := le_antisymm (not_lt.mp hpos) (hbounds z hz).1
        have hmin : IsLocalMin (regPhase ε w) z := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
          rw [hv0]; exact (hbounds u hu).1
        simp [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]
    rw [hphase_eq, gradSqReal]
    have hid := polar_grad_sq_eq φ (partialX (regPhase ε w) z) (partialY (regPhase ε w) z)
    dsimp [g, f']
    linear_combination r ^ 2 * hid
  rw [hfg_eq, he_eq] at hwf
  have hcomb : dirichletEnergy (regPhase ε w) z₀ r ≤
      (θ / (2 * Real.pi)) * (r * circleEnergyDensity (regPhase ε w) z₀ r) :=
    hflux.trans hwf
  have hrew : (θ / (2 * Real.pi)) * (r * circleEnergyDensity (regPhase ε w) z₀ r) =
      (θ * r / (2 * Real.pi)) * circleEnergyDensity (regPhase ε w) z₀ r := by ring
  linarith

/-- Circle-slice Wirtinger energy inequality for `w` itself (taking `ε ↓ 0`). -/
theorem circle_energy_flux_wirtinger {w : ℂ → ℝ} {z₀ : ℂ} {R r θ : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hr0 : 0 < r) (hrR : r < R) (hθ : 0 < θ)
    (hzero : ∃ θ₀ : ℝ, w (z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) = 0)
    (hmeas : posAngleMeasure w z₀ r ≤ θ) :
    dirichletEnergy w z₀ r ≤ (θ * r / (2 * Real.pi)) * circleEnergyDensity w z₀ r := by
  have hlim_l := (hw.reg_tendsto_all hr0 hrR).2.2.2.1
  have hlim_r := (tendsto_const_nhds (x := θ * r / (2 * Real.pi))).mul (hw.reg_tendsto_all hr0 hrR).2.2.1
  exact le_of_tendsto_of_tendsto hlim_l hlim_r
    (Filter.eventually_of_mem self_mem_nhdsWithin (fun ε hε =>
      reg_circle_energy_flux_wirtinger hw hr0 hrR hθ hε hzero hmeas))

/-- **Lemma 4.1(b) — Single-Phase Linear Energy Growth (used in Prop 4.3 intermediate phase):**
    If `w₁, w₂` are disjoint `IsSubharmonicPhase`s on `B(z₀, R)`, `0 < r₁ ≤ r₂ < R`,
    `0 < I_{w₁}(z₀, r₁)`, and `w₂` is positive somewhere in `B(z₀, r₁)`, then
    `(r₂ / r₁) * I_{w₁}(z₀, r₁) ≤ I_{w₁}(z₀, r₂)`. -/
theorem lemma_4_1_b_one_phase_growth {w₁ w₂ : ℂ → ℝ} {z₀ : ℂ} {R r₁ r₂ : ℝ}
    (hw₁ : IsSubharmonicPhase w₁ z₀ R) (hw₂ : IsSubharmonicPhase w₂ z₀ R)
    (hdisj : ∀ z ∈ Metric.ball z₀ R, w₁ z * w₂ z = 0)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂R : r₂ < R)
    (hI₁ : 0 < dirichletEnergy w₁ z₀ r₁)
    (hw₂_pos : ∃ y ∈ Metric.ball z₀ r₁, 0 < w₂ y) :
    (r₂ / r₁) * dirichletEnergy w₁ z₀ r₁ ≤ dirichletEnergy w₁ z₀ r₂ := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  -- For all sufficiently small `ε > 0`, `I_{w₁_ε}(r₁) > 0`, and on `[r₁, r₂]`,
  -- `d/dr (log(I_{w₁_ε}(r) / r)) ≥ 0` because `r e_{w₁_ε}(r) ≥ I_{w₁_ε}(r)`!
  have hlim₁ := (hw₁.reg_tendsto_all hr₁ (lt_of_le_of_lt hr₁₂ hr₂R)).2.2.2.1
  have hlim₂ := (hw₁.reg_tendsto_all (lt_of_lt_of_le hr₁ hr₁₂) hr₂R).2.2.2.1
  have hev_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < dirichletEnergy (regPhase ε w₁) z₀ r₁ :=
    hlim₁.eventually (Ioi_mem_nhds hI₁)
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hlim₁) hlim₂ ?_
  filter_upwards [self_mem_nhdsWithin, hev_pos] with ε hε hIε_pos
  obtain ⟨hcd, hbounds, _, hlap⟩ := hw₁.reg_properties hε
  have hcore := c2_subharmonic_core_bounds hcd (fun z hz => (hbounds z hz).1) hlap
  have hIε_pos_all : ∀ r ∈ Set.Icc r₁ r₂, 0 < dirichletEnergy (regPhase ε w₁) z₀ r := by
    intro r hr
    -- `dirichletEnergy (regPhase ε w₁) z₀` is monotone on `[r₁, r₂]` since its deriv is `≥ 0`!
    have hmono : MonotoneOn (fun s => dirichletEnergy (regPhase ε w₁) z₀ s) (Set.Icc r₁ r₂) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc r₁ r₂)
      · exact fun s hs => (hcore.2.2.2 s (lt_of_lt_of_le hr₁ hs.1) (lt_of_le_of_lt hs.2 hr₂R)).continuousAt.continuousWithinAt
      · exact fun s hs => (hcore.2.2.2 s (lt_of_lt_of_le hr₁ (interior_subset hs).1)
          (lt_of_le_of_lt (interior_subset hs).2 hr₂R)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hsm := interior_subset hs
        rw [(hcore.2.2.2 s (lt_of_lt_of_le hr₁ hsm.1) (lt_of_le_of_lt hsm.2 hr₂R)).deriv]
        unfold circleEnergyDensity
        exact mul_nonneg (hr₁.le.trans hsm.1) (intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _))
    exact lt_of_lt_of_le hIε_pos (hmono ⟨le_rfl, hr₁₂⟩ hr hr.1)
  -- `g(r) := log(I_{w₁_ε}(r)) - log r` is monotone on `[r₁, r₂]`!
  let g : ℝ → ℝ := fun r => Real.log (dirichletEnergy (regPhase ε w₁) z₀ r) - Real.log r
  have hg_d : ∀ r ∈ Set.Icc r₁ r₂,
      HasDerivAt g (circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r - r⁻¹) r := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hr₁ hr.1
    exact ((hcore.2.2.2 r hr0 (lt_of_le_of_lt hr.2 hr₂R)).log (hIε_pos_all r hr).ne').sub
      (Real.hasDerivAt_log hr0.ne')
  have hg_mono : MonotoneOn g (Set.Icc r₁ r₂) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc r₁ r₂)
    · exact fun r hr => (hg_d r hr).continuousAt.continuousWithinAt
    · exact fun r hr => (hg_d r (interior_subset hr)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hrm := interior_subset hr
      have hr0 : 0 < r := lt_of_lt_of_le hr₁ hrm.1
      have hrR : r < R := lt_of_le_of_lt hrm.2 hr₂R
      rw [(hg_d r hrm).deriv]
      -- Find zero of `w₁` on `∂B(z₀, r)` via `hw₂.max_principle_pos`!
      rcases hw₂_pos with ⟨y, hy, hypos⟩
      obtain ⟨θ₀, _, hθ₀_pos⟩ := hw₂.max_principle_pos hr0 hrR ⟨y, Metric.ball_subset_ball hrm.1 hy, hypos⟩
      have hz_ball : z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrR
      have hw₁_0 : w₁ (z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) = 0 :=
        (mul_eq_zero.mp (hdisj _ hz_ball)).resolve_right hθ₀_pos.ne'
      have hmeas_2pi : posAngleMeasure w₁ z₀ r ≤ 2 * Real.pi := by
        unfold posAngleMeasure
        rw [Measure.real]
        have hfin : volume (Set.Ioo (0 : ℝ) (2 * Real.pi)) ≠ ⊤ := by
          rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
        exact (ENNReal.toReal_mono hfin (measure_mono (show {θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | 0 < w₁ (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))} ⊆ Set.Ioo (0 : ℝ) (2 * Real.pi) from fun _ h => h.1))).trans_eq
          (by rw [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal h2pi_pos.le])
      have hwirt := reg_circle_energy_flux_wirtinger hw₁ hr0 hrR h2pi_pos hε ⟨θ₀, hw₁_0⟩ hmeas_2pi
      have hsimp : 2 * Real.pi * r / (2 * Real.pi) = r := by field_simp [Real.pi_pos.ne']
      rw [hsimp] at hwirt
      have hIp := hIε_pos_all r hrm
      have hdiv : r⁻¹ ≤ circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r := by
        rw [inv_eq_one_div, div_le_div_iff₀ hr0 hIp]; linarith
      linarith
  have hle := hg_mono ⟨le_rfl, hr₁₂⟩ ⟨hr₁₂, le_rfl⟩ hr₁₂
  dsimp [g] at hle
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr₁₂
  have hI₂_pos : 0 < dirichletEnergy (regPhase ε w₁) z₀ r₂ := hIε_pos_all r₂ ⟨hr₁₂, le_rfl⟩
  have hlog : Real.log ((r₂ / r₁) * dirichletEnergy (regPhase ε w₁) z₀ r₁) ≤
      Real.log (dirichletEnergy (regPhase ε w₁) z₀ r₂) := by
    rw [Real.log_mul (div_pos hr₂ hr₁).ne' hIε_pos.ne', Real.log_div hr₂.ne' hr₁.ne']
    linarith
  exact (Real.log_le_log_iff (by positivity) hI₂_pos).mp hlog

/-- **Lemma 4.1(b) — Full Planar Multiphase Energy Growth:**
    For `k ≥ 2` pairwise disjoint `IsSubharmonicPhase`s `w₁, …, w_k` on `B(z₀, R)` and
    `0 < r₁ ≤ r₂ < R` with `I_{w_i}(z₀, r₁) > 0` for all `i`,
    `(r₂ / r₁)^(k²) ≤ ∏_{i=1}^k (I_{w_i}(z₀, r₂) / I_{w_i}(z₀, r₁))`. -/
theorem lemma_4_1_b_multiphase_growth {k : ℕ} (hk : 2 ≤ k) {w : Fin k → ℂ → ℝ} {z₀ : ℂ}
    {R r₁ r₂ : ℝ}
    (hw : ∀ i, IsSubharmonicPhase (w i) z₀ R)
    (hdisj : ∀ i j, i ≠ j → ∀ z ∈ Metric.ball z₀ R, w i z * w j z = 0)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂R : r₂ < R)
    (hI_pos : ∀ i, 0 < dirichletEnergy (w i) z₀ r₁) :
    (r₂ / r₁) ^ (k ^ 2) ≤
      ∏ i : Fin k, (dirichletEnergy (w i) z₀ r₂ / dirichletEnergy (w i) z₀ r₁) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  -- First, for every `i`, since `I_{w_i}(r₁) > 0`, `w_i` is positive somewhere in `B(z₀, r₁)`!
  have hex_pos : ∀ i : Fin k, ∃ y ∈ Metric.ball z₀ r₁, 0 < w i y := by
    intro i
    by_contra hall
    push_neg at hall
    have hzero : dirichletEnergy (w i) z₀ r₁ = 0 := by
      unfold dirichletEnergy
      rw [intervalIntegral.integral_of_le hr₁.le, ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
      refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun ρ hρ => ?_)
      unfold circleEnergyDensity
      have hinner : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          phaseGradSq (w i) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) = 0 := by
        rw [intervalIntegral.integral_of_le h2pi_pos.le]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (fun θ _ => ?_)
        have hz : z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ r₁ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hρ.2
        unfold phaseGradSq
        rw [if_neg (not_lt.mpr (hall _ hz))]
      rw [hinner, mul_zero]
    linarith [hI_pos i]
  -- Consequently, for every `i` and `r ∈ [r₁, r₂]`, `posAngleMeasure (w i) z₀ r > 0`!
  have hθ_pos : ∀ i : Fin k, ∀ r ∈ Set.Icc r₁ r₂, 0 < posAngleMeasure (w i) z₀ r := by
    intro i r hr
    have hr0 : 0 < r := lt_of_lt_of_le hr₁ hr.1
    have hrR : r < R := lt_of_le_of_lt hr.2 hr₂R
    obtain ⟨y, hy, hypos⟩ := hex_pos i
    obtain ⟨θ₀, hθ₀_mem, hθ₀_pos⟩ := (hw i).max_principle_pos hr0 hrR ⟨y, Metric.ball_subset_ball hr.1 hy, hypos⟩
    -- Continuous `φ ↦ w i (z₀ + r e^{iφ})` is `> 0` at `θ₀ ∈ [0, 2π]`, hence `> 0` on a nonempty
    -- open subinterval `(a, b) ⊆ (0, 2π)`!
    have hcont : Continuous (fun φ : ℝ => w i (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) :=
      (hw i).continuousOn.comp_continuous (by fun_prop) (fun φ => by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrR)
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := θ₀))
      (w i (z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) / 2) (half_pos hθ₀_pos)
    set a : ℝ := max 0 (θ₀ - δ / 2)
    set b : ℝ := min (2 * Real.pi) (θ₀ + δ / 2)
    have hab : a < b := by
      dsimp [a, b]
      rcases eq_or_lt_of_le hθ₀_mem.1 with h0 | h0
      · rw [← h0]; simp only [zero_sub, zero_add]
        rw [max_eq_left (by linarith), lt_min_iff]
        exact ⟨h2pi_pos, half_pos hδ0⟩
      · rcases eq_or_lt_of_le hθ₀_mem.2 with h2p | h2p
        · rw [h2p]; rw [min_eq_left (by linarith), max_lt_iff]
          exact ⟨h2pi_pos, by linarith⟩
        · exact max_lt (lt_min h2pi_pos (by linarith)) (lt_min (by linarith) (by linarith))
    have hsub : Set.Ioo a b ⊆ {φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) |
        0 < w i (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} := by
      intro φ hφ
      refine ⟨⟨lt_of_le_of_lt (le_max_left _ _) hφ.1, lt_of_lt_of_le hφ.2 (min_le_left _ _)⟩, ?_⟩
      have hd : dist φ θ₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : θ₀ - δ / 2 ≤ a := le_max_right _ _
        have h2 : b ≤ θ₀ + δ / 2 := min_le_right _ _
        exact ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
      have h3 := hδ hd
      rw [Real.dist_eq] at h3
      linarith [(abs_lt.mp h3).1]
    have hfin : volume {φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) |
        0 < w i (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        (measure_mono (fun _ h => h.1))
    unfold posAngleMeasure
    rw [Measure.real]
    have hle := ENNReal.toReal_mono hfin (measure_mono hsub)
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] at hle
    exact lt_of_lt_of_le (sub_pos.mpr hab) hle
  -- For all sufficiently small `ε > 0`, `dirichletEnergy (regPhase ε (w i)) z₀ r₁ > 0` for all `i`,
  -- so `lemma_4_1_multiphase_ode_growth` applies directly!
  have hlim₁ : ∀ i : Fin k,
      Tendsto (fun ε => dirichletEnergy (regPhase ε (w i)) z₀ r₁) (𝓝[>] (0 : ℝ))
        (𝓝 (dirichletEnergy (w i) z₀ r₁)) :=
    fun i => ((hw i).reg_tendsto_all hr₁ (lt_of_le_of_lt hr₁₂ hr₂R)).2.2.2.1
  have hlim₂ : ∀ i : Fin k,
      Tendsto (fun ε => dirichletEnergy (regPhase ε (w i)) z₀ r₂) (𝓝[>] (0 : ℝ))
        (𝓝 (dirichletEnergy (w i) z₀ r₂)) :=
    fun i => ((hw i).reg_tendsto_all (lt_of_lt_of_le hr₁ hr₁₂) hr₂R).2.2.2.1
  have hlim_prod : Tendsto (fun ε =>
      ∏ i : Fin k, (dirichletEnergy (regPhase ε (w i)) z₀ r₂ /
                    dirichletEnergy (regPhase ε (w i)) z₀ r₁))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∏ i : Fin k, (dirichletEnergy (w i) z₀ r₂ / dirichletEnergy (w i) z₀ r₁))) := by
    have hgen : ∀ s : Finset (Fin k),
        Tendsto (fun ε => ∏ i ∈ s, (dirichletEnergy (regPhase ε (w i)) z₀ r₂ /
          dirichletEnergy (regPhase ε (w i)) z₀ r₁))
          (𝓝[>] (0 : ℝ))
          (𝓝 (∏ i ∈ s, (dirichletEnergy (w i) z₀ r₂ / dirichletEnergy (w i) z₀ r₁))) := by
      intro s
      refine Finset.induction_on s (by simpa using tendsto_const_nhds) ?_
      intro a s ha ih
      simpa only [Finset.prod_insert ha, Pi.div_apply] using ((hlim₂ a).div (hlim₁ a) (hI_pos a).ne').mul ih
    exact hgen Finset.univ
  have hev_all : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : Fin k, 0 < dirichletEnergy (regPhase ε (w i)) z₀ r₁ :=
    Filter.eventually_all.mpr (fun i => (hlim₁ i).eventually (Ioi_mem_nhds (hI_pos i)))
  refine ge_of_tendsto hlim_prod ?_
  filter_upwards [self_mem_nhdsWithin, hev_all] with ε hε hIε_pos
  refine lemma_4_1_multiphase_ode_growth k hk hr₁ hr₁₂
    (fun i r => dirichletEnergy (regPhase ε (w i)) z₀ r)
    (fun i r => circleEnergyDensity (regPhase ε (w i)) z₀ r)
    (fun i r => posAngleMeasure (w i) z₀ r) ?_ ?_ hθ_pos ?_ ?_
  · intro i r hr
    obtain ⟨hcd, hbounds, _, hlap⟩ := (hw i).reg_properties hε
    have hcore := c2_subharmonic_core_bounds hcd (fun z hz => (hbounds z hz).1) hlap
    have hmono : MonotoneOn (fun s => dirichletEnergy (regPhase ε (w i)) z₀ s) (Set.Icc r₁ r₂) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc r₁ r₂)
      · exact fun s hs => (hcore.2.2.2 s (lt_of_lt_of_le hr₁ hs.1) (lt_of_le_of_lt hs.2 hr₂R)).continuousAt.continuousWithinAt
      · exact fun s hs => (hcore.2.2.2 s (lt_of_lt_of_le hr₁ (interior_subset hs).1)
          (lt_of_le_of_lt (interior_subset hs).2 hr₂R)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hsm := interior_subset hs
        rw [(hcore.2.2.2 s (lt_of_lt_of_le hr₁ hsm.1) (lt_of_le_of_lt hsm.2 hr₂R)).deriv]
        unfold circleEnergyDensity
        exact mul_nonneg (hr₁.le.trans hsm.1) (intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _))
    exact lt_of_lt_of_le (hIε_pos i) (hmono ⟨le_rfl, hr₁₂⟩ hr hr.1)
  · intro i r hr
    obtain ⟨hcd, hbounds, _, hlap⟩ := (hw i).reg_properties hε
    exact (c2_subharmonic_core_bounds hcd (fun z hz => (hbounds z hz).1) hlap).2.2.2 r
      (lt_of_lt_of_le hr₁ hr.1) (lt_of_le_of_lt hr.2 hr₂R)
  · intro r hr
    exact posAngleMeasure_sum_le hw hdisj (lt_of_lt_of_le hr₁ hr.1) (lt_of_le_of_lt hr.2 hr₂R)
  · intro i r hr
    have hr0 : 0 < r := lt_of_lt_of_le hr₁ hr.1
    have hrR : r < R := lt_of_le_of_lt hr.2 hr₂R
    -- Pick any `j ≠ i` (exists since `2 ≤ k`) to get a zero of `w i` on `∂B(z₀, r)`!
    have hex_j : ∃ j : Fin k, j ≠ i := by
      by_cases hi0 : i.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congr_arg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congr_arg Fin.val h; dsimp at this; omega⟩
    obtain ⟨j, hji⟩ := hex_j
    obtain ⟨yj, hyj, hyj_pos⟩ := hex_pos j
    obtain ⟨θ₀, _, hθ₀_pos⟩ := (hw j).max_principle_pos hr0 hrR ⟨yj, Metric.ball_subset_ball hr.1 hyj, hyj_pos⟩
    have hz_ball : z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrR
    have hwi_zero : w i (z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) = 0 :=
      (mul_eq_zero.mp (hdisj i j hji.symm _ hz_ball)).resolve_right hθ₀_pos.ne'
    have hwirt := reg_circle_energy_flux_wirtinger (hw i) hr0 hrR (hθ_pos i r hr) hε ⟨θ₀, hwi_zero⟩ le_rfl
    obtain ⟨hcd, hbounds, _, hlap⟩ := (hw i).reg_properties hε
    have hcore := c2_subharmonic_core_bounds hcd (fun z hz => (hbounds z hz).1) hlap
    have hIε_r : 0 < dirichletEnergy (regPhase ε (w i)) z₀ r := by
      have hmono : MonotoneOn (fun s => dirichletEnergy (regPhase ε (w i)) z₀ s) (Set.Icc r₁ r₂) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc r₁ r₂)
        · exact fun s hs => (hcore.2.2.2 s (lt_of_lt_of_le hr₁ hs.1) (lt_of_le_of_lt hs.2 hr₂R)).continuousAt.continuousWithinAt
        · exact fun s hs => (hcore.2.2.2 s (lt_of_lt_of_le hr₁ (interior_subset hs).1)
            (lt_of_le_of_lt (interior_subset hs).2 hr₂R)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hsm := interior_subset hs
          rw [(hcore.2.2.2 s (lt_of_lt_of_le hr₁ hsm.1) (lt_of_le_of_lt hsm.2 hr₂R)).deriv]
          unfold circleEnergyDensity
          exact mul_nonneg (hr₁.le.trans hsm.1) (intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _))
      exact lt_of_lt_of_le (hIε_pos i) (hmono ⟨le_rfl, hr₁₂⟩ hr hr.1)
    rw [div_le_div_iff₀ (hθ_pos i r hr) hIε_r]
    have h1 := mul_le_mul_of_nonneg_left hwirt h2pi_pos.le
    have h2 : 2 * Real.pi * (posAngleMeasure (w i) z₀ r * r / (2 * Real.pi) *
        circleEnergyDensity (regPhase ε (w i)) z₀ r) =
        r * circleEnergyDensity (regPhase ε (w i)) z₀ r * posAngleMeasure (w i) z₀ r := by
      field_simp [Real.pi_pos.ne']
    linarith

/-- **Lemma 4.1(b) — Two-Phase Energy-Saturation Gap Inequality (for Theorem 1.2 Step 2):**
    For two disjoint `IsSubharmonicPhase`s `w₁, w₂` on `B(z₀, R)` and `0 < s₁ ≤ s₂ < R` with
    `I_{w₁}(s₁) > 0`, `I_{w₂}(s₁) > 0`, and `2π - θ₁(r) ≥ δ > 0` on `[s₁, s₂]`, the nonnegative
    saturation integrand satisfies
    `∫_{s₁}^{s₂} (r e_{w₁}(r) / I_{w₁}(r) + 2π / (2π - θ₁(r)) - 4) / r dr ≤ log(J(s₂) / J(s₁))`,
    where `J(r) = I_{w₁}(r) I_{w₂}(r) / r⁴`. -/
theorem lemma_4_1_b_two_phase_entropy_gap {w₁ w₂ : ℂ → ℝ} {z₀ : ℂ} {R s₁ s₂ δ : ℝ}
    (hw₁ : IsSubharmonicPhase w₁ z₀ R) (hw₂ : IsSubharmonicPhase w₂ z₀ R)
    (hdisj : ∀ z ∈ Metric.ball z₀ R, w₁ z * w₂ z = 0)
    (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂R : s₂ < R)
    (hI₁ : 0 < dirichletEnergy w₁ z₀ s₁) (hI₂ : 0 < dirichletEnergy w₂ z₀ s₁)
    (hδ : 0 < δ) (hgap : ∀ r ∈ Set.Icc s₁ s₂, δ ≤ 2 * Real.pi - posAngleMeasure w₁ z₀ r)
    (hθ₁_meas : Measurable (fun r => posAngleMeasure w₁ z₀ r)) :
    (∀ r ∈ Set.Icc s₁ s₂,
      0 ≤ (r * circleEnergyDensity w₁ z₀ r / dirichletEnergy w₁ z₀ r +
           2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r) ∧
    (∫ r in s₁..s₂,
      (r * circleEnergyDensity w₁ z₀ r / dirichletEnergy w₁ z₀ r +
       2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r) ≤
      Real.log ((dirichletEnergy w₁ z₀ s₂ * dirichletEnergy w₂ z₀ s₂ / s₂ ^ 4) /
                (dirichletEnergy w₁ z₀ s₁ * dirichletEnergy w₂ z₀ s₁ / s₁ ^ 4)) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  -- Helper: positive point in `B(z₀, s₁)` for each phase `w₁, w₂`:
  have hex_pos : ∀ (w : ℂ → ℝ), IsSubharmonicPhase w z₀ R → 0 < dirichletEnergy w z₀ s₁ →
      ∃ y ∈ Metric.ball z₀ s₁, 0 < w y := by
    intro w hw hIw
    by_contra hall; push_neg at hall
    have hzero : dirichletEnergy w z₀ s₁ = 0 := by
      unfold dirichletEnergy
      rw [intervalIntegral.integral_of_le hs₁.le, ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
      refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun ρ hρ => ?_)
      unfold circleEnergyDensity
      have hinner : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) = 0 := by
        rw [intervalIntegral.integral_of_le h2pi_pos.le]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (fun θ _ => ?_)
        have hz : z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ s₁ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ.2
        unfold phaseGradSq; rw [if_neg (not_lt.mpr (hall _ hz))]
      rw [hinner, mul_zero]
    linarith
  obtain ⟨y₁, hy₁, hy₁_pos⟩ := hex_pos w₁ hw₁ hI₁
  obtain ⟨y₂, hy₂, hy₂_pos⟩ := hex_pos w₂ hw₂ hI₂
  -- Helper: `0 < posAngleMeasure w₁ z₀ r` and `0 < posAngleMeasure w₂ z₀ r` on `[s₁, s₂]`:
  have hθ_pos_of : ∀ (w : ℂ → ℝ) (hw : IsSubharmonicPhase w z₀ R) (y : ℂ)
      (_ : y ∈ Metric.ball z₀ s₁) (_ : 0 < w y),
      ∀ r ∈ Set.Icc s₁ s₂, 0 < posAngleMeasure w z₀ r := by
    intro w hw y hy hypos r hr
    have hr0 : 0 < r := lt_of_lt_of_le hs₁ hr.1
    have hrR : r < R := lt_of_le_of_lt hr.2 hs₂R
    obtain ⟨θ₀, hθ₀_mem, hθ₀_pos⟩ := hw.max_principle_pos hr0 hrR ⟨y, Metric.ball_subset_ball hr.1 hy, hypos⟩
    have hcont : Continuous (fun φ : ℝ => w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) :=
      hw.continuousOn.comp_continuous (by fun_prop) (fun φ => by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrR)
    obtain ⟨η, hη0, hη⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := θ₀))
      (w (z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) / 2) (half_pos hθ₀_pos)
    set a : ℝ := max 0 (θ₀ - η / 2)
    set b : ℝ := min (2 * Real.pi) (θ₀ + η / 2)
    have hab : a < b := by
      dsimp [a, b]
      rcases eq_or_lt_of_le hθ₀_mem.1 with h0 | h0
      · rw [← h0]; simp only [zero_sub, zero_add]; rw [max_eq_left (by linarith), lt_min_iff]
        exact ⟨h2pi_pos, half_pos hη0⟩
      · rcases eq_or_lt_of_le hθ₀_mem.2 with h2p | h2p
        · rw [h2p]; rw [min_eq_left (by linarith), max_lt_iff]; exact ⟨h2pi_pos, by linarith⟩
        · exact max_lt (lt_min h2pi_pos (by linarith)) (lt_min (by linarith) (by linarith))
    have hsub : Set.Ioo a b ⊆ {φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) |
        0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} := by
      intro φ hφ
      refine ⟨⟨lt_of_le_of_lt (le_max_left _ _) hφ.1, lt_of_lt_of_le hφ.2 (min_le_left _ _)⟩, ?_⟩
      have hd : dist φ θ₀ < η := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right (0 : ℝ) (θ₀ - η / 2), hφ.1],
               by linarith [min_le_right (2 * Real.pi) (θ₀ + η / 2), hφ.2]⟩
      have h3 := hη hd; rw [Real.dist_eq] at h3; linarith [(abs_lt.mp h3).1]
    have hfin : volume {φ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) |
        0 < w (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        (measure_mono (fun _ h => h.1))
    unfold posAngleMeasure
    rw [Measure.real]
    have hle := ENNReal.toReal_mono hfin (measure_mono hsub)
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] at hle
    exact lt_of_lt_of_le (sub_pos.mpr hab) hle
  have hθ₁_pos : ∀ r ∈ Set.Icc s₁ s₂, 0 < posAngleMeasure w₁ z₀ r := hθ_pos_of w₁ hw₁ y₁ hy₁ hy₁_pos
  have hθ₂_pos : ∀ r ∈ Set.Icc s₁ s₂, 0 < posAngleMeasure w₂ z₀ r := hθ_pos_of w₂ hw₂ y₂ hy₂ hy₂_pos
  have hsum_θ : ∀ r ∈ Set.Icc s₁ s₂, posAngleMeasure w₁ z₀ r + posAngleMeasure w₂ z₀ r ≤ 2 * Real.pi := by
    intro r hr
    let wf : Fin 2 → ℂ → ℝ := ![w₁, w₂]
    have hwf : ∀ i : Fin 2, IsSubharmonicPhase (wf i) z₀ R := fun i => by fin_cases i <;> assumption
    have hdj : ∀ i j : Fin 2, i ≠ j → ∀ z ∈ Metric.ball z₀ R, wf i z * wf j z = 0 := by
      intro i j hij z hz
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hdisj z hz
      · rw [mul_comm]; exact hdisj z hz
      · exact absurd rfl hij
    have hle := posAngleMeasure_sum_le hwf hdj (lt_of_lt_of_le hs₁ hr.1) (lt_of_le_of_lt hr.2 hs₂R)
    simpa [Fin.sum_univ_two, wf] using hle
  -- Part 1: Pointwise nonnegativity of the integrand on `[s₁, s₂]`:
  have hpt_nn : ∀ r ∈ Set.Icc s₁ s₂,
      0 ≤ (r * circleEnergyDensity w₁ z₀ r / dirichletEnergy w₁ z₀ r +
           2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hs₁ hr.1
    have hrR : r < R := lt_of_le_of_lt hr.2 hs₂R
    obtain ⟨θ₀, _, hθ₀_pos⟩ := hw₂.max_principle_pos hr0 hrR ⟨y₂, Metric.ball_subset_ball hr.1 hy₂, hy₂_pos⟩
    have hz_ball : z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrR
    have hw₁_0 : w₁ (z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) = 0 :=
      (mul_eq_zero.mp (hdisj _ hz_ball)).resolve_right hθ₀_pos.ne'
    have hwirt := circle_energy_flux_wirtinger hw₁ hr0 hrR (hθ₁_pos r hr) ⟨θ₀, hw₁_0⟩ le_rfl
    have hI₁_r : 0 < dirichletEnergy w₁ z₀ r := lt_of_lt_of_le hI₁ (hw₁.dirichletEnergy_mono hs₁ hr.1 hrR)
    have hge1 : 2 * Real.pi / posAngleMeasure w₁ z₀ r ≤
        r * circleEnergyDensity w₁ z₀ r / dirichletEnergy w₁ z₀ r := by
      rw [div_le_div_iff₀ (hθ₁_pos r hr) hI₁_r]
      have h1 := mul_le_mul_of_nonneg_left hwirt h2pi_pos.le
      have h2 : 2 * Real.pi * (posAngleMeasure w₁ z₀ r * r / (2 * Real.pi) * circleEnergyDensity w₁ z₀ r) =
          r * circleEnergyDensity w₁ z₀ r * posAngleMeasure w₁ z₀ r := by
        field_simp [Real.pi_pos.ne']
      linarith
    have hcs := lemma_4_1_cauchy_schwarz_angles 2 le_rfl ![posAngleMeasure w₁ z₀ r, 2 * Real.pi - posAngleMeasure w₁ z₀ r]
      (fun i => by fin_cases i; exact hθ₁_pos r hr; exact lt_of_lt_of_le hδ (hgap r hr))
      (by simp [Fin.sum_univ_two])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat] at hcs
    have hnum : 0 ≤ r * circleEnergyDensity w₁ z₀ r / dirichletEnergy w₁ z₀ r +
        2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4 := by linarith
    exact div_nonneg hnum hr0.le
  -- Part 2: Prove the integral bound for `regPhase ε w₁, regPhase ε w₂` via FTC, then pass `ε ↓ 0`!
  have hlim₁_s1 := (hw₁.reg_tendsto_all hs₁ (lt_of_le_of_lt hs₁₂ hs₂R)).2.2.2.1
  have hlim₁_s2 := (hw₁.reg_tendsto_all (lt_of_lt_of_le hs₁ hs₁₂) hs₂R).2.2.2.1
  have hlim₂_s1 := (hw₂.reg_tendsto_all hs₁ (lt_of_le_of_lt hs₁₂ hs₂R)).2.2.2.1
  have hlim₂_s2 := (hw₂.reg_tendsto_all (lt_of_lt_of_le hs₁ hs₁₂) hs₂R).2.2.2.1
  have hev_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      dirichletEnergy w₁ z₀ s₁ / 2 < dirichletEnergy (regPhase ε w₁) z₀ s₁ ∧
      0 < dirichletEnergy (regPhase ε w₂) z₀ s₁ :=
    (hlim₁_s1.eventually (Ioi_mem_nhds (half_lt_self hI₁))).and (hlim₂_s1.eventually (Ioi_mem_nhds hI₂))
  have hreg_bound : ∀ ε, 0 < ε →
      dirichletEnergy w₁ z₀ s₁ / 2 < dirichletEnergy (regPhase ε w₁) z₀ s₁ →
      0 < dirichletEnergy (regPhase ε w₂) z₀ s₁ →
      (∫ r in s₁..s₂,
        (r * circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r +
         2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r) ≤
      Real.log ((dirichletEnergy (regPhase ε w₁) z₀ s₂ * dirichletEnergy (regPhase ε w₂) z₀ s₂ / s₂ ^ 4) /
                (dirichletEnergy (regPhase ε w₁) z₀ s₁ * dirichletEnergy (regPhase ε w₂) z₀ s₁ / s₁ ^ 4)) := by
    intro ε hε hI₁ε hI₂ε
    obtain ⟨hcd₁, hbounds₁, _, hlap₁⟩ := hw₁.reg_properties hε
    obtain ⟨hcd₂, hbounds₂, _, hlap₂⟩ := hw₂.reg_properties hε
    have hcore₁ := c2_subharmonic_core_bounds hcd₁ (fun z hz => (hbounds₁ z hz).1) hlap₁
    have hcore₂ := c2_subharmonic_core_bounds hcd₂ (fun z hz => (hbounds₂ z hz).1) hlap₂
    have hI₁ε_pos : ∀ r ∈ Set.Icc s₁ s₂, 0 < dirichletEnergy (regPhase ε w₁) z₀ r := by
      intro r hr
      have hmono : MonotoneOn (fun s => dirichletEnergy (regPhase ε w₁) z₀ s) (Set.Icc s₁ s₂) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc s₁ s₂)
        · exact fun s hs => (hcore₁.2.2.2 s (lt_of_lt_of_le hs₁ hs.1) (lt_of_le_of_lt hs.2 hs₂R)).continuousAt.continuousWithinAt
        · exact fun s hs => (hcore₁.2.2.2 s (lt_of_lt_of_le hs₁ (interior_subset hs).1)
            (lt_of_le_of_lt (interior_subset hs).2 hs₂R)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hsm := interior_subset hs
          rw [(hcore₁.2.2.2 s (lt_of_lt_of_le hs₁ hsm.1) (lt_of_le_of_lt hsm.2 hs₂R)).deriv]
          unfold circleEnergyDensity
          exact mul_nonneg (hs₁.le.trans hsm.1) (intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _))
      exact lt_of_lt_of_le (lt_trans (half_pos hI₁) hI₁ε) (hmono ⟨le_rfl, hs₁₂⟩ hr hr.1)
    have hI₂ε_pos : ∀ r ∈ Set.Icc s₁ s₂, 0 < dirichletEnergy (regPhase ε w₂) z₀ r := by
      intro r hr
      have hmono : MonotoneOn (fun s => dirichletEnergy (regPhase ε w₂) z₀ s) (Set.Icc s₁ s₂) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc s₁ s₂)
        · exact fun s hs => (hcore₂.2.2.2 s (lt_of_lt_of_le hs₁ hs.1) (lt_of_le_of_lt hs.2 hs₂R)).continuousAt.continuousWithinAt
        · exact fun s hs => (hcore₂.2.2.2 s (lt_of_lt_of_le hs₁ (interior_subset hs).1)
            (lt_of_le_of_lt (interior_subset hs).2 hs₂R)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hsm := interior_subset hs
          rw [(hcore₂.2.2.2 s (lt_of_lt_of_le hs₁ hsm.1) (lt_of_le_of_lt hsm.2 hs₂R)).deriv]
          unfold circleEnergyDensity
          exact mul_nonneg (hs₁.le.trans hsm.1) (intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _))
      exact lt_of_lt_of_le hI₂ε (hmono ⟨le_rfl, hs₁₂⟩ hr hr.1)
    -- Antiderivative `G(r) = log(I₁_ε(r)) + log(I₂_ε(r)) - 4 log r`:
    let G : ℝ → ℝ := fun r =>
      Real.log (dirichletEnergy (regPhase ε w₁) z₀ r) +
      Real.log (dirichletEnergy (regPhase ε w₂) z₀ r) - 4 * Real.log r
    let G' : ℝ → ℝ := fun r =>
      circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r +
      circleEnergyDensity (regPhase ε w₂) z₀ r / dirichletEnergy (regPhase ε w₂) z₀ r - 4 / r
    have hG_d : ∀ r ∈ Set.uIcc s₁ s₂, HasDerivAt G (G' r) r := by
      intro r hr
      rw [Set.uIcc_of_le hs₁₂] at hr
      have hr0 : 0 < r := lt_of_lt_of_le hs₁ hr.1
      have hrR : r < R := lt_of_le_of_lt hr.2 hs₂R
      have h1 := (hcore₁.2.2.2 r hr0 hrR).log (hI₁ε_pos r hr).ne'
      have h2 := (hcore₂.2.2.2 r hr0 hrR).log (hI₂ε_pos r hr).ne'
      have h3 := (Real.hasDerivAt_log hr0.ne').const_mul 4
      refine ((h1.add h2).sub h3).congr_deriv ?_
      dsimp [G']; ring
    have hint_ratio : ∀ (w : ℂ → ℝ) (hw : IsSubharmonicPhase w z₀ R)
        (hIpos : ∀ r ∈ Set.Icc s₁ s₂, 0 < dirichletEnergy (regPhase ε w) z₀ r),
        IntervalIntegrable (fun r => circleEnergyDensity (regPhase ε w) z₀ r /
          dirichletEnergy (regPhase ε w) z₀ r) volume s₁ s₂ := by
      intro w hw hIpos
      obtain ⟨hcd, hbounds, _, hlap⟩ := hw.reg_properties hε
      have hcore := c2_subharmonic_core_bounds hcd (fun z hz => (hbounds z hz).1) hlap
      have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w)) (Metric.ball z₀ R) := fun z hz =>
        ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
      have hgs_c : ContinuousOn (gradSqReal (regPhase ε w)) (Metric.ball z₀ R) :=
        (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2).add
        (((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2)
      have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
          (Set.Icc s₁ s₂ ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
        rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hs₁.le.trans h1), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact lt_of_le_of_lt h2 hs₂R
      have hint_p : Integrable (fun p : ℝ × ℝ =>
          p.1 * gradSqReal (regPhase ε w) (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
          ((volume.restrict (Set.Ioc s₁ s₂)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
        rw [Measure.prod_restrict]
        exact ((continuous_fst.continuousOn.mul (hgs_c.comp (by fun_prop) hmaps)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      have hint_ced : IntegrableOn (circleEnergyDensity (regPhase ε w) z₀) (Set.Ioc s₁ s₂) volume := by
        refine IntegrableOn.congr_fun hint_p.integral_prod_left (fun ρ hρ => ?_) measurableSet_Ioc
        unfold circleEnergyDensity
        rw [intervalIntegral.integral_of_le h2pi_pos.le, ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun θ _ => ?_)
        congr 1
        have hz : z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hs₁.le.trans hρ.1.le), Complex.norm_exp_ofReal_mul_I, mul_one]
          exact lt_of_le_of_lt hρ.2 hs₂R
        unfold phaseGradSq; split_ifs with hpos
        · rfl
        · have hv0 : regPhase ε w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 :=
            le_antisymm (not_lt.mp hpos) (hbounds _ hz).1
          have hmin : IsLocalMin (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
            rw [hv0]; exact (hbounds u hu).1
          symm; simp [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]
      have hinv_c : ContinuousOn (fun r => (dirichletEnergy (regPhase ε w) z₀ r)⁻¹) (Set.Icc s₁ s₂) :=
        ContinuousOn.inv₀
          (fun r hr => (hcore.2.2.2 r (lt_of_lt_of_le hs₁ hr.1) (lt_of_le_of_lt hr.2 hs₂R)).continuousAt.continuousWithinAt)
          (fun r hr => (hIpos r hr).ne')
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hinv_c
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs₁₂]
      refine Integrable.mono' (hint_ced.const_mul (max M 0))
        ((hint_ced.aestronglyMeasurable.mul
          ((hinv_c.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).congr
          (Filter.Eventually.of_forall fun r => (div_eq_mul_inv _ _).symm)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hced_nn : 0 ≤ circleEnergyDensity (regPhase ε w) z₀ r :=
        mul_nonneg (hs₁.le.trans hr.1.le) (intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _))
      have hinv_le : (dirichletEnergy (regPhase ε w) z₀ r)⁻¹ ≤ max M 0 := by
        have h1 := hM r (Set.Ioc_subset_Icc_self hr)
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hIpos r (Set.Ioc_subset_Icc_self hr)).le)] at h1
        exact h1.trans (le_max_left _ _)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hced_nn (hIpos r (Set.Ioc_subset_Icc_self hr)).le), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right hinv_le hced_nn
    have hint_4 : IntervalIntegrable (fun r : ℝ => 4 / r) volume s₁ s₂ :=
      ((continuousOn_const : ContinuousOn (fun _ : ℝ => (4 : ℝ)) (Set.Icc s₁ s₂)).div continuousOn_id (fun r hr => (lt_of_lt_of_le hs₁ hr.1).ne')).intervalIntegrable_of_Icc hs₁₂
    have hint_G' : IntervalIntegrable G' volume s₁ s₂ :=
      ((hint_ratio w₁ hw₁ hI₁ε_pos).add (hint_ratio w₂ hw₂ hI₂ε_pos)).sub hint_4
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_d hint_G'
    -- `hint_lhs` is integrable on `[s₁, s₂]` since `2π / (2π - θ₁(r)) ≤ 2π / δ`:
    have hint_θ_term : IntervalIntegrable (fun r => (2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r)
        volume s₁ s₂ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs₁₂]
      have hm : Measurable (fun r => (2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r) :=
        ((measurable_const.div (measurable_const.sub hθ₁_meas)).sub measurable_const).div measurable_id
      refine Integrable.mono'
        (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => (2 * Real.pi / δ + 4) / s₁) (Set.Ioc s₁ s₂) volume)
        hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr_mem : r ∈ Set.Icc s₁ s₂ := Set.Ioc_subset_Icc_self hr
      have hdiv_le : 2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) ≤ 2 * Real.pi / δ :=
        div_le_div_of_nonneg_left h2pi_pos.le hδ (hgap r hr_mem)
      have hdiv_nn : 0 ≤ 2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) :=
        div_nonneg h2pi_pos.le (lt_of_lt_of_le hδ (hgap r hr_mem)).le
      have habs : |2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4| ≤ 2 * Real.pi / δ + 4 := by
        rw [abs_le]; constructor <;> linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_trans hs₁ hr.1)]
      exact (div_le_div_of_nonneg_right habs (lt_trans hs₁ hr.1).le).trans
        (div_le_div_of_nonneg_left (by positivity) hs₁ hr.1.le)
    have hint_lhs : IntervalIntegrable (fun r =>
        (r * circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r +
         2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r) volume s₁ s₂ := by
      have hcongr : ∀ r ∈ Set.Icc s₁ s₂,
          (r * circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r +
           2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r =
          circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r +
          (2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r := fun r hr => by
        have hr0 : r ≠ 0 := (lt_of_lt_of_le hs₁ hr.1).ne'
        field_simp [hr0]; ring
      exact ((hint_ratio w₁ hw₁ hI₁ε_pos).add hint_θ_term).congr_ae (by
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
        rw [Set.uIoc_of_le hs₁₂] at hr
        exact (hcongr r (Set.Ioc_subset_Icc_self hr)).symm)
    have hpt_le : ∀ r ∈ Set.Icc s₁ s₂,
        (r * circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r +
         2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r ≤ G' r := by
      intro r hr
      have hr0 : 0 < r := lt_of_lt_of_le hs₁ hr.1
      have hrR : r < R := lt_of_le_of_lt hr.2 hs₂R
      obtain ⟨θ₀, _, hθ₀_pos⟩ := hw₁.max_principle_pos hr0 hrR ⟨y₁, Metric.ball_subset_ball hr.1 hy₁, hy₁_pos⟩
      have hz_ball : z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrR
      have hw₂_0 : w₂ (z₀ + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) = 0 :=
        (mul_eq_zero.mp (hdisj _ hz_ball)).resolve_left hθ₀_pos.ne'
      have hθ₂_le : posAngleMeasure w₂ z₀ r ≤ 2 * Real.pi - posAngleMeasure w₁ z₀ r := by
        linarith [hsum_θ r hr]
      have hwirt₂ := reg_circle_energy_flux_wirtinger hw₂ hr0 hrR (lt_of_lt_of_le hδ (hgap r hr)) hε
        ⟨θ₀, hw₂_0⟩ hθ₂_le
      have hge2 : 2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) ≤
          r * circleEnergyDensity (regPhase ε w₂) z₀ r / dirichletEnergy (regPhase ε w₂) z₀ r := by
        rw [div_le_div_iff₀ (lt_of_lt_of_le hδ (hgap r hr)) (hI₂ε_pos r hr)]
        have h1 := mul_le_mul_of_nonneg_left hwirt₂ h2pi_pos.le
        have h2 : 2 * Real.pi * ((2 * Real.pi - posAngleMeasure w₁ z₀ r) * r / (2 * Real.pi) *
            circleEnergyDensity (regPhase ε w₂) z₀ r) =
            r * circleEnergyDensity (regPhase ε w₂) z₀ r * (2 * Real.pi - posAngleMeasure w₁ z₀ r) := by
          field_simp [Real.pi_pos.ne']
        linarith
      have hrew : G' r = (r * circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r +
          r * circleEnergyDensity (regPhase ε w₂) z₀ r / dirichletEnergy (regPhase ε w₂) z₀ r - 4) / r := by
        dsimp [G']; field_simp [hr0.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith) hr0.le
    have hmono := intervalIntegral.integral_mono_on hs₁₂ hint_lhs hint_G' hpt_le
    rw [hftc] at hmono
    -- Identify `G s₂ - G s₁ = log(J_ε(s₂) / J_ε(s₁))`:
    have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hs₁₂
    have hG_eq : G s₂ - G s₁ =
        Real.log ((dirichletEnergy (regPhase ε w₁) z₀ s₂ * dirichletEnergy (regPhase ε w₂) z₀ s₂ / s₂ ^ 4) /
                  (dirichletEnergy (regPhase ε w₁) z₀ s₁ * dirichletEnergy (regPhase ε w₂) z₀ s₁ / s₁ ^ 4)) := by
      have h1a := (hI₁ε_pos s₁ ⟨le_rfl, hs₁₂⟩).ne'
      have h1b := (hI₁ε_pos s₂ ⟨hs₁₂, le_rfl⟩).ne'
      have h2a := (hI₂ε_pos s₁ ⟨le_rfl, hs₁₂⟩).ne'
      have h2b := (hI₂ε_pos s₂ ⟨hs₁₂, le_rfl⟩).ne'
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul h1b h2b, Real.log_mul h1a h2a,
        Real.log_pow, Real.log_pow]
      dsimp [G]
    rwa [hG_eq] at hmono
  -- Pass `ε ↓ 0` via DCT on `[s₁, s₂]`!
  obtain ⟨L₁, hL₁0, hL₁⟩ := hw₁.grad_bounded s₂ (lt_of_lt_of_le hs₁ hs₁₂) hs₂R
  set B : ℝ := (2 * Real.pi * s₂ ^ 2 * L₁ ^ 2 / (dirichletEnergy w₁ z₀ s₁ / 2) + 2 * Real.pi / δ + 4) / s₁
  have hlim_lhs : Tendsto (fun ε => ∫ r in s₁..s₂,
      (r * circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r +
       2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ r in s₁..s₂,
        (r * circleEnergyDensity w₁ z₀ r / dirichletEnergy w₁ z₀ r +
         2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) / r)) := by
    refine intervalIntegral_tendsto_of_dominated hs₁₂ (B := B) (by positivity) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, hev_pos] with ε hε ⟨hI₁ε, _⟩
      obtain ⟨hcd₁, hbounds₁, _, hlap₁⟩ := hw₁.reg_properties hε
      have hcore₁ := c2_subharmonic_core_bounds hcd₁ (fun z hz => (hbounds₁ z hz).1) hlap₁
      have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w₁)) (Metric.ball z₀ R) := fun z hz =>
        ((hcd₁.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
      have hgs_c : ContinuousOn (gradSqReal (regPhase ε w₁)) (Metric.ball z₀ R) :=
        (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2).add
        (((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2)
      have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
          (Set.Icc s₁ s₂ ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
        rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hs₁.le.trans h1), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact lt_of_le_of_lt h2 hs₂R
      have hint_p : Integrable (fun p : ℝ × ℝ =>
          p.1 * gradSqReal (regPhase ε w₁) (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
          ((volume.restrict (Set.Ioc s₁ s₂)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
        rw [Measure.prod_restrict]
        exact ((continuous_fst.continuousOn.mul (hgs_c.comp (by fun_prop) hmaps)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      have hm_ced : AEStronglyMeasurable (circleEnergyDensity (regPhase ε w₁) z₀) (volume.restrict (Set.Ioc s₁ s₂)) := by
        refine hint_p.integral_prod_left.aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
        unfold circleEnergyDensity
        rw [intervalIntegral.integral_of_le h2pi_pos.le, ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun θ _ => ?_)
        congr 1
        have hz : z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hs₁.le.trans hρ.1.le), Complex.norm_exp_ofReal_mul_I, mul_one]
          exact lt_of_le_of_lt hρ.2 hs₂R
        unfold phaseGradSq; split_ifs with hpos
        · rfl
        · have hv0 : regPhase ε w₁ (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 :=
            le_antisymm (not_lt.mp hpos) (hbounds₁ _ hz).1
          have hmin : IsLocalMin (regPhase ε w₁) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
            rw [hv0]; exact (hbounds₁ u hu).1
          symm; simp [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]
      have hde_c : ContinuousOn (fun r => dirichletEnergy (regPhase ε w₁) z₀ r) (Set.Icc s₁ s₂) :=
        fun r hr => (hcore₁.2.2.2 r (lt_of_lt_of_le hs₁ hr.1) (lt_of_le_of_lt hr.2 hs₂R)).continuousAt.continuousWithinAt
      have hI₁ε_all : ∀ r ∈ Set.Icc s₁ s₂, 0 < dirichletEnergy (regPhase ε w₁) z₀ r := by
        intro r hr
        have hmono : MonotoneOn (fun s => dirichletEnergy (regPhase ε w₁) z₀ s) (Set.Icc s₁ s₂) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc s₁ s₂)
          · exact hde_c
          · exact fun s hs => (hcore₁.2.2.2 s (lt_of_lt_of_le hs₁ (interior_subset hs).1)
              (lt_of_le_of_lt (interior_subset hs).2 hs₂R)).differentiableAt.differentiableWithinAt
          · intro s hs
            have hsm := interior_subset hs
            rw [(hcore₁.2.2.2 s (lt_of_lt_of_le hs₁ hsm.1) (lt_of_le_of_lt hsm.2 hs₂R)).deriv]
            unfold circleEnergyDensity
            exact mul_nonneg (hs₁.le.trans hsm.1) (intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _))
        exact lt_of_lt_of_le (lt_trans (half_pos hI₁) hI₁ε) (hmono ⟨le_rfl, hs₁₂⟩ hr hr.1)
      have hm_de_inv : AEStronglyMeasurable (fun r => (dirichletEnergy (regPhase ε w₁) z₀ r)⁻¹) (volume.restrict (Set.Ioc s₁ s₂)) :=
        ((hde_c.inv₀ (fun r hr => (hI₁ε_all r hr).ne')).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have hm_θ : AEStronglyMeasurable (fun r => 2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r))
          (volume.restrict (Set.Ioc s₁ s₂)) :=
        (measurable_const.div (measurable_const.sub hθ₁_meas)).aestronglyMeasurable
      have hm_num : AEStronglyMeasurable (fun r =>
          r * circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r +
          2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4) (volume.restrict (Set.Ioc s₁ s₂)) :=
        ((((measurable_id.aestronglyMeasurable.mul hm_ced).mul hm_de_inv).congr
          (Filter.Eventually.of_forall fun r => (div_eq_mul_inv _ _).symm)).add hm_θ).sub aestronglyMeasurable_const
      have hm_inv_r : AEStronglyMeasurable (fun r : ℝ => r⁻¹) (volume.restrict (Set.Ioc s₁ s₂)) :=
        ((continuousOn_id : ContinuousOn id (Set.Ioc s₁ s₂)).inv₀ (fun r hr => (lt_trans hs₁ hr.1).ne')).aestronglyMeasurable measurableSet_Ioc
      exact (hm_num.mul hm_inv_r).congr
        (Filter.Eventually.of_forall fun r => (div_eq_mul_inv _ _).symm)
    · filter_upwards [self_mem_nhdsWithin, hev_pos] with ε hε ⟨hI₁ε, _⟩ r hr
      obtain ⟨hcd₁, hbounds₁, hgrad₁, hlap₁⟩ := hw₁.reg_properties hε
      have hcore₁ := c2_subharmonic_core_bounds hcd₁ (fun z hz => (hbounds₁ z hz).1) hlap₁
      have hr0 : 0 < r := lt_trans hs₁ hr.1
      have hr_mem : r ∈ Set.Icc s₁ s₂ := Set.Ioc_subset_Icc_self hr
      -- `I₁_ε(r) ≥ I₁_ε(s₁) > I₁(s₁) / 2` and `circleEnergyDensity ≤ 2π s₂ L₁²`!
      have hI₁ε_r : dirichletEnergy w₁ z₀ s₁ / 2 < dirichletEnergy (regPhase ε w₁) z₀ r := by
        have hmono : MonotoneOn (fun s => dirichletEnergy (regPhase ε w₁) z₀ s) (Set.Icc s₁ s₂) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc s₁ s₂)
          · exact fun s hs => (hcore₁.2.2.2 s (lt_of_lt_of_le hs₁ hs.1) (lt_of_le_of_lt hs.2 hs₂R)).continuousAt.continuousWithinAt
          · exact fun s hs => (hcore₁.2.2.2 s (lt_of_lt_of_le hs₁ (interior_subset hs).1)
              (lt_of_le_of_lt (interior_subset hs).2 hs₂R)).differentiableAt.differentiableWithinAt
          · intro s hs
            have hsm := interior_subset hs
            rw [(hcore₁.2.2.2 s (lt_of_lt_of_le hs₁ hsm.1) (lt_of_le_of_lt hsm.2 hs₂R)).deriv]
            unfold circleEnergyDensity
            exact mul_nonneg (hs₁.le.trans hsm.1) (intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _))
        exact lt_of_lt_of_le hI₁ε (hmono ⟨le_rfl, hs₁₂⟩ hr_mem hr.1.le)
      have hced_le : circleEnergyDensity (regPhase ε w₁) z₀ r ≤ 2 * Real.pi * s₂ * L₁ ^ 2 := by
        unfold circleEnergyDensity
        have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w₁)) (Metric.ball z₀ R) := fun z hz =>
          ((hcd₁.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
        have hgs_c : ContinuousOn (gradSqReal (regPhase ε w₁)) (Metric.ball z₀ R) :=
          (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2).add
          (((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2)
        have hmaps_r : MapsTo (fun θ : ℝ => z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            (Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := fun θ _ => by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact lt_of_le_of_lt hr.2 hs₂R
        have hc_r : ContinuousOn (fun θ : ℝ => phaseGradSq (regPhase ε w₁) (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
          refine (hgs_c.comp (by fun_prop) hmaps_r).congr (fun θ hθ => ?_)
          have hz := hmaps_r hθ
          set z : ℂ := z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          unfold phaseGradSq; split_ifs with hpos
          · rfl
          · have hv0 : regPhase ε w₁ z = 0 := le_antisymm (not_lt.mp hpos) (hbounds₁ z hz).1
            have hmin : IsLocalMin (regPhase ε w₁) z := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
              rw [hv0]; exact (hbounds₁ u hu).1
            change (0 : ℝ) = gradSqReal (regPhase ε w₁) z
            simp [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]
        have hpt_θ : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            phaseGradSq (regPhase ε w₁) (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤ L₁ ^ 2 := by
          intro θ hθ
          have hz := hmaps_r hθ
          set z : ℂ := z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          have hz_c : z ∈ Metric.closedBall z₀ s₂ := by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2
          have h1 : phaseGradSq (regPhase ε w₁) z ≤ gradSqReal (regPhase ε w₁) z := by
            unfold phaseGradSq; split_ifs; exact le_rfl; exact gradSqReal_nonneg _ _
          rw [hgrad₁ z hz] at h1
          have hψ' := smoothPosApproxDeriv_bounds hε (w₁ z)
          have hsq1 : smoothPosApproxDeriv ε (w₁ z) ^ 2 ≤ 1 := by nlinarith [hψ'.1, hψ'.2]
          have hpg : phaseGradSq w₁ z ≤ L₁ ^ 2 := by
            unfold phaseGradSq; split_ifs with hpos; exact hL₁ z hz_c hpos; exact sq_nonneg L₁
          exact h1.trans ((mul_le_of_le_one_left (phaseGradSq_nonneg _ _) hsq1).trans hpg)
        have hm := intervalIntegral.integral_mono_on h2pi_pos.le (hc_r.intervalIntegrable_of_Icc h2pi_pos.le)
          (intervalIntegrable_const (μ := volume)) hpt_θ
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
        have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            phaseGradSq (regPhase ε w₁) (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
          intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _)
        have hmul := mul_le_mul hr.2 hm hnn (lt_of_lt_of_le hs₁ hs₁₂).le
        linarith
      have hced_nn : 0 ≤ circleEnergyDensity (regPhase ε w₁) z₀ r :=
        mul_nonneg hr0.le (intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => phaseGradSq_nonneg _ _))
      have hterm1 : r * circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r ≤
          2 * Real.pi * s₂ ^ 2 * L₁ ^ 2 / (dirichletEnergy w₁ z₀ s₁ / 2) := by
        have hnum : r * circleEnergyDensity (regPhase ε w₁) z₀ r ≤ 2 * Real.pi * s₂ ^ 2 * L₁ ^ 2 := by
          have h1 := mul_le_mul hr.2 hced_le hced_nn (lt_of_lt_of_le hs₁ hs₁₂).le
          linarith
        exact (div_le_div_of_nonneg_right hnum (lt_trans (half_pos hI₁) hI₁ε_r).le).trans
          (div_le_div_of_nonneg_left (by positivity) (half_pos hI₁) hI₁ε_r.le)
      have hterm1_nn : 0 ≤ r * circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r :=
        div_nonneg (mul_nonneg hr0.le hced_nn) (lt_trans (half_pos hI₁) hI₁ε_r).le
      have hterm2 : 2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) ≤ 2 * Real.pi / δ :=
        div_le_div_of_nonneg_left h2pi_pos.le hδ (hgap r hr_mem)
      have hterm2_nn : 0 ≤ 2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) :=
        div_nonneg h2pi_pos.le (lt_of_lt_of_le hδ (hgap r hr_mem)).le
      have habs : |r * circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r +
          2 * Real.pi / (2 * Real.pi - posAngleMeasure w₁ z₀ r) - 4| ≤
          2 * Real.pi * s₂ ^ 2 * L₁ ^ 2 / (dirichletEnergy w₁ z₀ s₁ / 2) + 2 * Real.pi / δ + 4 := by
        rw [abs_le]; constructor <;> linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hr0]
      exact (div_le_div_of_nonneg_right habs hr0.le).trans
        (div_le_div_of_nonneg_left (by positivity) hs₁ hr.1.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr0 : 0 < r := lt_trans hs₁ hr.1
      have hrR : r < R := lt_of_le_of_lt hr.2 hs₂R
      have hI₁_r : 0 < dirichletEnergy w₁ z₀ r := lt_of_lt_of_le hI₁ (hw₁.dirichletEnergy_mono hs₁ hr.1.le hrR)
      have h1 := (((tendsto_const_nhds (x := r)).mul (hw₁.reg_tendsto_all hr0 hrR).2.2.1).div
        (hw₁.reg_tendsto_all hr0 hrR).2.2.2.1 hI₁_r.ne')
      exact ((h1.add tendsto_const_nhds).sub tendsto_const_nhds).div_const r
  have hlim_rhs : Tendsto (fun ε =>
      Real.log ((dirichletEnergy (regPhase ε w₁) z₀ s₂ * dirichletEnergy (regPhase ε w₂) z₀ s₂ / s₂ ^ 4) /
                (dirichletEnergy (regPhase ε w₁) z₀ s₁ * dirichletEnergy (regPhase ε w₂) z₀ s₁ / s₁ ^ 4)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.log ((dirichletEnergy w₁ z₀ s₂ * dirichletEnergy w₂ z₀ s₂ / s₂ ^ 4) /
                    (dirichletEnergy w₁ z₀ s₁ * dirichletEnergy w₂ z₀ s₁ / s₁ ^ 4)))) := by
    have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hs₁₂
    have hI₁_s2 : 0 < dirichletEnergy w₁ z₀ s₂ := lt_of_lt_of_le hI₁ (hw₁.dirichletEnergy_mono hs₁ hs₁₂ hs₂R)
    have hI₂_s2 : 0 < dirichletEnergy w₂ z₀ s₂ := lt_of_lt_of_le hI₂ (hw₂.dirichletEnergy_mono hs₁ hs₁₂ hs₂R)
    have hnum := ((hlim₁_s2.mul hlim₂_s2).div_const (s₂ ^ 4))
    have hden := ((hlim₁_s1.mul hlim₂_s1).div_const (s₁ ^ 4))
    have hq := hnum.div hden (by positivity)
    exact (Real.continuousAt_log (by positivity)).tendsto.comp hq
  refine ⟨hpt_nn, le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_⟩
  filter_upwards [self_mem_nhdsWithin, hev_pos] with ε hε ⟨hI₁ε, hI₂ε⟩
  exact hreg_bound ε hε hI₁ε hI₂ε

/-! ### Part 6: Small-Radius Linear Asymptotic & Lemma 4.1(c) (ACF Monotonicity & Mean-Square Bound) -/


end DualSmale.Proofs
end
end
