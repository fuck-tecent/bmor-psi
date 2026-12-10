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
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.PlanarACF3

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

/-- Auxiliary angle integral: for any `α : ℝ`,
    `∫₀^{2π} (if 0 < cos (θ - α) then 1 else 0) dθ = π`. -/
lemma integral_cos_pos_indicator (α : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), if 0 < Real.cos (θ - α) then (1 : ℝ) else 0) = Real.pi := by
  let g : ℝ → ℝ := fun θ => if 0 < Real.cos (θ - α) then 1 else 0
  have hg_per : Function.Periodic g (2 * Real.pi) := fun θ => by
    dsimp [g]
    have : θ + 2 * Real.pi - α = (θ - α) + 2 * Real.pi := by ring
    rw [this, Real.cos_add_two_pi]
  have hshift := hg_per.intervalIntegral_add_eq 0 (α - Real.pi / 2)
  rw [zero_add] at hshift
  rw [hshift]
  have hcomp := intervalIntegral.integral_comp_sub_right (fun u : ℝ => if 0 < Real.cos u then (1 : ℝ) else 0) α
    (a := α - Real.pi / 2) (b := α - Real.pi / 2 + 2 * Real.pi)
  have heq1 : α - Real.pi / 2 - α = -Real.pi / 2 := by ring
  have heq2 : α - Real.pi / 2 + 2 * Real.pi - α = 3 * Real.pi / 2 := by ring
  rw [heq1, heq2] at hcomp
  change (∫ θ in (α - Real.pi / 2)..(α - Real.pi / 2 + 2 * Real.pi),
    (fun u => if 0 < Real.cos u then (1 : ℝ) else 0) (θ - α)) = Real.pi
  rw [hcomp]
  -- Split `[-π/2, 3π/2]` at `π/2`!
  have h1 : (∫ u in (-Real.pi / 2)..(Real.pi / 2), if 0 < Real.cos u then (1 : ℝ) else 0) = Real.pi := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    have hcongr : ∫ u in Set.Ioo (-Real.pi / 2) (Real.pi / 2), (if 0 < Real.cos u then (1 : ℝ) else 0) =
        ∫ u in Set.Ioo (-Real.pi / 2) (Real.pi / 2), (1 : ℝ) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
      rw [if_pos (Real.cos_pos_of_mem_Ioo (by rw [← neg_div]; exact hu))]
    rw [hcongr, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have h2 : (∫ u in (Real.pi / 2)..(3 * Real.pi / 2), if 0 < Real.cos u then (1 : ℝ) else 0) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    refine MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun u hu => ?_)
    have hneg : Real.cos u < 0 := by
      have hmem : u - Real.pi ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hpos := Real.cos_pos_of_mem_Ioo (by rw [← neg_div]; exact hmem)
      have hcos : Real.cos (u - Real.pi) = -Real.cos u := Real.cos_sub_pi u
      linarith
    rw [if_neg (not_lt.mpr hneg.le)]
  have hi1 : IntervalIntegrable (fun u : ℝ => if 0 < Real.cos u then (1 : ℝ) else 0) volume
      (-Real.pi / 2) (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])]
    refine (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (-Real.pi / 2) (Real.pi / 2)) volume).congr_fun
      (fun u hu => (if_pos (Real.cos_pos_of_mem_Ioo (by rw [← neg_div]; exact hu))).symm) measurableSet_Ioo
  have hi2 : IntervalIntegrable (fun u : ℝ => if 0 < Real.cos u then (1 : ℝ) else 0) volume
      (Real.pi / 2) (3 * Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])]
    refine (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Set.Ioo (Real.pi / 2) (3 * Real.pi / 2)) volume).congr_fun
      (fun u hu => ?_) measurableSet_Ioo
    have hmem : u - Real.pi ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hneg : Real.cos u < 0 := by linarith [Real.cos_pos_of_mem_Ioo (by rw [← neg_div]; exact hmem), Real.cos_sub_pi u]
    exact (if_neg (not_lt.mpr hneg.le)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, h1, h2, add_zero]

/-- **Small-Radius Quadratic Limit for Locally `C¹` Half-Space Phases:**
    If `IsSubharmonicPhase w z₀ R` agrees with `max (h z) 0` on a small ball `B(z₀, δ₀)`
    (`0 < δ₀ ≤ R`), where `h` is `C¹` on `B(z₀, δ₀)` with `h z₀ = 0` and `|∇h(z₀)|² > 0`, then
    `I_w(z₀, r) / r² → (π / 2) * |∇h(z₀)|²` as `r ↓ 0`. -/
theorem dirichletEnergy_div_sq_tendsto_of_c1_pos {w h : ℂ → ℝ} {z₀ : ℂ} {R δ₀ : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hδ₀ : 0 < δ₀) (hδR : δ₀ ≤ R)
    (hh_cd : ContDiffOn ℝ 1 h (Metric.ball z₀ δ₀))
    (hh0 : h z₀ = 0) (hg_pos : 0 < gradSqReal h z₀)
    (hlocal : ∀ z ∈ Metric.ball z₀ δ₀, w z = max (h z) 0) :
    Tendsto (fun r => dirichletEnergy w z₀ r / r ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.pi / 2) * gradSqReal h z₀)) := by
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  -- Gradient vector `g = (hx(z₀), hy(z₀)) ≠ 0`, `‖g‖² = gradSqReal h z₀ > 0`, angle `α = arg g`:
  set g : ℂ := ⟨partialX h z₀, partialY h z₀⟩
  have hg_norm_sq : ‖g‖ ^ 2 = gradSqReal h z₀ := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, gradSqReal]; dsimp [g]; ring
  have hg_norm_pos : 0 < ‖g‖ := by nlinarith [norm_nonneg g]
  set α : ℝ := Complex.arg g
  have hdir_eq : ∀ θ : ℝ, Real.cos θ * partialX h z₀ + Real.sin θ * partialY h z₀ =
      ‖g‖ * Real.cos (θ - α) := by
    intro θ
    have hpol := Complex.norm_mul_exp_arg_mul_I g
    have hre : partialX h z₀ = ‖g‖ * Real.cos α := by
      have := congr_arg Complex.re hpol
      simpa [g, α, Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using this.symm
    have him : partialY h z₀ = ‖g‖ * Real.sin α := by
      have := congr_arg Complex.im hpol
      simpa [g, α, Complex.exp_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using this.symm
    rw [hre, him, Real.cos_sub]; ring
  -- Continuity of `gradSqReal h` on `B(z₀, δ₀)`:
  have hfd_c : ContinuousOn (fderiv ℝ h) (Metric.ball z₀ δ₀) := fun z hz =>
    ((hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hhx_c : ContinuousOn (partialX h) (Metric.ball z₀ δ₀) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_continuousOn hfd_c
  have hhy_c : ContinuousOn (partialY h) (Metric.ball z₀ δ₀) :=
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp_continuousOn hfd_c
  have hgh_c : ContinuousOn (gradSqReal h) (Metric.ball z₀ δ₀) :=
    (hhx_c.pow 2).add (hhy_c.pow 2)
  have hh_diff0 : DifferentiableAt ℝ h z₀ :=
    (hh_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀))).differentiableAt (by norm_num)
  -- Step 1: For every `θ` with `cos (θ - α) ≠ 0`, `phaseGradSq w (z₀ + ρ e^{iθ}) → gsq * 1_{cos(θ-α)>0}` as `ρ ↓ 0`!
  have hpt_lim : ∀ θ : ℝ, Real.cos (θ - α) ≠ 0 →
      Tendsto (fun ρ : ℝ => phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (𝓝[>] (0 : ℝ))
        (𝓝 (if 0 < Real.cos (θ - α) then gradSqReal h z₀ else 0)) := by
    intro θ hcos_ne
    have hline_d : HasDerivAt (fun ρ : ℝ => h (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (‖g‖ * Real.cos (θ - α)) 0 := by
      have h1 := hasDerivAt_polar_radial (v := h) (z₀ := z₀) (ρ := 0) (θ := θ) (by simpa using hh_diff0)
      simpa [hdir_eq θ] using h1
    have hslope : Tendsto (fun ρ : ℝ => h (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / ρ)
        (𝓝[>] (0 : ℝ)) (𝓝 (‖g‖ * Real.cos (θ - α))) := by
      have hs := hasDerivAt_iff_tendsto_slope_zero.mp hline_d
      refine (hs.mono_left (nhdsWithin_mono 0 (fun t ht => ne_of_gt ht))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ρ _
      simp [hh0, div_eq_inv_mul]
    rcases lt_or_gt_of_ne hcos_ne with hcos_neg | hcos_pos
    · rw [if_neg (not_lt.mpr hcos_neg.le)]
      refine tendsto_const_nhds.congr' ?_
      have hev_neg : ∀ᶠ (ρ : ℝ) in 𝓝[>] (0 : ℝ),
          h (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / ρ < 0 :=
        hslope.eventually (Iio_mem_nhds (mul_neg_of_pos_of_neg hg_norm_pos hcos_neg))
      filter_upwards [Ioo_mem_nhdsGT hδ₀, hev_neg] with ρ hρ hq
      have hball : z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ δ₀ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ.2
      have hneg : h (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) < 0 :=
        (div_neg_iff.mp hq).resolve_left (fun h => not_lt_of_ge hρ.1.le h.2) |>.1
      have hw0 : w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 := by
        rw [hlocal _ hball, max_eq_right hneg.le]
      symm; unfold phaseGradSq; rw [hw0, if_neg (lt_irrefl 0)]
    · rw [if_pos hcos_pos]
      have hgh_lim : Tendsto (fun ρ : ℝ => gradSqReal h (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (𝓝[>] (0 : ℝ)) (𝓝 (gradSqReal h z₀)) := by
        have hcurve : Continuous (fun ρ : ℝ => z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
        have h1 : ContinuousAt (fun ρ : ℝ => gradSqReal h (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) 0 :=
          ContinuousAt.comp (g := gradSqReal h)
            (f := fun ρ : ℝ => z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            (by simpa using hgh_c.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀)))
            hcurve.continuousAt
        simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
      refine hgh_lim.congr' ?_
      have hev_pos : ∀ᶠ (ρ : ℝ) in 𝓝[>] (0 : ℝ),
          0 < h (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / ρ :=
        hslope.eventually (Ioi_mem_nhds (mul_pos hg_norm_pos hcos_pos))
      filter_upwards [Ioo_mem_nhdsGT hδ₀, hev_pos] with ρ hρ hq
      have hball : z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ δ₀ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ.2
      have hpos : 0 < h (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        (div_pos_iff.mp hq).resolve_right (fun h => not_lt_of_ge hρ.1.le h.2) |>.1
      -- Near `z = z₀ + ρ e^{iθ}`, `h > 0` on an open ball inside `B(z₀, δ₀)`, so `w =ᶠ[𝓝 z] h`!
      set z : ℂ := z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hz_open : IsOpen {u ∈ Metric.ball z₀ δ₀ | 0 < h u} := by
        have h1 : IsOpen (Metric.ball z₀ δ₀ ∩ h ⁻¹' Set.Ioi 0) :=
          hh_cd.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioi
        convert h1 using 1; ext u; simp
      have hev_wh : w =ᶠ[𝓝 z] h :=
        Filter.eventually_of_mem (hz_open.mem_nhds ⟨hball, hpos⟩) (fun u hu => by
          rw [hlocal u hu.1, max_eq_left hu.2.le])
      have hw_pos : 0 < w z := by rw [hlocal z hball, max_eq_left hpos.le]; exact hpos
      symm
      unfold phaseGradSq
      rw [if_pos hw_pos]
      simp [gradSqReal, partialX, partialY, hev_wh.fderiv_eq]
  -- Step 2: The zero set `{θ | cos(θ - α) = 0}` is countable, hence measure zero!
  have hae_cos_ne : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))), Real.cos (θ - α) ≠ 0 := by
    have hcount : ({θ : ℝ | Real.cos (θ - α) = 0}).Countable := by
      have hsub : {θ : ℝ | Real.cos (θ - α) = 0} ⊆
          Set.range (fun k : ℤ => α + (2 * (k : ℝ) + 1) * Real.pi / 2) := by
        intro θ hθ
        obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hθ
        exact ⟨k, by linarith⟩
      exact (Set.countable_range _).mono hsub
    have hzero : volume {θ : ℝ | Real.cos (θ - α) = 0} = 0 := hcount.measure_zero volume
    have hzero_r : (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) {θ : ℝ | Real.cos (θ - α) = 0} = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hzero) bot_le
    exact ae_iff.mpr (by simpa using hzero_r)
  -- Step 3: By DCT on `[0, 2π]`, `∫₀^{2π} phaseGradSq w (z₀ + ρ e^{iθ}) dθ → π * gradSqReal h z₀`!
  obtain ⟨L, hL0, hL⟩ := hw.grad_bounded (δ₀ / 2) (half_pos hδ₀) (lt_of_lt_of_le (half_lt_self hδ₀) hδR)
  have hcircle_lim : Tendsto (fun ρ : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi * gradSqReal h z₀)) := by
    have htarget : (∫ θ in (0 : ℝ)..(2 * Real.pi), if 0 < Real.cos (θ - α) then gradSqReal h z₀ else 0) =
        Real.pi * gradSqReal h z₀ := by
      have hrew : ∀ θ : ℝ, (if 0 < Real.cos (θ - α) then gradSqReal h z₀ else 0) =
          (if 0 < Real.cos (θ - α) then (1 : ℝ) else 0) * gradSqReal h z₀ := fun θ => by
        split_ifs <;> ring
      simp_rw [hrew]
      rw [intervalIntegral.integral_mul_const, integral_cos_pos_indicator α]
    rw [← htarget]
    refine intervalIntegral_tendsto_of_dominated h2pi_nn (sq_nonneg L) ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hδ₀)] with ρ hρ
      -- `phaseGradSq w` is pointwise limit of continuous `gradSqReal (regPhase (1/(n+1)) w)`, hence `AEStronglyMeasurable`!
      have hseq : ∀ n : ℕ, 0 < (1 : ℝ) / ((n : ℝ) + 1) := fun n => by positivity
      have hlim_seq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Filter.Eventually.of_forall hseq⟩
      refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ) (f := fun (n : ℕ) (θ : ℝ) =>
          phaseGradSq (regPhase (1 / ((n : ℝ) + 1)) w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ?_ ?_
      · intro n
        obtain ⟨hcd, hbounds, _, _⟩ := hw.reg_properties (hseq n)
        have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase (1 / ((n : ℝ) + 1)) w)) (Metric.ball z₀ R) := fun z hz =>
          ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
        have hgs_c : ContinuousOn (gradSqReal (regPhase (1 / ((n : ℝ) + 1)) w)) (Metric.ball z₀ R) :=
          (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2).add
          (((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2)
        have hmaps : MapsTo (fun θ : ℝ => z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            (Set.Ioc 0 (2 * Real.pi)) (Metric.ball z₀ R) := fun θ _ => by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact lt_of_lt_of_le (lt_trans hρ.2 (half_lt_self hδ₀)) hδR
        have hc : ContinuousOn (fun θ : ℝ => phaseGradSq (regPhase (1 / ((n : ℝ) + 1)) w)
            (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (Set.Ioc 0 (2 * Real.pi)) := by
          refine (hgs_c.comp (by fun_prop) hmaps).congr (fun θ hθ => ?_)
          have hz := hmaps hθ
          set z : ℂ := z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          unfold phaseGradSq; split_ifs with hpos
          · rfl
          · have hv0 : regPhase (1 / ((n : ℝ) + 1)) w z = 0 := le_antisymm (not_lt.mp hpos) (hbounds z hz).1
            have hmin : IsLocalMin (regPhase (1 / ((n : ℝ) + 1)) w) z := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
              rw [hv0]; exact (hbounds u hu).1
            change (0 : ℝ) = gradSqReal (regPhase (1 / ((n : ℝ) + 1)) w) z
            rw [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]; simp
        exact hc.aestronglyMeasurable measurableSet_Ioc
      · refine Filter.Eventually.of_forall (fun θ => ?_)
        have hz : z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact lt_of_lt_of_le (lt_trans hρ.2 (half_lt_self hδ₀)) hδR
        have hlim_ψ' := (smoothPosApproxDeriv_tendsto (w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).comp hlim_seq
        have hprod := (hlim_ψ'.pow 2).mul_const (phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        have htg : (if 0 < w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) then (1 : ℝ) else 0) ^ 2 *
            phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
            phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
          unfold phaseGradSq; split_ifs <;> simp
        rw [htg] at hprod
        refine hprod.congr (fun n => ?_)
        obtain ⟨_, hbounds, hgrad, _⟩ := hw.reg_properties (hseq n)
        set z : ℂ := z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
        have hphase_eq : phaseGradSq (regPhase (1 / ((n : ℝ) + 1)) w) z =
            gradSqReal (regPhase (1 / ((n : ℝ) + 1)) w) z := by
          unfold phaseGradSq; split_ifs with hpos
          · rfl
          · have hv0 : regPhase (1 / ((n : ℝ) + 1)) w z = 0 := le_antisymm (not_lt.mp hpos) (hbounds z hz).1
            have hmin : IsLocalMin (regPhase (1 / ((n : ℝ) + 1)) w) z := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
              rw [hv0]; exact (hbounds u hu).1
            rw [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]; simp
        rw [hphase_eq, hgrad z hz]; rfl
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hδ₀)] with ρ hρ θ _
      rw [Real.norm_eq_abs, abs_of_nonneg (phaseGradSq_nonneg _ _)]
      have hz_c : z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall z₀ (δ₀ / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ.2.le
      unfold phaseGradSq; split_ifs with hpos
      · exact hL _ hz_c hpos
      · exact sq_nonneg L
    · filter_upwards [hae_cos_ne] with θ hθ
      exact hpt_lim θ hθ
  -- Step 4: Integrate `circleEnergyDensity w z₀ ρ = ρ * (π * gradSqReal h z₀ + o(1))` over `[0, r]`!
  rw [Metric.tendsto_nhds]
  intro η hη
  have hev_c := (Metric.tendsto_nhds.mp hcircle_lim) η hη
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_c
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := hev_c
  set δ2 : ℝ := min δ1 (δ₀ / 2)
  have hδ2_pos : 0 < δ2 := lt_min hδ1_pos (half_pos hδ₀)
  filter_upwards [Ioo_mem_nhdsGT hδ2_pos] with r hr
  have hr0 : 0 < r := hr.1
  have hrR : r < R := lt_of_lt_of_le (lt_of_lt_of_le hr.2 (min_le_right _ _)) (by linarith)
  have hint_0r := (hw.reg_tendsto_all hr0 hrR).2.2.2.2
  have hlo_pt : ∀ ρ ∈ Set.Ioo (0 : ℝ) r,
      (Real.pi * gradSqReal h z₀ - η) * ρ ≤ circleEnergyDensity w z₀ ρ := by
    intro ρ hρ
    have hρ_mem : dist ρ (0 : ℝ) < δ1 := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hρ.1]
      exact lt_of_lt_of_le (lt_trans hρ.2 hr.2) (min_le_left _ _)
    have hdist := hδ1 hρ_mem hρ.1
    rw [Real.dist_eq, abs_lt] at hdist
    unfold circleEnergyDensity
    nlinarith [hρ.1]
  have hhi_pt : ∀ ρ ∈ Set.Ioo (0 : ℝ) r,
      circleEnergyDensity w z₀ ρ ≤ (Real.pi * gradSqReal h z₀ + η) * ρ := by
    intro ρ hρ
    have hρ_mem : dist ρ (0 : ℝ) < δ1 := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hρ.1]
      exact lt_of_lt_of_le (lt_trans hρ.2 hr.2) (min_le_left _ _)
    have hdist := hδ1 hρ_mem hρ.1
    rw [Real.dist_eq, abs_lt] at hdist
    unfold circleEnergyDensity
    nlinarith [hρ.1]
  have hint_id : (∫ ρ in (0 : ℝ)..r, ρ) = r ^ 2 / 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => s ^ 2 / 2) (f' := fun s => s)
      (fun s _ => by have h1 := (hasDerivAt_pow 2 s).div_const 2; convert h1 using 1; ring)
      (continuous_id.intervalIntegrable 0 r)
    rw [hftc]; ring
  have hlo_int : (Real.pi * gradSqReal h z₀ - η) * (r ^ 2 / 2) ≤ dirichletEnergy w z₀ r := by
    have h1 : (∫ ρ in (0 : ℝ)..r, (Real.pi * gradSqReal h z₀ - η) * ρ) ≤ dirichletEnergy w z₀ r := by
      unfold dirichletEnergy
      rw [intervalIntegral.integral_of_le hr0.le, intervalIntegral.integral_of_le hr0.le,
        ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc, ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
      refine MeasureTheory.setIntegral_mono_on
        (((continuous_const.mul continuous_id).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr0.le).mp hint_0r |>.mono_set Set.Ioo_subset_Ioc_self)
        measurableSet_Ioo hlo_pt
    rw [intervalIntegral.integral_const_mul, hint_id] at h1
    exact h1
  have hhi_int : dirichletEnergy w z₀ r ≤ (Real.pi * gradSqReal h z₀ + η) * (r ^ 2 / 2) := by
    have h1 : dirichletEnergy w z₀ r ≤ ∫ ρ in (0 : ℝ)..r, (Real.pi * gradSqReal h z₀ + η) * ρ := by
      unfold dirichletEnergy
      rw [intervalIntegral.integral_of_le hr0.le, intervalIntegral.integral_of_le hr0.le,
        ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc, ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
      refine MeasureTheory.setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr0.le).mp hint_0r |>.mono_set Set.Ioo_subset_Ioc_self)
        (((continuous_const.mul continuous_id).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self)
        measurableSet_Ioo hhi_pt
    rw [intervalIntegral.integral_const_mul, hint_id] at h1
    exact h1
  rw [Real.dist_eq, abs_lt]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hlo_div : (Real.pi / 2) * gradSqReal h z₀ - η / 2 ≤ dirichletEnergy w z₀ r / r ^ 2 := by
    rw [le_div_iff₀ hr2]; linarith
  have hhi_div : dirichletEnergy w z₀ r / r ^ 2 ≤ (Real.pi / 2) * gradSqReal h z₀ + η / 2 := by
    rw [div_le_iff₀ hr2]; linarith
  exact ⟨by linarith, by linarith⟩

/-- **Lemma 4.1(c) — Full Two-Phase ACF Monotonicity & Mean-Square Lower Bound:**
    If `w₁, w₂` are disjoint `IsSubharmonicPhase`s on `B(z₀, R)` agreeing near `z₀` with
    `max (h₁ z) 0` and `max (h₂ z) 0` for `C¹` functions `h₁, h₂` vanishing at `z₀` with nonzero
    gradients `g₁ = |∇h₁(z₀)|`, `g₂ = |∇h₂(z₀)|`, then:
    (1) `J(r) = I_{w₁}(z₀, r) * I_{w₂}(z₀, r) / r⁴` is nondecreasing on `(0, R)`;
    (2) `J(r) → (π / 2)² * g₁² * g₂²` as `r ↓ 0`;
    (3) `(π / 2)² * g₁² * g₂² ≤ J(r)` for all `r ∈ (0, R)`;
    (4) `π * r² * g₁ * g₂ ≤ m_{w₁}(z₀, r) + m_{w₂}(z₀, r)` for all `r ∈ (0, R)`;
    (5) if `w₁, w₂` are also continuous on `closedBall z₀ R`, then
        `π * R² * g₁ * g₂ ≤ m_{w₁}(z₀, R) + m_{w₂}(z₀, R)`. -/
theorem lemma_4_1_c_acf_monotone_and_lower {w₁ w₂ h₁ h₂ : ℂ → ℝ} {z₀ : ℂ} {R δ₀ : ℝ}
    (hw₁ : IsSubharmonicPhase w₁ z₀ R) (hw₂ : IsSubharmonicPhase w₂ z₀ R)
    (hdisj : ∀ z ∈ Metric.ball z₀ R, w₁ z * w₂ z = 0)
    (hδ₀ : 0 < δ₀) (hδR : δ₀ ≤ R)
    (hh₁_cd : ContDiffOn ℝ 1 h₁ (Metric.ball z₀ δ₀))
    (hh₂_cd : ContDiffOn ℝ 1 h₂ (Metric.ball z₀ δ₀))
    (hh₁0 : h₁ z₀ = 0) (hh₂0 : h₂ z₀ = 0)
    (hg₁_pos : 0 < gradSqReal h₁ z₀) (hg₂_pos : 0 < gradSqReal h₂ z₀)
    (hloc₁ : ∀ z ∈ Metric.ball z₀ δ₀, w₁ z = max (h₁ z) 0)
    (hloc₂ : ∀ z ∈ Metric.ball z₀ δ₀, w₂ z = max (h₂ z) 0) :
    let g₁ : ℝ := Real.sqrt (gradSqReal h₁ z₀)
    let g₂ : ℝ := Real.sqrt (gradSqReal h₂ z₀)
    (∀ r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → r₂ < R →
      dirichletEnergy w₁ z₀ r₁ * dirichletEnergy w₂ z₀ r₁ / r₁ ^ 4 ≤
      dirichletEnergy w₁ z₀ r₂ * dirichletEnergy w₂ z₀ r₂ / r₂ ^ 4) ∧
    Tendsto (fun r => dirichletEnergy w₁ z₀ r * dirichletEnergy w₂ z₀ r / r ^ 4) (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.pi / 2) ^ 2 * gradSqReal h₁ z₀ * gradSqReal h₂ z₀)) ∧
    (∀ r, 0 < r → r < R →
      (Real.pi / 2) ^ 2 * gradSqReal h₁ z₀ * gradSqReal h₂ z₀ ≤
      dirichletEnergy w₁ z₀ r * dirichletEnergy w₂ z₀ r / r ^ 4) ∧
    (∀ r, 0 < r → r < R →
      Real.pi * r ^ 2 * g₁ * g₂ ≤ circleMeanSq w₁ z₀ r + circleMeanSq w₂ z₀ r) ∧
    (ContinuousOn w₁ (Metric.closedBall z₀ R) → ContinuousOn w₂ (Metric.closedBall z₀ R) →
      Real.pi * R ^ 2 * g₁ * g₂ ≤ circleMeanSq w₁ z₀ R + circleMeanSq w₂ z₀ R) := by
  intro g₁ g₂
  have hlim₁ := dirichletEnergy_div_sq_tendsto_of_c1_pos hw₁ hδ₀ hδR hh₁_cd hh₁0 hg₁_pos hloc₁
  have hlim₂ := dirichletEnergy_div_sq_tendsto_of_c1_pos hw₂ hδ₀ hδR hh₂_cd hh₂0 hg₂_pos hloc₂
  have hlim_J : Tendsto (fun r => dirichletEnergy w₁ z₀ r * dirichletEnergy w₂ z₀ r / r ^ 4)
      (𝓝[>] (0 : ℝ)) (𝓝 ((Real.pi / 2) ^ 2 * gradSqReal h₁ z₀ * gradSqReal h₂ z₀)) := by
    have hmul := hlim₁.mul hlim₂
    have htg : (Real.pi / 2 * gradSqReal h₁ z₀) * (Real.pi / 2 * gradSqReal h₂ z₀) =
        (Real.pi / 2) ^ 2 * gradSqReal h₁ z₀ * gradSqReal h₂ z₀ := by ring
    rw [htg] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hrne : r ≠ 0 := (Set.mem_Ioi.mp hr).ne'
    field_simp [hrne]
  -- `dirichletEnergy w₁ z₀ r > 0` and `dirichletEnergy w₂ z₀ r > 0` for ALL `r ∈ (0, R)`!
  have hI₁_pos : ∀ r, 0 < r → r < R → 0 < dirichletEnergy w₁ z₀ r := by
    intro r hr0 hrR
    have hev := hlim₁.eventually (Ioi_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 2 * gradSqReal h₁ z₀))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ1, hδ1_pos, hδ1⟩ := hev
    set r0 : ℝ := min (r / 2) (δ1 / 2)
    have hr0_pos : 0 < r0 := lt_min (half_pos hr0) (half_pos hδ1_pos)
    have hr0_lt : r0 < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr0)
    have hdiv_pos : 0 < dirichletEnergy w₁ z₀ r0 / r0 ^ 2 :=
      hδ1 (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hr0_pos]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ1_pos)) hr0_pos
    have h0_pos : 0 < dirichletEnergy w₁ z₀ r0 := (div_pos_iff_of_pos_right (sq_pos_of_pos hr0_pos)).mp hdiv_pos
    exact lt_of_lt_of_le h0_pos (hw₁.dirichletEnergy_mono hr0_pos hr0_lt.le hrR)
  have hI₂_pos : ∀ r, 0 < r → r < R → 0 < dirichletEnergy w₂ z₀ r := by
    intro r hr0 hrR
    have hev := hlim₂.eventually (Ioi_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 2 * gradSqReal h₂ z₀))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ1, hδ1_pos, hδ1⟩ := hev
    set r0 : ℝ := min (r / 2) (δ1 / 2)
    have hr0_pos : 0 < r0 := lt_min (half_pos hr0) (half_pos hδ1_pos)
    have hr0_lt : r0 < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr0)
    have hdiv_pos : 0 < dirichletEnergy w₂ z₀ r0 / r0 ^ 2 :=
      hδ1 (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hr0_pos]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ1_pos)) hr0_pos
    have h0_pos : 0 < dirichletEnergy w₂ z₀ r0 := (div_pos_iff_of_pos_right (sq_pos_of_pos hr0_pos)).mp hdiv_pos
    exact lt_of_lt_of_le h0_pos (hw₂.dirichletEnergy_mono hr0_pos hr0_lt.le hrR)
  -- (1) Monotonicity of `J(r)` on `(0, R)` from `lemma_4_1_b_multiphase_growth` with `k = 2`!
  have hJ_mono : ∀ r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → r₂ < R →
      dirichletEnergy w₁ z₀ r₁ * dirichletEnergy w₂ z₀ r₁ / r₁ ^ 4 ≤
      dirichletEnergy w₁ z₀ r₂ * dirichletEnergy w₂ z₀ r₂ / r₂ ^ 4 := by
    intro r₁ r₂ hr₁ hr₁₂ hr₂R
    let wf : Fin 2 → ℂ → ℝ := ![w₁, w₂]
    have hwf : ∀ i : Fin 2, IsSubharmonicPhase (wf i) z₀ R := fun i => by fin_cases i <;> assumption
    have hdj : ∀ i j : Fin 2, i ≠ j → ∀ z ∈ Metric.ball z₀ R, wf i z * wf j z = 0 := by
      intro i j hij z hz
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hdisj z hz
      · rw [mul_comm]; exact hdisj z hz
      · exact absurd rfl hij
    have hIpos : ∀ i : Fin 2, 0 < dirichletEnergy (wf i) z₀ r₁ := fun i => by
      fin_cases i
      · exact hI₁_pos r₁ hr₁ (lt_of_le_of_lt hr₁₂ hr₂R)
      · exact hI₂_pos r₁ hr₁ (lt_of_le_of_lt hr₁₂ hr₂R)
    have hgrow := lemma_4_1_b_multiphase_growth (k := 2) le_rfl hwf hdj hr₁ hr₁₂ hr₂R hIpos
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, wf] at hgrow
    have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr₁₂
    have hI₁r₁ := hI₁_pos r₁ hr₁ (lt_of_le_of_lt hr₁₂ hr₂R)
    have hI₂r₁ := hI₂_pos r₁ hr₁ (lt_of_le_of_lt hr₁₂ hr₂R)
    have hpow : (r₂ / r₁) ^ (2 ^ 2) = r₂ ^ 4 / r₁ ^ 4 := by rw [div_pow]; norm_num
    rw [hpow, div_mul_div_comm] at hgrow
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hgrow ⊢
    nlinarith
  -- (3) Lower bound `J(r) ≥ (π / 2)² g₁² g₂²` for all `r ∈ (0, R)`!
  have hJ_ge : ∀ r, 0 < r → r < R →
      (Real.pi / 2) ^ 2 * gradSqReal h₁ z₀ * gradSqReal h₂ z₀ ≤
      dirichletEnergy w₁ z₀ r * dirichletEnergy w₂ z₀ r / r ^ 4 := by
    intro r hr0 hrR
    refine le_of_tendsto hlim_J ?_
    filter_upwards [Ioo_mem_nhdsGT hr0] with s hs
    exact hJ_mono s r hs.1 hs.2.le hrR
  -- (4) Circle mean-square lower bound `m₁(r) + m₂(r) ≥ π r² g₁ g₂` for all `r ∈ (0, R)`!
  have hmsq_ge : ∀ r, 0 < r → r < R →
      Real.pi * r ^ 2 * g₁ * g₂ ≤ circleMeanSq w₁ z₀ r + circleMeanSq w₂ z₀ r := by
    intro r hr0 hrR
    -- For every `0 < r₁ < r`, integrated flux + AM–GM gives:
    -- `m₁(r) + m₂(r) - (m₁(r₁) + m₂(r₁)) ≥ ∫_{r₁}^r (2/ρ)(I₁(ρ) + I₂(ρ)) dρ ≥ ∫_{r₁}^r 2π g₁ g₂ ρ dρ = π g₁ g₂ (r² - r₁²)`!
    have hstep : ∀ r₁, 0 < r₁ → r₁ < r →
        Real.pi * (r ^ 2 - r₁ ^ 2) * g₁ * g₂ ≤
          (circleMeanSq w₁ z₀ r + circleMeanSq w₂ z₀ r) - (circleMeanSq w₁ z₀ r₁ + circleMeanSq w₂ z₀ r₁) := by
      intro r₁ hr₁ hr₁r
      have hf₁ := lemma_4_1_a_integrated_flux hw₁ hr₁ hr₁r.le hrR
      have hf₂ := lemma_4_1_a_integrated_flux hw₂ hr₁ hr₁r.le hrR
      have hint_w : ∀ (w : ℂ → ℝ), IsSubharmonicPhase w z₀ R →
          IntervalIntegrable (fun ρ => (2 / ρ) * dirichletEnergy w z₀ ρ) volume r₁ r := by
        intro w hw
        have hint_r := (hw.reg_tendsto_all hr0 hrR).2.2.2.2
        have hcont_I : ContinuousOn (fun ρ => dirichletEnergy w z₀ ρ) (Set.Icc 0 r) := by
          simpa [dirichletEnergy, Set.uIcc_of_le hr0.le] using
            intervalIntegral.continuousOn_primitive_interval' hint_r left_mem_uIcc
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr₁r.le]
        refine Integrable.mono'
          (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => (2 / r₁) * dirichletEnergy w z₀ r) (Set.Ioc r₁ r) volume)
          ((((continuousOn_const : ContinuousOn (fun _ : ℝ => (2 : ℝ)) (Set.Ioc r₁ r)).div continuousOn_id (fun ρ hρ => (lt_trans hr₁ hρ.1).ne')).aestronglyMeasurable measurableSet_Ioc).mul
            ((hcont_I.mono (show Set.Ioc r₁ r ⊆ Set.Icc 0 r from fun ρ hρ => ⟨hr₁.le.trans hρ.1.le, hρ.2⟩)).aestronglyMeasurable measurableSet_Ioc)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
        have hρ0 : 0 < ρ := lt_trans hr₁ hρ.1
        have hnn := hw.dirichletEnergy_nonneg hρ0.le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hnn)]
        exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hr₁ hρ.1.le)
          (hw.dirichletEnergy_mono hρ0 hρ.2 hrR) hnn (by positivity)
      have hpt : ∀ ρ ∈ Set.Icc r₁ r,
          2 * Real.pi * g₁ * g₂ * ρ ≤ (2 / ρ) * dirichletEnergy w₁ z₀ ρ + (2 / ρ) * dirichletEnergy w₂ z₀ ρ := by
        intro ρ hρ
        have hρ0 : 0 < ρ := lt_of_lt_of_le hr₁ hρ.1
        have hρR : ρ < R := lt_of_le_of_lt hρ.2 hrR
        have hJ := hJ_ge ρ hρ0 hρR
        have hI1 := hw₁.dirichletEnergy_nonneg hρ0.le
        have hI2 := hw₂.dirichletEnergy_nonneg hρ0.le
        have hg1_sq : g₁ ^ 2 = gradSqReal h₁ z₀ := Real.sq_sqrt hg₁_pos.le
        have hg2_sq : g₂ ^ 2 = gradSqReal h₂ z₀ := Real.sq_sqrt hg₂_pos.le
        have hprod_ge : (Real.pi / 2) ^ 2 * g₁ ^ 2 * g₂ ^ 2 * ρ ^ 4 ≤
            dirichletEnergy w₁ z₀ ρ * dirichletEnergy w₂ z₀ ρ := by
          rw [hg1_sq, hg2_sq]
          exact (le_div_iff₀ (by positivity : 0 < ρ ^ 4)).mp hJ
        have hamgm : 4 * (dirichletEnergy w₁ z₀ ρ * dirichletEnergy w₂ z₀ ρ) ≤
            (dirichletEnergy w₁ z₀ ρ + dirichletEnergy w₂ z₀ ρ) ^ 2 := by
          nlinarith [sq_nonneg (dirichletEnergy w₁ z₀ ρ - dirichletEnergy w₂ z₀ ρ)]
        have hsq : (Real.pi * g₁ * g₂ * ρ ^ 2) ^ 2 ≤ (dirichletEnergy w₁ z₀ ρ + dirichletEnergy w₂ z₀ ρ) ^ 2 := by
          have hrew : (Real.pi * g₁ * g₂ * ρ ^ 2) ^ 2 = 4 * ((Real.pi / 2) ^ 2 * g₁ ^ 2 * g₂ ^ 2 * ρ ^ 4) := by ring
          linarith
        have hsum_ge : Real.pi * g₁ * g₂ * ρ ^ 2 ≤ dirichletEnergy w₁ z₀ ρ + dirichletEnergy w₂ z₀ ρ := by
          nlinarith [hI1, hI2, Real.pi_pos, Real.sqrt_nonneg (gradSqReal h₁ z₀), Real.sqrt_nonneg (gradSqReal h₂ z₀)]
        have hmul := mul_le_mul_of_nonneg_left hsum_ge (show (0 : ℝ) ≤ 2 / ρ by positivity)
        have hrew2 : (2 / ρ) * (Real.pi * g₁ * g₂ * ρ ^ 2) = 2 * Real.pi * g₁ * g₂ * ρ := by
          field_simp [hρ0.ne']
        have hrew3 : (2 / ρ) * (dirichletEnergy w₁ z₀ ρ + dirichletEnergy w₂ z₀ ρ) =
            (2 / ρ) * dirichletEnergy w₁ z₀ ρ + (2 / ρ) * dirichletEnergy w₂ z₀ ρ := by ring
        linarith
      have hmono := intervalIntegral.integral_mono_on hr₁r.le
        ((by fun_prop : Continuous (fun ρ : ℝ => 2 * Real.pi * g₁ * g₂ * ρ)).intervalIntegrable r₁ r)
        ((hint_w w₁ hw₁).add (hint_w w₂ hw₂)) hpt
      rw [intervalIntegral.integral_add (hint_w w₁ hw₁) (hint_w w₂ hw₂),
        intervalIntegral.integral_const_mul] at hmono
      have hint_id : (∫ ρ in r₁..r, ρ) = (r ^ 2 - r₁ ^ 2) / 2 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ => s ^ 2 / 2) (f' := fun s => s)
          (fun s _ => by have h1 := (hasDerivAt_pow 2 s).div_const 2; convert h1 using 1; ring)
          (continuous_id.intervalIntegrable r₁ r)
        rw [hftc]; ring
      rw [hint_id] at hmono
      linarith
    -- Pass `r₁ ↓ 0` using `w₁ z₀ = 0`, `w₂ z₀ = 0` so `circleMeanSq w_i z₀ r₁ → 0`!
    have hmsq_zero : ∀ (w : ℂ → ℝ), IsSubharmonicPhase w z₀ R → w z₀ = 0 →
        Tendsto (fun s => circleMeanSq w z₀ s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      intro w hw hw0
      rw [Metric.tendsto_nhds]
      intro η hη
      have hc0 : ContinuousAt w z₀ := hw.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (lt_trans hr0 hrR)))
      obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.continuousAt_iff.mp hc0 (Real.sqrt (η / (4 * Real.pi))) (by positivity)
      filter_upwards [Ioo_mem_nhdsGT (lt_min hδ1_pos (lt_trans hr0 hrR))] with s hs
      have hs0 : 0 < s := hs.1
      have hs_δ1 : s < δ1 := lt_of_lt_of_le hs.2 (min_le_left _ _)
      have hs_R : s < R := lt_of_lt_of_le hs.2 (min_le_right _ _)
      have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          w (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 ≤ η / (4 * Real.pi) := by
        intro θ _
        have hd : dist (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) z₀ < δ1 := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hs0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hs_δ1
        have h1 := hδ1 hd
        rw [Real.dist_eq, hw0, sub_zero] at h1
        have hsq := pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
        rw [sq_abs, Real.sq_sqrt (by positivity)] at hsq
        exact hsq.le
      have hc_s : ContinuousOn (fun θ : ℝ => w (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
          (Set.Icc (0 : ℝ) (2 * Real.pi)) :=
        (hw.continuousOn.comp (by fun_prop) (fun θ _ => by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hs0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hs_R)).pow 2
      have hm := intervalIntegral.integral_mono_on h2pi_nn (hc_s.intervalIntegrable_of_Icc h2pi_nn)
        (continuous_const.intervalIntegrable (μ := volume) _ _) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
      have hnn : 0 ≤ circleMeanSq w z₀ s := intervalIntegral.integral_nonneg h2pi_nn (fun _ _ => sq_nonneg _)
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnn]
      unfold circleMeanSq
      have hmul : 2 * Real.pi * (η / (4 * Real.pi)) = η / 2 := by field_simp [Real.pi_pos.ne']; ring
      linarith
    have hw₁0 : w₁ z₀ = 0 := by rw [hloc₁ z₀ (Metric.mem_ball_self hδ₀), hh₁0, max_self]
    have hw₂0 : w₂ z₀ = 0 := by rw [hloc₂ z₀ (Metric.mem_ball_self hδ₀), hh₂0, max_self]
    have hlim_l : Tendsto (fun r₁ : ℝ => Real.pi * (r ^ 2 - r₁ ^ 2) * g₁ * g₂) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.pi * r ^ 2 * g₁ * g₂)) := by
      have h1 : Tendsto (fun r₁ : ℝ => Real.pi * (r ^ 2 - r₁ ^ 2) * g₁ * g₂) (𝓝 (0 : ℝ))
          (𝓝 (Real.pi * (r ^ 2 - 0 ^ 2) * g₁ * g₂)) :=
        ((tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_id.pow 2))).mul tendsto_const_nhds).mul tendsto_const_nhds
      simpa using h1.mono_left nhdsWithin_le_nhds
    have hlim_r : Tendsto (fun r₁ : ℝ =>
        (circleMeanSq w₁ z₀ r + circleMeanSq w₂ z₀ r) - (circleMeanSq w₁ z₀ r₁ + circleMeanSq w₂ z₀ r₁))
        (𝓝[>] (0 : ℝ)) (𝓝 (circleMeanSq w₁ z₀ r + circleMeanSq w₂ z₀ r)) := by
      have h1 := (tendsto_const_nhds (x := circleMeanSq w₁ z₀ r + circleMeanSq w₂ z₀ r)).sub
        ((hmsq_zero w₁ hw₁ hw₁0).add (hmsq_zero w₂ hw₂ hw₂0))
      simpa using h1
    exact le_of_tendsto_of_tendsto hlim_l hlim_r
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hr0) (fun r₁ hr₁ => hstep r₁ hr₁.1 hr₁.2))
  -- (5) Boundary continuity `r ↑ R` when `w₁, w₂` are continuous on `closedBall z₀ R`!
  have hmsq_R : ContinuousOn w₁ (Metric.closedBall z₀ R) → ContinuousOn w₂ (Metric.closedBall z₀ R) →
      Real.pi * R ^ 2 * g₁ * g₂ ≤ circleMeanSq w₁ z₀ R + circleMeanSq w₂ z₀ R := by
    intro hc₁ hc₂
    have hR0 : 0 < R := lt_of_lt_of_le hδ₀ hδR
    have hlim_cm : ∀ (w : ℂ → ℝ), ContinuousOn w (Metric.closedBall z₀ R) →
        Tendsto (fun r : ℝ => circleMeanSq w z₀ r) (𝓝[<] R) (𝓝 (circleMeanSq w z₀ R)) := by
      intro w hc
      have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
          (Set.Icc 0 R ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.closedBall z₀ R) := by
        rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg h1, Complex.norm_exp_ofReal_mul_I, mul_one]; exact h2
      have hF_c : ContinuousOn (fun p : ℝ × ℝ => w (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ^ 2)
          (Set.Icc 0 R ×ˢ Set.Icc 0 (2 * Real.pi)) := (hc.comp (by fun_prop) hmaps).pow 2
      have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF_c
      rw [Metric.uniformContinuousOn_iff] at huc
      rw [Metric.tendsto_nhds]
      intro η hη
      obtain ⟨δu, hδu, hbound⟩ := huc (η / (4 * Real.pi)) (by positivity)
      filter_upwards [Ioo_mem_nhdsLT (show max 0 (R - δu) < R from max_lt hR0 (by linarith))] with r hr
      have hr0 : 0 ≤ r := le_trans (le_max_left _ _) hr.1.le
      have hr_dist : dist r R < δu := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2)]
        have : R - δu < r := lt_of_le_of_lt (le_max_right _ _) hr.1
        linarith
      have hi1 : IntervalIntegrable (fun θ => w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
          volume 0 (2 * Real.pi) :=
        (hF_c.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ => ⟨⟨hr0, hr.2.le⟩, hθ⟩)).intervalIntegrable_of_Icc h2pi_nn
      have hi2 : IntervalIntegrable (fun θ => w (z₀ + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
          volume 0 (2 * Real.pi) :=
        (hF_c.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ => ⟨⟨hR0.le, le_rfl⟩, hθ⟩)).intervalIntegrable_of_Icc h2pi_nn
      rw [Real.dist_eq]
      unfold circleMeanSq
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hle1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi_nn (f := fun θ =>
        w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 -
        w (z₀ + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
      have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          |w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 -
           w (z₀ + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2| ≤ η / (4 * Real.pi) := fun θ hθ =>
        (hbound (r, θ) ⟨⟨hr0, hr.2.le⟩, hθ⟩ (R, θ) ⟨⟨hR0.le, le_rfl⟩, hθ⟩ (by simpa [Prod.dist_eq] using hr_dist)).le
      have hmono := intervalIntegral.integral_mono_on h2pi_nn (hi1.sub hi2).abs (intervalIntegrable_const (μ := volume)) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      have hmul : 2 * Real.pi * (η / (4 * Real.pi)) = η / 2 := by field_simp [Real.pi_pos.ne']; ring
      linarith
    have hlim_l : Tendsto (fun r : ℝ => Real.pi * r ^ 2 * g₁ * g₂) (𝓝[<] R)
        (𝓝 (Real.pi * R ^ 2 * g₁ * g₂)) :=
      ((((tendsto_const_nhds.mul (tendsto_id.pow 2)).mul tendsto_const_nhds).mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds)
    have hlim_r := (hlim_cm w₁ hc₁).add (hlim_cm w₂ hc₂)
    exact le_of_tendsto_of_tendsto hlim_l hlim_r
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hR0) (fun r hr => hmsq_ge r hr.1 hr.2))
  exact ⟨hJ_mono, hlim_J, hJ_ge, hmsq_ge, hmsq_R⟩

/-- **Theorem 1.2 Step 1 — Macroscopic Disc-Average ACF Bound:**
    Integrating Lemma 4.1(c) over `B(z₀, t)` (`0 < t < R`) gives
    `avg_{B(z₀, t)} (w₁² + w₂²) ≥ (g₁ * g₂ * t²) / 4`. -/
theorem lemma_4_1_c_disc_avg_lower {w₁ w₂ : ℂ → ℝ} {z₀ : ℂ} {R t g₁ g₂ : ℝ}
    (hw₁ : IsSubharmonicPhase w₁ z₀ R) (hw₂ : IsSubharmonicPhase w₂ z₀ R)
    (ht0 : 0 < t) (htR : t < R) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂)
    (hmsq : ∀ r, 0 < r → r < R → Real.pi * r ^ 2 * g₁ * g₂ ≤ circleMeanSq w₁ z₀ r + circleMeanSq w₂ z₀ r) :
    g₁ * g₂ * t ^ 2 / 4 ≤ discAvgSq w₁ z₀ t + discAvgSq w₂ z₀ t := by
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hint_w : ∀ (w : ℂ → ℝ), IsSubharmonicPhase w z₀ R →
      IntervalIntegrable (fun ρ => ρ * circleMeanSq w z₀ ρ) volume 0 t := by
    intro w hw
    have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Set.Icc 0 t ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
      rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg h1, Complex.norm_exp_ofReal_mul_I, mul_one]; exact lt_of_le_of_lt h2 htR
    have hint_p : Integrable (fun p : ℝ × ℝ =>
        p.1 * w (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ^ 2)
        ((volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
      rw [Measure.prod_restrict]
      exact ((continuous_fst.continuousOn.mul ((hw.continuousOn.comp (by fun_prop) hmaps).pow 2)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le]
    refine IntegrableOn.congr_fun hint_p.integral_prod_left (fun ρ _ => ?_) measurableSet_Ioc
    unfold circleMeanSq
    rw [intervalIntegral.integral_of_le h2pi_nn, ← MeasureTheory.integral_const_mul]
  have hpt : ∀ ρ ∈ Set.Icc (0 : ℝ) t,
      Real.pi * g₁ * g₂ * ρ ^ 3 ≤ ρ * circleMeanSq w₁ z₀ ρ + ρ * circleMeanSq w₂ z₀ ρ := by
    intro ρ hρ
    rcases eq_or_lt_of_le hρ.1 with rfl | hρ0
    · simp
    · have h1 := hmsq ρ hρ0 (lt_of_le_of_lt hρ.2 htR)
      nlinarith
  have hmono := intervalIntegral.integral_mono_on ht0.le
    ((by fun_prop : Continuous (fun ρ : ℝ => Real.pi * g₁ * g₂ * ρ ^ 3)).intervalIntegrable 0 t)
    ((hint_w w₁ hw₁).add (hint_w w₂ hw₂)) hpt
  rw [intervalIntegral.integral_add (hint_w w₁ hw₁) (hint_w w₂ hw₂),
    intervalIntegral.integral_const_mul] at hmono
  have hint_r3 : (∫ ρ in (0 : ℝ)..t, ρ ^ 3) = t ^ 4 / 4 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => s ^ 4 / 4) (f' := fun s => s ^ 3)
      (fun s _ => by have h1 := (hasDerivAt_pow 4 s).div_const 4; convert h1 using 1; ring)
      ((continuous_pow 3).intervalIntegrable 0 t)
    rw [hftc]; ring
  rw [hint_r3] at hmono
  unfold discAvgSq
  rw [← mul_add, ← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < Real.pi * t ^ 2)]
  nlinarith [Real.pi_pos]

/-- **Theorem 1.2 Step 2 — Physical-Scale Annulus-Average ACF Bound:**
    If `J = I_{w₁}(z₀, s) * I_{w₂}(z₀, s) / s⁴` (`0 < s ≤ T < R`) and `J(r) ≥ J` on `[s, T]`, then
    `avg_{B(z₀, T)} (w₁² + w₂²) ≥ (√J / (2 π)) * T² * (1 - s² / T²)²`. -/
theorem lemma_4_1_c_annulus_avg_lower {w₁ w₂ : ℂ → ℝ} {z₀ : ℂ} {R s T J : ℝ}
    (hw₁ : IsSubharmonicPhase w₁ z₀ R) (hw₂ : IsSubharmonicPhase w₂ z₀ R)
    (hs0 : 0 < s) (hsT : s ≤ T) (hTR : T < R) (hJ0 : 0 ≤ J)
    (hJ_ge : ∀ r, s ≤ r → r ≤ T → J * r ^ 4 ≤ dirichletEnergy w₁ z₀ r * dirichletEnergy w₂ z₀ r) :
    (Real.sqrt J / (2 * Real.pi)) * T ^ 2 * (1 - s ^ 2 / T ^ 2) ^ 2 ≤
      discAvgSq w₁ z₀ T + discAvgSq w₂ z₀ T := by
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hT0 : 0 < T := lt_of_lt_of_le hs0 hsT
  -- Step 1: For every `ρ ∈ [s, T]`, `m₁(ρ) + m₂(ρ) ≥ 2 √J (ρ² - s²)` via integrated flux + AM–GM!
  have hmsq_ρ : ∀ ρ ∈ Set.Icc s T,
      2 * Real.sqrt J * (ρ ^ 2 - s ^ 2) ≤ circleMeanSq w₁ z₀ ρ + circleMeanSq w₂ z₀ ρ := by
    intro ρ hρ
    have hρR : ρ < R := lt_of_le_of_lt hρ.2 hTR
    have hf₁ := lemma_4_1_a_integrated_flux hw₁ hs0 hρ.1 hρR
    have hf₂ := lemma_4_1_a_integrated_flux hw₂ hs0 hρ.1 hρR
    have hm₁_nn : 0 ≤ circleMeanSq w₁ z₀ s := intervalIntegral.integral_nonneg h2pi_nn (fun _ _ => sq_nonneg _)
    have hm₂_nn : 0 ≤ circleMeanSq w₂ z₀ s := intervalIntegral.integral_nonneg h2pi_nn (fun _ _ => sq_nonneg _)
    have hint_w : ∀ (w : ℂ → ℝ), IsSubharmonicPhase w z₀ R →
        IntervalIntegrable (fun r => (2 / r) * dirichletEnergy w z₀ r) volume s ρ := by
      intro w hw
      have hρ0 : 0 < ρ := lt_of_lt_of_le hs0 hρ.1
      have hint_ρ := (hw.reg_tendsto_all hρ0 hρR).2.2.2.2
      have hcont_I : ContinuousOn (fun r => dirichletEnergy w z₀ r) (Set.Icc 0 ρ) := by
        simpa [dirichletEnergy, Set.uIcc_of_le hρ0.le] using
          intervalIntegral.continuousOn_primitive_interval' hint_ρ left_mem_uIcc
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hρ.1]
      refine Integrable.mono'
        (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => (2 / s) * dirichletEnergy w z₀ ρ) (Set.Ioc s ρ) volume)
        ((((continuousOn_const : ContinuousOn (fun _ : ℝ => (2 : ℝ)) (Set.Ioc s ρ)).div continuousOn_id (fun r hr => (lt_trans hs0 hr.1).ne')).aestronglyMeasurable measurableSet_Ioc).mul
          ((hcont_I.mono (show Set.Ioc s ρ ⊆ Set.Icc 0 ρ from fun r hr => ⟨hs0.le.trans hr.1.le, hr.2⟩)).aestronglyMeasurable measurableSet_Ioc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr0 : 0 < r := lt_trans hs0 hr.1
      have hnn := hw.dirichletEnergy_nonneg hr0.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hnn)]
      exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hs0 hr.1.le)
        (hw.dirichletEnergy_mono hr0 hr.2 hρR) hnn (by positivity)
    have hpt : ∀ r ∈ Set.Icc s ρ,
        4 * Real.sqrt J * r ≤ (2 / r) * dirichletEnergy w₁ z₀ r + (2 / r) * dirichletEnergy w₂ z₀ r := by
      intro r hr
      have hr0 : 0 < r := lt_of_lt_of_le hs0 hr.1
      have hprod := hJ_ge r hr.1 (hr.2.trans hρ.2)
      have hI1 := hw₁.dirichletEnergy_nonneg hr0.le
      have hI2 := hw₂.dirichletEnergy_nonneg hr0.le
      have hamgm : 4 * (dirichletEnergy w₁ z₀ r * dirichletEnergy w₂ z₀ r) ≤
          (dirichletEnergy w₁ z₀ r + dirichletEnergy w₂ z₀ r) ^ 2 := by
        nlinarith [sq_nonneg (dirichletEnergy w₁ z₀ r - dirichletEnergy w₂ z₀ r)]
      have hsq : (2 * Real.sqrt J * r ^ 2) ^ 2 ≤ (dirichletEnergy w₁ z₀ r + dirichletEnergy w₂ z₀ r) ^ 2 := by
        have h1 : (2 * Real.sqrt J * r ^ 2) ^ 2 = 4 * (J * r ^ 4) := by
          have hs := Real.sq_sqrt hJ0
          linear_combination 4 * r ^ 4 * hs
        linarith
      have hsum : 2 * Real.sqrt J * r ^ 2 ≤ dirichletEnergy w₁ z₀ r + dirichletEnergy w₂ z₀ r := by
        nlinarith [hI1, hI2, Real.sqrt_nonneg J]
      have hmul := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 2 / r by positivity)
      have hrew1 : (2 / r) * (2 * Real.sqrt J * r ^ 2) = 4 * Real.sqrt J * r := by
        field_simp [hr0.ne']; ring
      have hrew2 : (2 / r) * (dirichletEnergy w₁ z₀ r + dirichletEnergy w₂ z₀ r) =
          (2 / r) * dirichletEnergy w₁ z₀ r + (2 / r) * dirichletEnergy w₂ z₀ r := by ring
      linarith
    have hmono := intervalIntegral.integral_mono_on hρ.1
      ((by fun_prop : Continuous (fun r : ℝ => 4 * Real.sqrt J * r)).intervalIntegrable s ρ)
      ((hint_w w₁ hw₁).add (hint_w w₂ hw₂)) hpt
    rw [intervalIntegral.integral_add (hint_w w₁ hw₁) (hint_w w₂ hw₂),
      intervalIntegral.integral_const_mul] at hmono
    have hint_r : (∫ r in s..ρ, r) = (ρ ^ 2 - s ^ 2) / 2 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => u ^ 2 / 2) (f' := fun u => u)
        (fun u _ => by have h1 := (hasDerivAt_pow 2 u).div_const 2; convert h1 using 1; ring)
        (continuous_id.intervalIntegrable s ρ)
      rw [hftc]; ring
    rw [hint_r] at hmono
    linarith
  -- Step 2: Multiply by `ρ` and integrate over `[s, T] ⊆ [0, T]`!
  have hint_w : ∀ (w : ℂ → ℝ), IsSubharmonicPhase w z₀ R →
      IntervalIntegrable (fun ρ => ρ * circleMeanSq w z₀ ρ) volume 0 T := by
    intro w hw
    have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Set.Icc 0 T ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
      rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg h1, Complex.norm_exp_ofReal_mul_I, mul_one]; exact lt_of_le_of_lt h2 hTR
    have hint_p : Integrable (fun p : ℝ × ℝ =>
        p.1 * w (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ^ 2)
        ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
      rw [Measure.prod_restrict]
      exact ((continuous_fst.continuousOn.mul ((hw.continuousOn.comp (by fun_prop) hmaps).pow 2)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT0.le]
    refine IntegrableOn.congr_fun hint_p.integral_prod_left (fun ρ _ => ?_) measurableSet_Ioc
    unfold circleMeanSq
    rw [intervalIntegral.integral_of_le h2pi_nn, ← MeasureTheory.integral_const_mul]
  have hi_sum := (hint_w w₁ hw₁).add (hint_w w₂ hw₂)
  have hi_0s := hi_sum.mono_set (by
    rw [Set.uIcc_of_le hs0.le, Set.uIcc_of_le hT0.le]; exact fun x hx => ⟨hx.1, hx.2.trans hsT⟩)
  have hi_sT := hi_sum.mono_set (by
    rw [Set.uIcc_of_le hsT, Set.uIcc_of_le hT0.le]; exact fun x hx => ⟨hs0.le.trans hx.1, hx.2⟩)
  have hnn_0s : 0 ≤ ∫ ρ in (0 : ℝ)..s, (ρ * circleMeanSq w₁ z₀ ρ + ρ * circleMeanSq w₂ z₀ ρ) :=
    intervalIntegral.integral_nonneg hs0.le (fun ρ hρ => add_nonneg
      (mul_nonneg hρ.1 (intervalIntegral.integral_nonneg h2pi_nn (fun _ _ => sq_nonneg _)))
      (mul_nonneg hρ.1 (intervalIntegral.integral_nonneg h2pi_nn (fun _ _ => sq_nonneg _))))
  have hmono_sT := intervalIntegral.integral_mono_on hsT
    ((by fun_prop : Continuous (fun ρ : ℝ => 2 * Real.sqrt J * (ρ * (ρ ^ 2 - s ^ 2)))).intervalIntegrable s T)
    hi_sT
    (fun ρ hρ => by
      have h1 := hmsq_ρ ρ hρ
      have hρ0 : 0 ≤ ρ := hs0.le.trans hρ.1
      nlinarith)
  rw [intervalIntegral.integral_const_mul] at hmono_sT
  have hint_poly : (∫ ρ in s..T, ρ * (ρ ^ 2 - s ^ 2)) = (T ^ 2 - s ^ 2) ^ 2 / 4 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => (u ^ 2 - s ^ 2) ^ 2 / 4) (f' := fun u => u * (u ^ 2 - s ^ 2))
      (fun u _ => by
        have h1 := (((hasDerivAt_pow 2 u).sub_const (s ^ 2)).pow 2).div_const 4
        convert h1 using 1; ring)
      ((continuous_id.mul ((continuous_pow 2).sub continuous_const)).intervalIntegrable s T)
    rw [hftc]; ring
  rw [hint_poly] at hmono_sT
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_0s hi_sT
  rw [intervalIntegral.integral_add (hint_w w₁ hw₁) (hint_w w₂ hw₂)] at hsplit
  have htotal : (Real.sqrt J / 2) * (T ^ 2 - s ^ 2) ^ 2 ≤
      (∫ ρ in (0 : ℝ)..T, ρ * circleMeanSq w₁ z₀ ρ) + (∫ ρ in (0 : ℝ)..T, ρ * circleMeanSq w₂ z₀ ρ) := by
    linarith
  unfold discAvgSq
  rw [← mul_add, ← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < Real.pi * T ^ 2)]
  have hrew : (Real.sqrt J / (2 * Real.pi)) * T ^ 2 * (1 - s ^ 2 / T ^ 2) ^ 2 * (Real.pi * T ^ 2) =
      (Real.sqrt J / 2) * (T ^ 2 - s ^ 2) ^ 2 := by
    field_simp [hT0.ne', Real.pi_pos.ne']
  linarith


end DualSmale.Proofs
end
end
