import Mathlib
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.Foundations
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.ExtGreen
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.ExtLimits
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.Grunsky
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.Cauchy
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.RiemannMap
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.Reflection

/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/MixedGrunsky.lean.
This version selects dependencies, reorganizes declarations and updates them for version 4.36.
-/

noncomputable section

namespace DualSmale.Proofs
open DualSmale Polynomial Filter Set MeasureTheory
open scoped Topology BigOperators Classical

set_option maxHeartbeats 1600000 in
private lemma cor_2_2_gr_semicircle_limit
    {P : ℂ[X]} {v : ℂ} (hv : 0 < ‖v‖) {s : ℝ} {z : ℂ} (hz_ne0 : z ≠ 0)
    {loc : ℂ → ℂ} {δ₀ δ₁ : ℝ}
    (hloc_diff : DifferentiableOn ℂ loc (Metric.ball 0 δ₀)) (hloc0 : loc 0 = 0)
    (hloc_inv : ∀ w ∈ Metric.ball (0 : ℂ) δ₀, P.eval (loc w) = w)
    (hloc_away_z : ∀ ⦃x : ℂ⦄, dist x 0 < δ₁ → dist (loc x) (loc 0) < ‖z‖ / 2)
    {η r₀ r_reg r : ℝ} (hη_pos : 0 < η) (hr₀_pos : 0 < r₀)
    (hr_reg_ge : r₀ ≤ r_reg) (hr1 : r_reg < r) (hr2 : r < s * ‖v‖)
    (harg_small : ∀ (r' : ℝ) (u : ℂ), r₀ ≤ r' → r' ≤ s * ‖v‖ → u ∈ Metric.closedBall (0 : ℂ) η →
      (s : ℂ) * v + (r' : ℂ) * ((-v / (‖v‖ : ℂ)) * ((1 - u) / (1 + u))) ∈ Metric.ball (0 : ℂ) (min δ₀ δ₁))
    (hUr_open : IsOpen (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z))
    (hz_Ur : z ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z)
    {φr ψr_in : ℂ → ℂ}
    (hφr_diff : DifferentiableOn ℂ φr (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z))
    (hψr_diff : DifferentiableOn ℂ ψr_in (Metric.ball 0 1))
    (hφr_bij : BijOn φr (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z) (Metric.ball 0 1))
    (hψr_bij : BijOn ψr_in (Metric.ball 0 1) (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z))
    (hleft_in : ∀ w ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z, ψr_in (φr w) = w)
    (hφrz : φr z = 0)
    (hwr_r_Ur : ∀ u ∈ Metric.closedBall (0 : ℂ) η ∩ {u : ℂ | 0 < u.re},
      loc ((s : ℂ) * v + (r : ℂ) * ((-v / (‖v‖ : ℂ)) * ((1 - u) / (1 + u)))) ∈
        connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z) :
    Tendsto (fun t : ℝ => (if 0 < ((t : ℂ)).re then
      -Real.log ‖φr (loc ((s : ℂ) * v + (r : ℂ) * ((-v / (‖v‖ : ℂ)) * ((1 - (t : ℂ)) / (1 + (t : ℂ))))))‖ else 0) / t)
      (𝓝[>] 0)
      (𝓝 ((2 / (Real.pi * η)) *
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          Real.cos θ * (if 0 < (((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re then
            -Real.log ‖φr (loc ((s : ℂ) * v + (r : ℂ) * ((-v / (‖v‖ : ℂ)) *
              ((1 - ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) /
                (1 + ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))))))‖ else 0))) := by
  set ρ : ℝ := ‖v‖
  set ζ₀ : ℂ := -v / (ρ : ℂ)
  have hζ₀_norm : ‖ζ₀‖ = 1 := by
    dsimp [ζ₀]; rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv), div_self (ne_of_gt hv)]
  let M : ℂ → ℂ := fun u => ζ₀ * ((1 - u) / (1 + u))
  have hM_cont (u : ℂ) (hu : 0 ≤ u.re) : ContinuousAt M u := by
    have hden : 1 + u ≠ 0 := by
      intro h0
      have hr := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hr
      linarith
    have hnum_c : ContinuousAt (fun w : ℂ => 1 - w) u := by fun_prop
    have hden_c : ContinuousAt (fun w : ℂ => 1 + w) u := by fun_prop
    exact continuousAt_const.mul (hnum_c.div hden_c hden)
  let wr : ℝ → ℂ → ℂ := fun r' u => loc ((s : ℂ) * v + (r' : ℂ) * M u)
  let Ur : ℝ → Set ℂ := fun r' => connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r'} z
  -- Define `gr_fn u := if 0 < u.re then -Real.log ‖φr (wr r u)‖ else 0` and apply `odd_reflection_radial_deriv_eq_semicircle_integral`!
  let gr_fn : ℂ → ℝ := fun u => if 0 < u.re then -Real.log ‖φr (wr r u)‖ else 0
  have hgr_harm : InnerProductSpace.HarmonicOnNhd gr_fn (Metric.ball 0 η ∩ {u : ℂ | 0 < u.re}) := by
    intro u hu
    have hopen_h : IsOpen (Metric.ball (0 : ℂ) η ∩ {u : ℂ | 0 < u.re}) :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hwr_in : wr r u ∈ Ur r := hwr_r_Ur u ⟨Metric.ball_subset_closedBall hu.1, hu.2⟩
    have hM_an : AnalyticAt ℂ M u := by
      dsimp [M]; refine analyticAt_const.mul ((analyticAt_const.sub analyticAt_id).div
        (analyticAt_const.add analyticAt_id) (by intro h0; have := congr_arg Complex.re h0; simp at this; linarith [show 0 < u.re from hu.2]))
    have harg_b := Metric.ball_subset_ball (min_le_left _ _)
      (harg_small r u (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2) (Metric.ball_subset_closedBall hu.1))
    have harg_an : AnalyticAt ℂ (fun w => (s : ℂ) * v + (r : ℂ) * M w) u :=
      analyticAt_const.add (analyticAt_const.mul hM_an)
    have hwr_an : AnalyticAt ℂ (wr r) u :=
      AnalyticAt.comp (g := loc) (f := fun w => (s : ℂ) * v + (r : ℂ) * M w)
        ((hloc_diff.analyticOnNhd Metric.isOpen_ball) _ harg_b) harg_an
    have hφr_wr_an : AnalyticAt ℂ (fun w => φr (wr r w)) u :=
      ((hφr_diff.analyticOnNhd hUr_open) _ hwr_in).comp hwr_an
    have hφr_ne0 : φr (wr r u) ≠ 0 := by
      intro h0
      have heq := hφr_bij.injOn hwr_in hz_Ur (h0.trans hφrz.symm)
      have hmem := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _)
        (harg_small r u (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2) (Metric.ball_subset_closedBall hu.1)))
      have hnear := hloc_away_z hmem
      rw [dist_eq_norm, hloc0, sub_zero] at hnear
      change ‖wr r u‖ < ‖z‖ / 2 at hnear; rw [heq] at hnear; linarith [norm_pos_iff.mpr hz_ne0]
    have hev : gr_fn =ᶠ[𝓝 u] fun w => -Real.log ‖φr (wr r w)‖ :=
      Filter.eventually_of_mem (hopen_h.mem_nhds hu) (fun w hw => by dsimp [gr_fn]; rw [ite_eq_left (show 0 < w.re from hw.2)])
    exact (InnerProductSpace.harmonicAt_congr_nhds hev).mpr (hφr_wr_an.harmonicAt_log_norm hφr_ne0).neg
  have hgr_cont : ContinuousOn gr_fn (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}) := by
    intro u hu
    by_cases hre : 0 < u.re
    · have hwr_in : wr r u ∈ Ur r := hwr_r_Ur u ⟨hu.1, hre⟩
      have harg_b := Metric.ball_subset_ball (min_le_left _ _)
        (harg_small r u (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2) hu.1)
      have hM_c := hM_cont u hu.2
      have harg_c : ContinuousAt (fun w => (s : ℂ) * v + (r : ℂ) * M w) u :=
        continuousAt_const.add (continuousAt_const.mul hM_c)
      have hwr_c : ContinuousAt (wr r) u :=
        ContinuousAt.comp (g := loc) (f := fun w => (s : ℂ) * v + (r : ℂ) * M w)
          (hloc_diff.differentiableAt (Metric.isOpen_ball.mem_nhds harg_b)).continuousAt harg_c
      have hφr_c : ContinuousAt (fun w => φr (wr r w)) u :=
        (hφr_diff.differentiableAt (hUr_open.mem_nhds hwr_in)).continuousAt.comp hwr_c
      have hφr_ne0 : φr (wr r u) ≠ 0 := by
        intro h0
        have heq := hφr_bij.injOn hwr_in hz_Ur (h0.trans hφrz.symm)
        have hmem := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _)
          (harg_small r u (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2) hu.1))
        have hnear := hloc_away_z hmem
        rw [dist_eq_norm, hloc0, sub_zero] at hnear
        change ‖wr r u‖ < ‖z‖ / 2 at hnear; rw [heq] at hnear; linarith [norm_pos_iff.mpr hz_ne0]
      have hhalf_open : IsOpen {w : ℂ | 0 < w.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have hhalf_mem : u ∈ {w : ℂ | 0 < w.re} := hre
      have hev : gr_fn =ᶠ[𝓝 u] fun w => -Real.log ‖φr (wr r w)‖ :=
        Filter.eventually_of_mem (hhalf_open.mem_nhds hhalf_mem)
          (fun w hw => by dsimp [gr_fn]; rw [ite_eq_left (show 0 < w.re from hw)])
      exact ((hφr_c.norm.log (norm_ne_zero_iff.mpr hφr_ne0)).neg.congr hev.symm).continuousWithinAt
    · have hgu0 : gr_fn u = 0 := by dsimp [gr_fn]; rw [ite_eq_right hre]
      rw [ContinuousWithinAt, hgu0, Metric.tendsto_nhds]
      intro ε hε
      set R₁ : ℝ := Real.exp (-ε / 2)
      have hR₁_lt1 : R₁ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hR₁_pos : 0 < R₁ := Real.exp_pos _
      have hK_comp : IsCompact (ψr_in '' Metric.closedBall 0 R₁) :=
        (isCompact_closedBall (0 : ℂ) R₁).image_of_continuousOn
          (hψr_diff.continuousOn.mono (Metric.closedBall_subset_ball hR₁_lt1))
      have hK_sub : ψr_in '' Metric.closedBall 0 R₁ ⊆ Ur r := by
        rintro _ ⟨w, hw, rfl⟩; exact hψr_bij.mapsTo (Metric.closedBall_subset_ball hR₁_lt1 hw)
      have harg_b := Metric.ball_subset_ball (min_le_left _ _)
        (harg_small r u (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2) hu.1)
      have hwr_u_notin : wr r u ∉ Ur r := by
        intro hmem
        have hlt : ‖P.eval (wr r u) - (s : ℂ) * v‖ < r := connectedComponentIn_subset _ z hmem
        dsimp [wr] at hlt; rw [hloc_inv _ harg_b, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt (lt_trans hr₀_pos (lt_of_le_of_lt hr_reg_ge hr1)))] at hlt
        have hu_re0 : u.re = 0 := le_antisymm (not_lt.mp hre) hu.2
        have hMu1 : ‖M u‖ = 1 := by
          dsimp [M]; rw [norm_mul, hζ₀_norm, one_mul, norm_div]
          have hsq : ‖1 - u‖ ^ 2 = ‖1 + u‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply, hu_re0]
          have hne : ‖1 + u‖ ≠ 0 := norm_ne_zero_iff.mpr (by intro h0; have := congr_arg Complex.re h0; simp [hu_re0] at this)
          have heq : ‖1 - u‖ = ‖1 + u‖ := by nlinarith [norm_nonneg (1 - u), norm_nonneg (1 + u)]
          rw [heq, div_self hne]
        rw [hMu1, mul_one] at hlt; exact lt_irrefl _ hlt
      have hM_c := hM_cont u hu.2
      have harg_c : ContinuousAt (fun w => (s : ℂ) * v + (r : ℂ) * M w) u :=
        continuousAt_const.add (continuousAt_const.mul hM_c)
      have hwr_c : ContinuousAt (wr r) u :=
        ContinuousAt.comp (g := loc) (f := fun w => (s : ℂ) * v + (r : ℂ) * M w)
          (hloc_diff.differentiableAt (Metric.isOpen_ball.mem_nhds harg_b)).continuousAt harg_c
      have hev_out : ∀ᶠ w in 𝓝 u, wr r w ∉ ψr_in '' Metric.closedBall 0 R₁ :=
        hwr_c.eventually (hK_comp.isClosed.isOpen_compl.mem_nhds (fun h => hwr_u_notin (hK_sub h)))
      filter_upwards [nhdsWithin_le_nhds hev_out, self_mem_nhdsWithin] with w hw_out hw_set
      rw [Real.dist_eq, sub_zero]
      by_cases hw_re : 0 < w.re
      · dsimp [gr_fn]; rw [ite_eq_left hw_re]
        have hwr_in : wr r w ∈ Ur r := hwr_r_Ur w ⟨hw_set.1, hw_re⟩
        have hnorm_lt1 : ‖φr (wr r w)‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hφr_bij.mapsTo hwr_in
        have hnorm_gt : R₁ < ‖φr (wr r w)‖ := by
          by_contra hle; push Not at hle
          exact hw_out ⟨φr (wr r w), by simpa [Metric.mem_closedBall, dist_zero_right] using hle, hleft_in _ hwr_in⟩
        have hlog_neg : Real.log ‖φr (wr r w)‖ < 0 := Real.log_neg (lt_trans hR₁_pos hnorm_gt) hnorm_lt1
        have hlog_gt : -ε / 2 < Real.log ‖φr (wr r w)‖ := by
          rw [← Real.log_exp (-ε / 2)]; exact Real.log_lt_log hR₁_pos hnorm_gt
        rw [abs_of_pos (by linarith)]; linarith
      · dsimp [gr_fn]; rw [ite_eq_right hw_re, abs_zero]; exact hε
  have hgr_zero : ∀ y : ℝ, |y| ≤ η → gr_fn ((y : ℂ) * Complex.I) = 0 := fun y _ => by
    dsimp [gr_fn]; rw [ite_eq_right (by simp)]
  have hgr_slope := odd_reflection_radial_deriv_eq_semicircle_integral hη_pos hgr_harm hgr_cont hgr_zero
  exact hgr_slope

set_option maxHeartbeats 1600000 in
lemma cor_2_2_regular_level_bound
    {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {v : ℂ} (hv : 0 < ‖v‖) {s : ℝ} (hs_pos : 0 < s)
    {Us : Set ℂ} {z : ℂ} (hz_ne0 : z ≠ 0)
    {loc : ℂ → ℂ} {δ₀ δ₁ : ℝ} (_hδ₀ : 0 < δ₀)
    (hloc_diff : DifferentiableOn ℂ loc (Metric.ball 0 δ₀)) (hloc0 : loc 0 = 0)
    (hloc_inv : ∀ w ∈ Metric.ball (0 : ℂ) δ₀, P.eval (loc w) = w)
    (hloc_away_z : ∀ ⦃x : ℂ⦄, dist x 0 < δ₁ → dist (loc x) (loc 0) < ‖z‖ / 2)
    {r_z η r₀ r_reg r : ℝ}
    (hr_z_pos : 0 < r_z)
    (hr_z_gap : s * ‖v‖ - r_z < min δ₀ δ₁)
    (hz_in_Ur : ∀ r' : ℝ, r_z < r' → r' < s * ‖v‖ →
      z ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r'}
        (loc (((s * ‖v‖ - r' + (r' - r_z) / 2 : ℝ) / ‖v‖ : ℂ) * v)))
    (hη_pos : 0 < η) (hη_lt : η ≤ 1 / 4)
    (hr₀_pos : 0 < r₀) (_hr₀_lt : r₀ < s * ‖v‖)
    (harg_small : ∀ (r' : ℝ) (u : ℂ), r₀ ≤ r' → r' ≤ s * ‖v‖ → u ∈ Metric.closedBall (0 : ℂ) η →
      (s : ℂ) * v + (r' : ℂ) * ((-v / (‖v‖ : ℂ)) * ((1 - u) / (1 + u))) ∈ Metric.ball (0 : ℂ) (min δ₀ δ₁))
    (hr_z_le_r₀ : r_z ≤ r₀)
    {φs : ℂ → ℂ} (hφs_norm_lt1 : ∀ w ∈ Us, ‖φs w‖ < 1)
    (hφs_diff : DifferentiableOn ℂ φs Us) (hφs_z : φs z = 0)
    (hr_reg_ge : r₀ ≤ r_reg) (hr1 : r_reg < r) (hr2 : r < s * ‖v‖)
    (hreg_all : ∀ r' : ℝ, r_reg < r' → r' < s * ‖v‖ → ∀ c : ℂ, P.derivative.eval c = 0 → ‖P.eval c - (s : ℂ) * v‖ ≠ r')
    (hUr_open : IsOpen (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z))
    (_hUr_conn : IsConnected (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z))
    (hUr_sub_Us : connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z ⊆ Us)
    (hz_Ur : z ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z)
    (hUr_front : ∀ b ∈ frontier (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z), ‖P.eval b - (s : ℂ) * v‖ = r)
    (hUr_nh : HasNoHoles (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z)) :
    ∃ (φr ψr_in : ℂ → ℂ),
      DifferentiableOn ℂ φr (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z) ∧
      DifferentiableOn ℂ ψr_in (Metric.ball 0 1) ∧
      BijOn φr (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z) (Metric.ball 0 1) ∧
      BijOn ψr_in (Metric.ball 0 1) (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z) ∧
      (∀ w ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z, ψr_in (φr w) = w) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, φr (ψr_in w) = w) ∧
      φr z = 0 ∧ 0 < (deriv φr z).re ∧ (deriv φr z).im = 0 ∧
      (∀ w ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z, ‖φs w‖ ≤ ‖φr w‖) ∧
      (2 / (Real.pi * η) *
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          Real.cos θ * (-Real.log ‖φr (loc ((s : ℂ) * v + (r : ℂ) *
            ((-v / (‖v‖ : ℂ)) * ((1 - ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) /
              (1 + ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))))))‖)) / (2 * (d : ℝ)) ≤
        (r / (‖P.derivative.eval (loc ((s : ℂ) * v + (r : ℂ) * ((-v / (‖v‖ : ℂ)) * ((1 - 0) / (1 + 0)))))‖ *
          ‖loc ((s : ℂ) * v + (r : ℂ) * ((-v / (‖v‖ : ℂ)) * ((1 - 0) / (1 + 0)))) - z‖)) ^ 2 := by
  set ρ : ℝ := ‖v‖
  have hsρ_pos : 0 < s * ρ := mul_pos hs_pos hv
  set ζ₀ : ℂ := -v / (ρ : ℂ)
  have hζ₀_norm : ‖ζ₀‖ = 1 := by
    dsimp [ζ₀]; rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv), div_self (ne_of_gt hv)]
  have hζ₀_mul_ρ : (ρ : ℂ) * ζ₀ = -v := by
    dsimp [ζ₀]; field_simp [show (ρ : ℂ) ≠ 0 by exact_mod_cast ne_of_gt hv]
  let M : ℂ → ℂ := fun u => ζ₀ * ((1 - u) / (1 + u))
  have hM_norm_lt1 : ∀ u : ℂ, 0 < u.re → ‖M u‖ < 1 := by
    intro u hu; dsimp [M]; rw [norm_mul, hζ₀_norm, one_mul, norm_div]
    have hden_pos : 0 < ‖1 + u‖ := norm_pos_iff.mpr (by
      intro h0; have := congr_arg Complex.re h0; simp at this; linarith)
    rw [div_lt_one hden_pos]
    have hsq : ‖1 - u‖ ^ 2 < ‖1 + u‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im]; nlinarith
    nlinarith [norm_nonneg (1 - u), norm_nonneg (1 + u)]
  have hM0 : M 0 = ζ₀ := by simp [M]
  have hsv_add : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * ζ₀ = 0 := by
    push_cast; rw [mul_assoc, hζ₀_mul_ρ]; ring
  let wr : ℝ → ℂ → ℂ := fun r' u => loc ((s : ℂ) * v + (r' : ℂ) * M u)
  let Ur : ℝ → Set ℂ := fun r' => connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r'} z
  have hUr_proper : Ur r ≠ Set.univ := by
    intro huniv
    have h0_mem : (0 : ℂ) ∈ Ur r := by rw [huniv]; trivial
    have h0_lt : ‖P.eval 0 - (s : ℂ) * v‖ < r := connectedComponentIn_subset _ z h0_mem
    rw [hP.2.1, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at h0_lt
    linarith
  obtain ⟨φr, ψr_in, hφr_diff, hψr_diff, hφr_bij, hψr_bij, hleft_in, hright_in, hφrz, hφr're, hφr'im⟩ :=
    riemann_mapping_of_hasSqrt (isAnalyticallySimplyConnected_of_hasNoHoles hUr_nh) hUr_proper hz_Ur
  -- Domain monotonicity `‖φs w‖ ≤ ‖φr w‖` on `Ur r` by Schwarz lemma on `φs ∘ ψr_in : 𝔻 → 𝔻`!
  have hdom_mono : ∀ w ∈ Ur r, ‖φs w‖ ≤ ‖φr w‖ := by
    intro w hw
    have hcomp_diff : DifferentiableOn ℂ (fun u => φs (ψr_in u)) (Metric.ball 0 1) :=
      hφs_diff.comp hψr_diff (fun u hu => hUr_sub_Us (hψr_bij.mapsTo hu))
    have hcomp_maps : MapsTo (fun u => φs (ψr_in u)) (Metric.ball 0 1) (Metric.closedBall 0 1) :=
      fun u hu => Metric.ball_subset_closedBall (by
        rw [Metric.mem_ball, dist_zero_right]; exact hφs_norm_lt1 _ (hUr_sub_Us (hψr_bij.mapsTo hu)))
    have hcomp0 : φs (ψr_in 0) = 0 := by
      calc φs (ψr_in 0) = φs (ψr_in (φr z)) := by rw [hφrz]
        _ = φs z := by rw [hleft_in z hz_Ur]
        _ = 0 := hφs_z
    have hsch := Complex.norm_le_norm_of_mapsTo_ball hcomp_diff hcomp_maps hcomp0
      (by simpa [Metric.mem_ball, dist_zero_right] using hφr_bij.mapsTo hw)
    simpa [hleft_in w hw] using hsch
  set Ωstar : Set ℂ := (closure (Ur r))ᶜ
  obtain ⟨g_ext, hg_diff, hg_inj, hg0, hψ_ext_bij⟩ :=
    cor_2_2_exterior_riemann_map hd hP hv hs_pos hr1 hr2 hreg_all hUr_open hz_Ur hUr_front
      hψr_diff hφr_bij hψr_bij hleft_in hright_in hφrz
  -- Now apply `mixed_grunsky_inequality` to `φ = ψr_in : 𝔻 → Ur r` (`φ 0 = z`) and `g = g_ext : 𝔻 → Er`!
  -- Evaluate at `a_t = wr r t ∈ Ur r` and `a'_t = wr r (-t) ∈ Ωstar` as `t ↓ 0`!
  have hwr_r_Ur : ∀ u ∈ Metric.closedBall (0 : ℂ) η ∩ {u : ℂ | 0 < u.re}, wr r u ∈ Ur r :=
    cor_2_2_wr_r_in_Ur hv hs_pos hloc_diff hloc_inv hr_z_pos hr_z_gap hz_in_Ur hη_pos hη_lt hr₀_pos
      hr_z_le_r₀ hr_reg_ge hr1 hr2 harg_small
  let gr_fn : ℂ → ℝ := fun u => if 0 < u.re then -Real.log ‖φr (wr r u)‖ else 0
  have hgr_slope : Tendsto (fun t : ℝ => gr_fn (t : ℂ) / t) (𝓝[>] 0)
      (𝓝 ((2 / (Real.pi * η)) *
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          Real.cos θ * gr_fn ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) :=
    cor_2_2_gr_semicircle_limit hv hz_ne0 hloc_diff hloc0 hloc_inv hloc_away_z hη_pos hr₀_pos
      hr_reg_ge hr1 hr2 harg_small hUr_open hz_Ur hφr_diff hψr_diff hφr_bij hψr_bij hleft_in hφrz hwr_r_Ur
  -- Now plug `z_t = φr (wr r t)` and `v_t = ψ_ext⁻¹ (wr r (-t))` into `mixed_grunsky_inequality` and take `t ↓ 0`!
  have hmg := mixed_grunsky_inequality (Ω := Ur r) (Ωstar := Ωstar)
    (Set.disjoint_left.mpr (fun w hw1 hw2 => hw2 (subset_closure hw1)))
    hψr_diff hψr_bij.injOn hψr_bij.mapsTo (by calc ψr_in 0 = ψr_in (φr z) := by rw [hφrz]
                                                _ = z := hleft_in z hz_Ur)
    hg_diff hg_inj hg0
    (fun w hw hw0 => hψ_ext_bij.mapsTo ⟨hw, hw0⟩)
  have hpsi_ext_inv := differentiableOn_invFunOn_of_bijOn (Metric.isOpen_ball.sdiff isClosed_singleton)
    isClosed_closure.isOpen_compl (by
      intro w hw
      have hgw_ne : g_ext w ≠ 0 := fun h0 => hw.2 (hg_inj hw.1 (Metric.mem_ball_self zero_lt_one) (h0.trans hg0.symm))
      exact ((differentiableAt_const z).add ((hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw.1)).inv hgw_ne)).differentiableWithinAt)
    hψ_ext_bij
  set ψe_inv := Function.invFunOn (fun w => z + (g_ext w)⁻¹) (Metric.ball 0 1 \ {0})
  have h_ineq_t : ∀ᶠ t : ℝ in 𝓝[>] 0,
      Real.sqrt (((1 - Real.exp (-2 * gr_fn (t : ℂ))) / (2 * t)) *
        ((1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ)))) / (2 * t))) / 2 ≤
      (‖wr r (-(t : ℂ)) - wr r (t : ℂ)‖ / (4 * t)) / ‖wr r (-(t : ℂ)) - z‖ := by
    filter_upwards [Ioo_mem_nhdsGT hη_pos] with t ht
    have ht_in : wr r (t : ℂ) ∈ Ur r :=
      hwr_r_Ur (t : ℂ) ⟨by rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt ht.1)]; exact le_of_lt ht.2, by simpa using ht.1⟩
    have harg_neg := Metric.ball_subset_ball (min_le_left _ _)
      (harg_small r (-(t : ℂ)) (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2)
        (by rw [Metric.mem_closedBall, dist_zero_right, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt ht.1)]; exact le_of_lt ht.2))
    have hP_neg : ‖P.eval (wr r (-(t : ℂ))) - (s : ℂ) * v‖ = r * ((1 + t) / (1 - t)) := by
      dsimp [wr]; rw [hloc_inv _ harg_neg, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt (lt_trans hr₀_pos (lt_of_le_of_lt hr_reg_ge hr1)))]
      congr 1
      rw [norm_mul, hζ₀_norm, one_mul, norm_div]
      have h1 : 1 - -(t : ℂ) = (((1 + t : ℝ)) : ℂ) := by push_cast; ring
      have h2 : 1 + -(t : ℂ) = (((1 - t : ℝ)) : ℂ) := by push_cast; ring
      rw [h1, h2, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [ht.1]), Real.norm_of_nonneg (by linarith [ht.2, hη_lt])]
    have ht_out : wr r (-(t : ℂ)) ∈ Ωstar := by
      intro hcl
      have hle : ‖P.eval (wr r (-(t : ℂ))) - (s : ℂ) * v‖ ≤ r :=
        closure_minimal (fun w hw => le_of_lt (show ‖P.eval w - (s : ℂ) * v‖ < r from connectedComponentIn_subset _ z hw))
          (isClosed_le (continuous_norm.comp (P.continuous.sub continuous_const)) continuous_const) hcl
      rw [hP_neg] at hle
      have hgt1 : 1 < (1 + t) / (1 - t) := (one_lt_div (by linarith [ht.2, hη_lt])).mpr (by linarith [ht.1])
      nlinarith [lt_trans hr₀_pos (lt_of_le_of_lt hr_reg_ge hr1)]
    set zt := φr (wr r (t : ℂ))
    set vt := ψe_inv (wr r (-(t : ℂ)))
    have hzt_mem : zt ∈ Metric.ball (0 : ℂ) 1 := hφr_bij.mapsTo ht_in
    have hvt_mem : vt ∈ Metric.ball (0 : ℂ) 1 \ {0} := hpsi_ext_inv.2.2.2 _ ht_out
    have hmg_t := hmg zt hzt_mem vt hvt_mem.1 hvt_mem.2
    dsimp only [zt, vt] at hmg_t
    rw [hleft_in _ ht_in, hpsi_ext_inv.2.2.1 _ ht_out] at hmg_t
    have hzt_sq : 1 - ‖zt‖ ^ 2 = 1 - Real.exp (-2 * gr_fn (t : ℂ)) := by
      have hzt_ne : zt ≠ 0 := by
        intro h0
        have heq := hφr_bij.injOn ht_in hz_Ur (h0.trans hφrz.symm)
        have hmem := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _)
          (harg_small r (t : ℂ) (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2)
            (by rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt ht.1)]; exact le_of_lt ht.2)))
        have hnear := hloc_away_z hmem
        rw [dist_eq_norm, hloc0, sub_zero] at hnear
        change ‖wr r (t : ℂ)‖ < ‖z‖ / 2 at hnear; rw [heq] at hnear; linarith [norm_pos_iff.mpr hz_ne0]
      dsimp [gr_fn]; rw [ite_eq_left (by simpa using ht.1)]
      have h1 : -2 * -Real.log ‖zt‖ = Real.log (‖zt‖ ^ 2) := by rw [Real.log_pow]; push_cast; ring
      rw [h1, Real.exp_log (sq_pos_of_pos (norm_pos_iff.mpr hzt_ne))]
    have hvt_bound : 1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ))) ≤ 1 - ‖vt‖ ^ 2 := by
      have hext := exterior_green_radial_lower hd hP.1 (lt_trans hr₀_pos (lt_of_le_of_lt hr_reg_ge hr1))
        (connectedComponentIn_subset _ z) hUr_front hg_diff hg_inj hg0 hψ_ext_bij
        vt hvt_mem.1 hvt_mem.2
      rw [hpsi_ext_inv.2.2.1 _ ht_out, hP_neg,
        mul_div_cancel_left₀ _ (ne_of_gt (lt_trans hr₀_pos (lt_of_le_of_lt hr_reg_ge hr1)))] at hext
      have hpos_q : 0 < (1 + t) / (1 - t) := div_pos (by linarith [ht.1]) (by linarith [ht.2, hη_lt])
      have hvt_le : ‖vt‖ ^ 2 ≤ ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ))) := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hpow : ‖vt‖ ^ d ≤ ((1 + t) / (1 - t))⁻¹ := by
          rw [inv_eq_one_div]; exact (le_div_iff₀ hpos_q).mpr hext
        have h1 := Real.rpow_le_rpow (pow_nonneg (norm_nonneg vt) d) hpow (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hd_pos))
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg vt),
          show ((d : ℝ) * (2 / (d : ℝ))) = 2 by field_simp [ne_of_gt hd_pos], Real.rpow_two,
          Real.inv_rpow (le_of_lt hpos_q), ← Real.rpow_neg (le_of_lt hpos_q)] at h1
        exact h1
      linarith
    have hprod_lb : Real.sqrt ((1 - Real.exp (-2 * gr_fn (t : ℂ))) * (1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ))))) ≤
        Real.sqrt ((1 - ‖zt‖ ^ 2) * (1 - ‖vt‖ ^ 2)) := by
      rw [hzt_sq]
      refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hvt_bound ?_)
      have h1 : ‖zt‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hzt_mem
      rw [← hzt_sq]; nlinarith [norm_nonneg zt]
    have hle := le_trans hprod_lb hmg_t
    have ht1 : 0 < t := ht.1
    have hdiv := div_le_div_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ 4 * t)
    have hlhs_eq :
        Real.sqrt ((1 - Real.exp (-2 * gr_fn (t : ℂ))) * (1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ))))) / (4 * t) =
        Real.sqrt (((1 - Real.exp (-2 * gr_fn (t : ℂ))) / (2 * t)) *
          ((1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ)))) / (2 * t))) / 2 := by
      have hpos_2t : 0 < 2 * t := by positivity
      have hprod_nn : 0 ≤ (1 - Real.exp (-2 * gr_fn (t : ℂ))) * (1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ)))) := by
        have h1 : ‖zt‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hzt_mem
        have ha : 0 ≤ 1 - Real.exp (-2 * gr_fn (t : ℂ)) := by rw [← hzt_sq]; nlinarith [norm_nonneg zt]
        have hb : 0 ≤ 1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ))) := by
          have hq : 1 ≤ (1 + t) / (1 - t) := (one_le_div (by linarith [ht.2, hη_lt])).mpr (by linarith [ht.1])
          have := Real.rpow_le_one_of_one_le_of_nonpos hq (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ 2 / (d : ℝ)))
          linarith
        exact mul_nonneg ha hb
      rw [show 4 * t = (2 * t) * 2 by ring, ← div_div]
      congr 1
      calc
        Real.sqrt ((1 - Real.exp (-2 * gr_fn (t : ℂ))) * (1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ))))) / (2 * t)
            = Real.sqrt ((1 - Real.exp (-2 * gr_fn (t : ℂ))) * (1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ))))) / Real.sqrt ((2 * t) ^ 2) := by
              rw [Real.sqrt_sq (le_of_lt hpos_2t)]
        _ = Real.sqrt (((1 - Real.exp (-2 * gr_fn (t : ℂ))) * (1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ))))) / (2 * t) ^ 2) :=
              (Real.sqrt_div hprod_nn ((2 * t) ^ 2)).symm
        _ = Real.sqrt (((1 - Real.exp (-2 * gr_fn (t : ℂ))) / (2 * t)) *
              ((1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ)))) / (2 * t))) := by congr 1; ring
    rw [hlhs_eq] at hdiv
    refine le_trans hdiv (le_of_eq ?_); ring
  -- Evaluate both sides of `h_ineq_t` as `t ↓ 0`!
  set L_semi : ℝ := (2 / (Real.pi * η)) *
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      Real.cos θ * gr_fn ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hlim_int_fac : Tendsto (fun t : ℝ => (1 - Real.exp (-2 * gr_fn (t : ℂ))) / (2 * t)) (𝓝[>] 0) (𝓝 L_semi) := by
    have hgr0_lim : Tendsto (fun t : ℝ => gr_fn (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have h1 := hgr_slope.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
      simpa using h1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin (fun t ht => by
        dsimp only [id]; rw [div_mul_cancel₀ _ (ne_of_gt ht)]))
    have hexp_slope : Tendsto (fun y : ℝ => if y = 0 then 1 else (1 - Real.exp (-2 * y)) / (2 * y)) (𝓝 0) (𝓝 1) := by
      have hd : HasDerivAt (fun y : ℝ => 1 - Real.exp (-2 * y)) 2 0 := by
        have h1 : HasDerivAt (fun y : ℝ => (-2 : ℝ) * y) (-2) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
        have h2 := h1.exp.const_sub 1
        simpa using h2
      have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hd |>.div_const 2
      rw [Metric.tendsto_nhds] at h1 ⊢
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp (h1 ε hε))
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) (fun y hy => ?_)
      split_ifs with hy0
      · simpa using hε
      · have := hball y hy hy0
        simp only [smul_eq_mul, zero_add, mul_zero, Real.exp_zero, sub_self, sub_zero] at this
        have h22 : (2 : ℝ) / 2 = 1 := by norm_num
        rw [h22] at this
        convert this using 2; field_simp [hy0]
    have hcomb := (hexp_slope.comp hgr0_lim).mul hgr_slope
    simpa [one_mul] using hcomb.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Function.comp_apply]
      split_ifs with h0
      · rw [h0]; simp
      · field_simp [ne_of_gt (show 0 < t from ht), h0])
  have hlim_ext_fac : Tendsto (fun t : ℝ => (1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ)))) / (2 * t))
      (𝓝[>] 0) (𝓝 (2 / (d : ℝ))) := by
    have hd : HasDerivAt (fun t : ℝ => 1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ)))) (4 / (d : ℝ)) 0 := by
      have hq : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t)) 2 0 := by
        have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
        have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub 1
        have h3 := h1.div h2 (by norm_num)
        convert h3 using 1; norm_num
      have hev_rp : (fun t : ℝ => ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ)))) =ᶠ[𝓝 (0 : ℝ)]
          fun t => Real.exp (Real.log ((1 + t) / (1 - t)) * (-(2 / (d : ℝ)))) := by
        filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t ht
        exact Real.rpow_def_of_pos (div_pos (by linarith [ht.1]) (by linarith [ht.2])) _
      have hlog_d : HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t)) * (-(2 / (d : ℝ)))) (2 * (-(2 / (d : ℝ)))) 0 := by
        have hlog1 : HasDerivAt Real.log (1 : ℝ)⁻¹ ((1 + (0 : ℝ)) / (1 - 0)) := by
          simpa using Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)
        have h1 := (hlog1.comp (0 : ℝ) hq).mul_const (-(2 / (d : ℝ)))
        simpa using h1
      have hrp : HasDerivAt (fun t : ℝ => ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ)))) (-(4 / (d : ℝ))) 0 := by
        have h2 := hlog_d.exp.congr_of_eventuallyEq hev_rp
        convert h2 using 1; simp; ring
      have hsub := hrp.const_sub 1
      convert hsub using 1; ring
    have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hd |>.div_const 2
    have hval : 4 / (d : ℝ) / 2 = 2 / (d : ℝ) := by ring
    rw [hval] at h1
    refine (h1.mono_left (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun _ ht => ne_of_gt ht))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [smul_eq_mul, add_zero, zero_add, sub_zero, div_one, Real.one_rpow, sub_self]
    field_simp [ne_of_gt (show 0 < t from ht)]
  have hlhs_lim := (((Real.continuous_sqrt.tendsto _).comp (hlim_int_fac.mul hlim_ext_fac)).div_const 2)
  have harg0_ball : (s : ℂ) * v + (r : ℂ) * M 0 ∈ Metric.ball (0 : ℂ) δ₀ :=
    Metric.ball_subset_ball (min_le_left _ _)
      (harg_small r 0 (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2) (Metric.mem_closedBall_self (le_of_lt hη_pos)))
  have hwr_deriv0 : HasDerivAt (fun t : ℝ => wr r (t : ℂ)) (deriv loc ((s : ℂ) * v + (r : ℂ) * ζ₀) * (-(2 * (r : ℂ)) * ζ₀)) 0 := by
    have hM_d : HasDerivAt (fun t : ℝ => M (t : ℂ)) (-2 * ζ₀) 0 := by
      dsimp [M]
      have h1 : HasDerivAt (fun t : ℝ => (1 : ℂ) - (t : ℂ)) (-1) 0 := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_sub 1
      have h2 : HasDerivAt (fun t : ℝ => (1 : ℂ) + (t : ℂ)) 1 0 := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_add 1
      have hq := (h1.div h2 (by simp)).const_mul ζ₀
      convert hq using 1; simp; ring
    have harg_d : HasDerivAt (fun t : ℝ => (s : ℂ) * v + (r : ℂ) * M (t : ℂ)) (-(2 * (r : ℂ)) * ζ₀) (0 : ℝ) := by
      have h1 := (hM_d.const_mul (r : ℂ)).const_add ((s : ℂ) * v)
      convert h1 using 1; ring
    have hloc_fd : HasFDerivAt loc (deriv loc ((s : ℂ) * v + (r : ℂ) * M 0) • (1 : ℂ →L[ℝ] ℂ))
        ((s : ℂ) * v + (r : ℂ) * M ((0 : ℝ) : ℂ)) := by
      simpa using (hloc_diff.differentiableAt (Metric.isOpen_ball.mem_nhds harg0_ball)).hasDerivAt.complexToReal_fderiv
    have hc := hloc_fd.comp_hasDerivAt (0 : ℝ) harg_d
    simpa [Function.comp_def, wr, hM0, smul_apply, one_apply_eq_self, smul_eq_mul] using hc
  have harg0_ball' : (s : ℂ) * v + (r : ℂ) * ζ₀ ∈ Metric.ball (0 : ℂ) δ₀ := by rwa [hM0] at harg0_ball
  have hwr0_eq : wr r 0 = loc ((s : ℂ) * v + (r : ℂ) * ζ₀) := by dsimp [wr]; rw [hM0]
  have hP'_wr0_mul : P.derivative.eval (wr r 0) * deriv loc ((s : ℂ) * v + (r : ℂ) * ζ₀) = 1 := by
    have h1 : HasDerivAt (fun w => P.eval (loc w))
        (P.derivative.eval (wr r 0) * deriv loc ((s : ℂ) * v + (r : ℂ) * ζ₀)) ((s : ℂ) * v + (r : ℂ) * ζ₀) := by
      have hP_at : HasDerivAt (fun y => P.eval y) (P.derivative.eval (wr r 0)) (loc ((s : ℂ) * v + (r : ℂ) * ζ₀)) := by
        rw [← hwr0_eq]; exact P.hasDerivAt (wr r 0)
      exact hP_at.comp ((s : ℂ) * v + (r : ℂ) * ζ₀)
        (hloc_diff.differentiableAt (Metric.isOpen_ball.mem_nhds harg0_ball')).hasDerivAt
    have h2 : HasDerivAt (fun w => P.eval (loc w)) 1 ((s : ℂ) * v + (r : ℂ) * ζ₀) :=
      (hasDerivAt_id _).congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds harg0_ball') hloc_inv)
    exact h1.unique h2
  have hP'_wr0_ne : P.derivative.eval (wr r 0) ≠ 0 := left_ne_zero_of_mul_eq_one hP'_wr0_mul
  have hderiv_loc_norm : ‖deriv loc ((s : ℂ) * v + (r : ℂ) * ζ₀)‖ = ‖P.derivative.eval (wr r 0)‖⁻¹ := by
    have h := congr_arg norm hP'_wr0_mul
    rw [norm_mul, norm_one] at h
    exact eq_inv_of_mul_eq_one_right h
  have hneg_d : HasDerivAt (fun t : ℝ => wr r (-(t : ℂ)))
      (-(deriv loc ((s : ℂ) * v + (r : ℂ) * ζ₀) * (-(2 * (r : ℂ)) * ζ₀))) (0 : ℝ) := by
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).neg
    have hwr0' : HasDerivAt (fun t : ℝ => wr r (t : ℂ))
        (deriv loc ((s : ℂ) * v + (r : ℂ) * ζ₀) * (-(2 * (r : ℂ)) * ζ₀)) (-(0 : ℝ)) := by
      simpa using hwr_deriv0
    have h2 := HasDerivAt.scomp (0 : ℝ) hwr0' h1
    simp only [Function.comp_def, Complex.ofReal_neg] at h2
    convert h2 using 1; simp
  have hwr_diff_slope : Tendsto (fun t : ℝ => ‖wr r (-(t : ℂ)) - wr r (t : ℂ)‖ / (4 * t))
      (𝓝[>] 0) (𝓝 (r / ‖P.derivative.eval (wr r 0)‖)) := by
    have hsub_d := hneg_d.sub hwr_deriv0
    have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hsub_d).mono_left (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun _ ht => ne_of_gt ht))
    have hnorm := ((continuous_norm.tendsto _).comp hsl).div_const 4
    have hval : ‖-(deriv loc ((s : ℂ) * v + (r : ℂ) * ζ₀) * (-(2 * (r : ℂ)) * ζ₀)) -
        deriv loc ((s : ℂ) * v + (r : ℂ) * ζ₀) * (-(2 * (r : ℂ)) * ζ₀)‖ / 4 =
        r / ‖P.derivative.eval (wr r 0)‖ := by
      have h1 : -(deriv loc ((s : ℂ) * v + (r : ℂ) * ζ₀) * (-(2 * (r : ℂ)) * ζ₀)) -
          deriv loc ((s : ℂ) * v + (r : ℂ) * ζ₀) * (-(2 * (r : ℂ)) * ζ₀) =
          4 * (r : ℂ) * ζ₀ * deriv loc ((s : ℂ) * v + (r : ℂ) * ζ₀) := by ring
      rw [h1, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt (lt_trans hr₀_pos (lt_of_le_of_lt hr_reg_ge hr1))),
        hζ₀_norm, mul_one, hderiv_loc_norm]
      ring
    rw [hval] at hnorm
    refine hnorm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply, Pi.sub_apply, sub_zero, zero_add, Complex.ofReal_zero, neg_zero,
      sub_self, norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_eq_div, div_div]
    rw [abs_of_pos (show 0 < t from ht), mul_comm t 4]
  have hwr0_ne_z : wr r 0 ≠ z := by
    have hmem := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _)
      (harg_small r 0 (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2) (Metric.mem_closedBall_self (le_of_lt hη_pos))))
    have hnear := hloc_away_z hmem
    rw [dist_eq_norm, hloc0, sub_zero] at hnear
    change ‖wr r 0‖ < ‖z‖ / 2 at hnear
    intro heq; rw [heq] at hnear; linarith [norm_pos_iff.mpr hz_ne0]
  have hden_lim : Tendsto (fun t : ℝ => ‖wr r (-(t : ℂ)) - z‖) (𝓝[>] 0) (𝓝 ‖wr r 0 - z‖) := by
    have hc : ContinuousAt (fun t : ℝ => wr r (-(t : ℂ))) 0 := hneg_d.continuousAt
    simpa using ((hc.sub continuousAt_const).norm.tendsto).mono_left nhdsWithin_le_nhds
  have hrhs_lim := hwr_diff_slope.div hden_lim (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwr0_ne_z))
  have hle_sqrt := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim h_ineq_t
  have hL_nn : 0 ≤ L_semi := by
    refine ge_of_tendsto hgr_slope (Filter.eventually_of_mem (Ioo_mem_nhdsGT hη_pos) (fun t ht => ?_))
    dsimp [gr_fn]; rw [ite_eq_left (by simpa using ht.1)]
    have ht_in : wr r (t : ℂ) ∈ Ur r := hwr_r_Ur (t : ℂ)
      ⟨by rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt ht.1)]; exact le_of_lt ht.2, by simpa using ht.1⟩
    have hlt1 : ‖φr (wr r (t : ℂ))‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hφr_bij.mapsTo ht_in
    have hpos : 0 < ‖φr (wr r (t : ℂ))‖ := norm_pos_iff.mpr (by
      intro h0
      have heq := hφr_bij.injOn ht_in hz_Ur (h0.trans hφrz.symm)
      have hmem := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _)
        (harg_small r (t : ℂ) (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2)
          (by rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
            Real.norm_of_nonneg (le_of_lt ht.1)]; exact le_of_lt ht.2)))
      have hnear := hloc_away_z hmem
      rw [dist_eq_norm, hloc0, sub_zero] at hnear
      change ‖wr r (t : ℂ)‖ < ‖z‖ / 2 at hnear; rw [heq] at hnear; linarith [norm_pos_iff.mpr hz_ne0])
    exact div_nonneg (by linarith [Real.log_neg hpos hlt1]) (le_of_lt ht.1)
  have hsq := pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) zero_le_two) hle_sqrt 2
  rw [div_pow, Real.sq_sqrt (mul_nonneg hL_nn (by positivity))] at hsq
  have hsimp_lhs : L_semi * (2 / (d : ℝ)) / 2 ^ 2 = L_semi / (2 * (d : ℝ)) := by ring
  have hsimp_rhs : (r / ‖P.derivative.eval (wr r 0)‖ / ‖wr r 0 - z‖) ^ 2 =
      (r / (‖P.derivative.eval (wr r 0)‖ * ‖wr r 0 - z‖)) ^ 2 := by rw [div_div]
  rw [hsimp_lhs, hsimp_rhs] at hsq
  -- Rewrite `gr_fn` inside `L_semi` on `(-π/2, π/2)` (agrees a.e. with `-log ‖φr (wr r (η e^{iθ}))‖`)!
  have hL_congr : L_semi = (2 / (Real.pi * η)) *
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        Real.cos θ * (-Real.log ‖φr (wr r ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖) := by
    dsimp [L_semi]; congr 1
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun θ hθ => ?_))
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
    by_cases hθ_end : θ = Real.pi / 2
    · subst hθ_end; simp [Real.cos_pi_div_two]
    · have hθ_Ioo : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθ_end⟩
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_Ioo
      have hre_pos : 0 < ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
          zero_mul, sub_zero]
        exact mul_pos hη_pos hcos_pos
      dsimp [gr_fn]; rw [ite_eq_left hre_pos]
  rw [hL_congr] at hsq
  exact ⟨φr, ψr_in, hφr_diff, hψr_diff, hφr_bij, hψr_bij, hleft_in, hright_in, hφrz, hφr're, hφr'im, hdom_mono, hsq⟩

end DualSmale.Proofs
end
