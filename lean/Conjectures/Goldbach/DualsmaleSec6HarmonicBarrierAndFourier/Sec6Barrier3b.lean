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
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Barrier3a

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


private lemma continuousOn_loc_real {F_s loc : ℂ → ℂ} {s_c : ℂ} {μ ε : ℝ}
    (hc : ContinuousOn (fun p : ℂ × ℂ => loc (Complex.exp p.2 * F_s p.1))
      (Metric.ball s_c μ ×ˢ Metric.ball 0 ε))
    {s : ℂ} (hs : s ∈ Metric.ball s_c μ) {S : Set ℝ} {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ S) (hmap : ∀ u ∈ S, ((φ u : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε) :
    ContinuousOn (fun u : ℝ => loc (Complex.exp ((φ u : ℝ) : ℂ) * F_s s)) S :=
  ContinuousOn.comp (g := fun p : ℂ × ℂ => loc (Complex.exp p.2 * F_s p.1))
    (f := fun u : ℝ => (s, ((φ u : ℝ) : ℂ)))
    hc (continuousOn_const.prodMk (Complex.continuous_ofReal.comp_continuousOn hφ))
    (fun u hu => ⟨hs, hmap u hu⟩)

private lemma continuousOn_loc_left {F_s loc : ℂ → ℂ} {s_c : ℂ} {μ ε : ℝ}
    (hc : ContinuousOn (fun p : ℂ × ℂ => loc (Complex.exp p.2 * F_s p.1))
      (Metric.ball s_c μ ×ˢ Metric.ball 0 ε))
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) ε) {S : Set ℂ} {g : ℂ → ℂ}
    (hg : ContinuousOn g S) (hmap : ∀ s ∈ S, g s ∈ Metric.ball s_c μ) :
    ContinuousOn (fun s : ℂ => loc (Complex.exp w * F_s (g s))) S :=
  ContinuousOn.comp (g := fun p : ℂ × ℂ => loc (Complex.exp p.2 * F_s p.1))
    (f := fun s : ℂ => (g s, w))
    hc (hg.prodMk continuousOn_const) (fun s hs => ⟨hmap s hs, hw⟩)

set_option maxHeartbeats 4000000 in
theorem lemma_6_3_ii_rect_at
    {F_s : ℂ → ℂ} {ρ R₀ δ δ_p : ℝ}
    (hρ : 0 < ρ) (h8ρ : 8 * ρ < R₀) (hδ : δ = 1 / 100)
    (hδp_lo : δ < δ_p) (hδp_hi : δ_p < 2 * δ)
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀))
    (hray_Fne : ∀ t ∈ Set.Icc ρ (8 * ρ), F_s ((t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)) ≠ 0)
    (hray_w' : ∀ t ∈ Set.Icc ρ (8 * ρ),
      ‖(-deriv F_s ((t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)) /
          F_s ((t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I))) - 1‖ ≤ δ / 100)
    (D : Lemma63iiFlowData F_s ρ R₀ δ δ_p) :
    ∀ y (_ : y ∈ D.Y_good), ∃ η > 0, ∃ a b : ℝ,
      a < b ∧ b - a ≤ 23 * δ * ρ ∧
      Set.Icc (y - η) (y + η) ⊆ D.Y_good ∧
      Set.Icc a b ×ℂ Set.Icc (y - η) (y + η) ⊆ D.U_flow ∧
      DifferentiableOn ℂ D.Φ_flow (Set.Ioo (a - η) (b + η) ×ℂ Set.Ioo (y - 2 * η) (y + 2 * η)) ∧
      (∀ y' ∈ Set.Icc (y - η) (y + η),
        (18 / 10 : ℝ) * ρ ≤ ‖D.Φ_flow ((b : ℂ) + (y' : ℂ) * Complex.I) - D.Φ_flow ((a : ℂ) + (y' : ℂ) * Complex.I)‖) := by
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
  let w' : ℂ → ℂ := fun s => -deriv F_s s / F_s s
  let w_ray : ℝ → ℂ := fun t =>
    -Complex.log (F_s (s₀ (3 * ρ))) + ∫ τ in (3 * ρ)..t, w' (s₀ τ) * u_ray
  have hw_ray_eq : D.w_ray = w_ray := D.hw_ray_eq
  have hw'_cont_ray : ContinuousOn (fun t : ℝ => w' (s₀ t) * u_ray) (Set.Icc ρ (8 * ρ)) := D.hw'_cont_ray
  have hw_ray_exp : ∀ t ∈ Set.Icc (3 * ρ) (5 * ρ), Complex.exp (-w_ray t) = F_s (s₀ t) := by
    rw [← hw_ray_eq]; exact D.hw_ray_exp
  let y_fn : ℝ → ℝ := fun t => (w_ray t).im
  have hy_mono : StrictMonoOn y_fn (Set.Icc (3 * ρ) (5 * ρ)) := by
    change StrictMonoOn (fun t => (w_ray t).im) _; rw [← hw_ray_eq]; exact D.hy_mono
  have hray_dne : ∀ t ∈ Set.Icc ρ (8 * ρ), deriv F_s (s₀ t) ≠ 0 := D.hray_dne
  let y₁ : ℝ := D.y₁
  let y₂ : ℝ := D.y₂
  let F_bad_set : Set ℝ := D.F_bad_set
  have hF_bad_fin : F_bad_set.Finite := D.hF_bad_fin
  let Y_good : Set ℝ := Set.Ioo y₁ y₂ \ F_bad_set
  have hYg : D.Y_good = Y_good := D.hY_good_eq
  let t_of : ∀ y ∈ Set.Ioo y₁ y₂, ℝ := D.t_of
  have ht_Ioo : ∀ y (hy : y ∈ Set.Ioo y₁ y₂), t_of y hy ∈ Set.Ioo (3 * ρ) (5 * ρ) := D.ht_Ioo
  have ht_eq : ∀ y (hy : y ∈ Set.Ioo y₁ y₂), y_fn (t_of y hy) = y := by
    intro y hy; change (w_ray (t_of y hy)).im = y; rw [← hw_ray_eq]; exact D.ht_eq y hy
  let IsDescWedge : ℝ → ℝ → (ℝ → ℂ) → Prop := fun t τ₀ γ =>
    0 < τ₀ ∧ γ 0 = s₀ t ∧ ContinuousOn γ (Set.Ico 0 τ₀) ∧
    ∀ τ ∈ Set.Ioo 0 τ₀, γ τ ∈ upperWedge ρ δ δ_p ∧
      F_s (γ τ) = Complex.exp (τ : ℂ) * F_s (s₀ t) ∧ deriv F_s (γ τ) ≠ 0
  let τ_max : ∀ y ∈ Y_good, ℝ := fun y hy => D.τ_max y (hYg.symm ▸ hy)
  let γ_of : ∀ y ∈ Y_good, ℝ → ℂ := fun y hy => D.γ_of y (hYg.symm ▸ hy)
  let τ_a_of : ∀ y ∈ Y_good, ℝ := fun y hy => D.τ_a_of y (hYg.symm ▸ hy)
  let τ_b_of : ∀ y ∈ Y_good, ℝ := fun y hy => D.τ_b_of y (hYg.symm ▸ hy)
  let x_start : ∀ y ∈ Y_good, ℝ := fun y hy => (w_ray (t_of y hy.1)).re
  have hx_start_eq' : ∀ y (hy : y ∈ Y_good), D.x_start y (hYg.symm ▸ hy) = x_start y hy := by
    intro y hy; have h1 := D.hx_start_eq y (hYg.symm ▸ hy); rw [hw_ray_eq] at h1; exact h1
  have hdesc_of : ∀ y (hy : y ∈ Y_good), IsDescWedge (t_of y hy.1) (τ_max y hy) (γ_of y hy) :=
    fun y hy => D.hdesc_of y (hYg.symm ▸ hy)
  have hτmax_le_of : ∀ y (hy : y ∈ Y_good), τ_max y hy ≤ 23 * δ * ρ :=
    fun y hy => D.hτmax_le_of y (hYg.symm ▸ hy)
  have hmax_of : ∀ y (hy : y ∈ Y_good), ∀ τ₀ γ', IsDescWedge (t_of y hy.1) τ₀ γ' →
      τ₀ ≤ τ_max y hy ∧ ∀ τ ∈ Set.Ico 0 τ₀, γ' τ = γ_of y hy τ :=
    fun y hy => D.hmax_of y (hYg.symm ▸ hy)
  have hτa_of : ∀ y (hy : y ∈ Y_good), τ_a_of y hy ∈ Set.Ioo 0 (τ_max y hy) :=
    fun y hy => D.hτa_of y (hYg.symm ▸ hy)
  have hτb_of : ∀ y (hy : y ∈ Y_good), τ_b_of y hy ∈ Set.Ioo (τ_a_of y hy) (τ_max y hy) :=
    fun y hy => D.hτb_of y (hYg.symm ▸ hy)
  have hdisp_of : ∀ y (hy : y ∈ Y_good), (19 / 10 : ℝ) * ρ ≤ ‖γ_of y hy (τ_b_of y hy) - γ_of y hy (τ_a_of y hy)‖ :=
    fun y hy => D.hdisp_of y (hYg.symm ▸ hy)
  let U_flow : Set ℂ := {w : ℂ | ∃ hy : w.im ∈ Y_good,
    x_start w.im hy - τ_max w.im hy < w.re ∧ w.re < x_start w.im hy}
  have hUf : D.U_flow = U_flow := by
    rw [D.hU_flow_eq]; ext w; simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hy, h1, h2⟩
      have hy' : w.im ∈ Y_good := hYg ▸ hy
      refine ⟨hy', ?_, ?_⟩
      · have he := hx_start_eq' w.im hy'; change D.x_start w.im hy - D.τ_max w.im hy < w.re at h1; dsimp [τ_max]; linarith
      · have he := hx_start_eq' w.im hy'; change w.re < D.x_start w.im hy at h2; linarith
    · rintro ⟨hy, h1, h2⟩
      refine ⟨hYg.symm ▸ hy, ?_, ?_⟩
      · have he := hx_start_eq' w.im hy; dsimp [τ_max] at h1; linarith
      · have he := hx_start_eq' w.im hy; linarith
  let Φ_flow : ℂ → ℂ := fun w =>
    if h : w ∈ U_flow then
      γ_of w.im h.choose (x_start w.im h.choose - w.re)
    else 0
  have hΦ_eq_D : ∀ w ∈ U_flow, Φ_flow w = D.Φ_flow w := by
    intro w hw
    have hwD : w ∈ D.U_flow := hUf.symm ▸ hw
    rw [D.hΦ_flow_eq w hwD]; dsimp only [Φ_flow]; rw [dif_pos hw]
    have he := hx_start_eq' w.im hw.choose
    dsimp [γ_of]; congr 1; linarith
  have hΦ_maps : MapsTo Φ_flow U_flow (upperWedge ρ δ δ_p) := fun w hw => by
    rw [hΦ_eq_D w hw]; exact D.hΦ_maps (hUf.symm ▸ hw)
  have hΦ_F : ∀ w ∈ U_flow, F_s (Φ_flow w) = Complex.exp (-w) := fun w hw => by
    rw [hΦ_eq_D w hw]; exact D.hΦ_F w (hUf.symm ▸ hw)
  -- Step D: For EVERY `y ∈ Y_good`, local openness & holomorphic continuation along `[τ_a y, τ_b y]` gives
  -- an open neighborhood `(y - η_y, y + η_y) ⊆ Y_good` and a closed rectangle `[a_y, b_y] ×ℂ [y - η_y, y + η_y] ⊆ U_flow`
  -- on which `Φ_flow` is holomorphic with `‖Φ_flow(b_y + i y') - Φ_flow(a_y + i y')‖ ≥ 18 / 10 * ρ` and `b_y - a_y ≤ 23 * δ * ρ`!
  -- Because `Y_good = Ioo y₁ y₂ \ F_bad_set` with `F_bad_set` FINITE, remove an `ε`-neighborhood around
  -- `{y₁, y₂} ∪ F_bad_set` to obtain a finite list of disjoint closed intervals `J_m = [u_m, v_m] ⊆ Y_good`
  -- of total length `≥ 1.75 * ρ`, chop each `J_m` into finitely many closed subintervals `[c_r, d_r]`
  -- supporting rectangles `[a_r, b_r] ×ℂ [c_r, d_r] ⊆ U_flow`, and sum!
  have hrect_at : ∀ y (hy : y ∈ Y_good), ∃ η > 0, ∃ a b : ℝ,
      a < b ∧ b - a ≤ 23 * δ * ρ ∧
      Set.Icc (y - η) (y + η) ⊆ Y_good ∧
      Set.Icc a b ×ℂ Set.Icc (y - η) (y + η) ⊆ U_flow ∧
      DifferentiableOn ℂ Φ_flow (Set.Ioo (a - η) (b + η) ×ℂ Set.Ioo (y - 2 * η) (y + 2 * η)) ∧
      (∀ y' ∈ Set.Icc (y - η) (y + η),
        (18 / 10 : ℝ) * ρ ≤ ‖Φ_flow ((b : ℂ) + (y' : ℂ) * Complex.I) - Φ_flow ((a : ℂ) + (y' : ℂ) * Complex.I)‖) := by
    intro y hy
    -- Set `a := x_start y - τ_b y`, `b := x_start y - τ_a y` (`a < b`, `b - a = τ_b - τ_a < τ_max ≤ 23 δ ρ`).
    -- Since `γ_y` stays inside open `upperWedge` on `[τ_a y, τ_b y]` avoiding critical points,
    -- `F_s(γ_y τ) = exp(τ - x_start y - i y)` lifts holomorphically to an open neighborhood `W_y` of
    -- `[a, b] ×ℂ {y}` inside `U_flow` (by compactness of `[a, b]` and `ascLift_local_holomorphic`!),
    -- and agrees with `Φ_flow` on `W_y ∩ U_flow` by `hΦ_F` + local-inverse uniqueness!
    set a := x_start y hy - τ_b_of y hy
    set b := x_start y hy - τ_a_of y hy
    have hab : a < b := by linarith [(hτb_of y hy).1]
    have hba_le : b - a ≤ 23 * δ * ρ := by
      have h1 : τ_b_of y hy - τ_a_of y hy ≤ τ_max y hy := by linarith [(hτa_of y hy).1, (hτb_of y hy).2]
      linarith [hτmax_le_of y hy]
    -- `Y_good` is open (complement of finite `F_bad_set` in open `Ioo y₁ y₂`)!
    have hY_open : IsOpen Y_good := isOpen_Ioo.sdiff hF_bad_fin.isClosed
    obtain ⟨η₀, hη₀, hη₀_sub⟩ := Metric.isOpen_iff.mp hY_open y hy
    -- Show `U_flow` is open and `Φ_flow` is holomorphic on `U_flow` (locally `Φ_flow w = loc (exp(-w))`!):
    -- In fact, at EVERY `x ∈ [a, b]`, `w₀ = x + i y ∈ U_flow`, `Φ_flow w₀ ∈ upperWedge` (open!),
    -- and `ascLift_open_reach` applied backward/forward shows an open ball around `w₀` lies inside `U_flow`
    -- with `Φ_flow` matching `loc (exp(-w))`!
    -- Specifically: on `y' ∈ Y_good` near `y`, the compact path `γ_y([0, τ_b y])` can be tracked via
    -- `ascLift_open_reach` (applied in descending direction!) from `s₀(t_of y')` to `γ_{y'}(τ_b y)` inside `upperWedge`!
    -- Therefore `τ_max y' > τ_b y + δ` and `x_start y'` is continuous in `y'`!
    have hx_start_cont : ContinuousAt (fun y' => (w_ray (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ)).re) y := by
      -- Since `y_fn : [3 ρ, 5 ρ] → [y₁, y₂]` is continuous and strictly increasing, its inverse `t_of` is continuous at `y`!
      have hc_yfn : ContinuousOn y_fn (Set.Icc (3 * ρ) (5 * ρ)) := by
        have hint0 : IntervalIntegrable (fun τ => w' (s₀ τ) * u_ray) volume (3 * ρ) (5 * ρ) :=
          (hw'_cont_ray.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable
        exact Complex.continuous_im.comp_continuousOn
          (continuousOn_const.add (bar_continuousOn_primitive_interval (by linarith : 3 * ρ ≤ 5 * ρ)
            (hw'_cont_ray.mono (Set.Icc_subset_Icc (by linarith) (by linarith)))))
      have ht_cont : ContinuousAt (fun y' => if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ) y := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        set t₀ := t_of y hy.1
        have ht₀_Ioo := ht_Ioo y hy.1
        set tL := max (3 * ρ) (t₀ - ε / 2)
        set tR := min (5 * ρ) (t₀ + ε / 2)
        have htL_lt : tL < t₀ := max_lt ht₀_Ioo.1 (by linarith)
        have htR_gt : t₀ < tR := lt_min ht₀_Ioo.2 (by linarith)
        have hyL : y_fn tL < y := by
          rw [← ht_eq y hy.1]; exact hy_mono ⟨le_max_left _ _, le_trans htL_lt.le ht₀_Ioo.2.le⟩ ⟨ht₀_Ioo.1.le, ht₀_Ioo.2.le⟩ htL_lt
        have hyR : y < y_fn tR := by
          rw [← ht_eq y hy.1]; exact hy_mono ⟨ht₀_Ioo.1.le, ht₀_Ioo.2.le⟩ ⟨le_trans ht₀_Ioo.1.le htR_gt.le, min_le_left _ _⟩ htR_gt
        refine ⟨min (min (y - y_fn tL) (y_fn tR - y)) (min (y - y₁) (y₂ - y)),
          lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith [hy.1.1]) (by linarith [hy.1.2])), fun y' hy' => ?_⟩
        rw [Real.dist_eq] at hy' ⊢
        have hy'_Ioo : y' ∈ Set.Ioo y₁ y₂ := by
          have h1 := lt_of_lt_of_le hy' (min_le_right _ _)
          have h2 := abs_lt.mp h1; constructor <;> linarith [min_le_left (y - y₁) (y₂ - y), min_le_right (y - y₁) (y₂ - y)]
        rw [dif_pos hy'_Ioo, dif_pos hy.1]
        have h1 := lt_of_lt_of_le hy' (min_le_left _ _)
        have h2 := abs_lt.mp h1
        have hy'_gtL : y_fn tL < y_fn (t_of y' hy'_Ioo) := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_left (y - y_fn tL) (y_fn tR - y)]
        have hy'_ltR : y_fn (t_of y' hy'_Ioo) < y_fn tR := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_right (y - y_fn tL) (y_fn tR - y)]
        have ht'_gtL : tL < t_of y' hy'_Ioo := by
          by_contra hle; push_neg at hle
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact not_lt_of_gt hy'_gtL (hy_mono ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ ⟨le_max_left _ _, le_trans htL_lt.le ht₀_Ioo.2.le⟩ hlt)
          · rw [heq] at hy'_gtL; exact lt_irrefl _ hy'_gtL
        have ht'_ltR : t_of y' hy'_Ioo < tR := by
          by_contra hge; push_neg at hge
          rcases lt_or_eq_of_le hge with hlt | heq
          · exact not_lt_of_gt hy'_ltR (hy_mono ⟨le_trans ht₀_Ioo.1.le htR_gt.le, min_le_left _ _⟩ ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ hlt)
          · rw [heq] at hy'_ltR; exact lt_irrefl _ hy'_ltR
        rw [abs_lt]; constructor <;> linarith [le_max_right (3 * ρ) (t₀ - ε / 2), min_le_right (5 * ρ) (t₀ + ε / 2)]
      have hw_c : ContinuousAt (fun t => (w_ray t).re) (if h : y ∈ Set.Ioo y₁ y₂ then t_of y h else 3 * ρ) := by
        rw [dif_pos hy.1]
        have h1 : ContinuousOn (fun t => (w_ray t).re) (Set.Icc (3 * ρ) (5 * ρ)) :=
          Complex.continuous_re.comp_continuousOn (continuousOn_const.add (bar_continuousOn_primitive_interval (by linarith : 3 * ρ ≤ 5 * ρ)
            (hw'_cont_ray.mono (Set.Icc_subset_Icc (by linarith) (by linarith)))))
        exact h1.continuousAt (Icc_mem_nhds (ht_Ioo y hy.1).1 (ht_Ioo y hy.1).2)
      exact ContinuousAt.comp (g := fun t => (w_ray t).re)
        (f := fun y' => if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ) hw_c ht_cont
    -- Apply `ascLift_local_holomorphic` along the compact descending path `γ_y([0, τ_b y])` (same step-patching as `ascLift_open_reach`)
    -- to obtain `δ_y > 0` such that for every `y' ∈ (y - δ_y, y + δ_y) ⊆ Y_good`, `τ_max y' > τ_b y + δ_y` and
    -- `w ↦ Φ_flow w` is holomorphic on `(a - δ_y, b + δ_y) ×ℂ (y - 2 δ_y, y + 2 δ_y)` and close to `γ_y` at `a, b`!
    -- Even cleaner: build the holomorphic map `Ψ_y` directly on an open rectangle `(a - r, b + r) ×ℂ (y - 2 r, y + 2 r)`
    -- by patching local inverses of `F_s` along the compact line segment `[a, b] + i y` (finite cover of `[a, b]`!)
    -- AND along `[b, x_start y] + i y` so that at `x_start y' + i y'` it hits `s₀(t_of y')`!
    -- First, verify `γ_y` stays in `upperWedge` on `(0, τ_b y + ε₁']` where `τ_b y < τ_max y`:
    set ε_top : ℝ := min (τ_a_of y hy / 2) ((τ_max y hy - τ_b_of y hy) / 2)
    have hε_top : 0 < ε_top := lt_min (half_pos (hτa_of y hy).1) (half_pos (sub_pos.mpr (hτb_of y hy).2))
    -- Construct a holomorphic extension `Ψ` of `w ↦ γ_y(x_start y - w.re)` on a thin horizontal strip around
    -- `[x_start y - (τ_b y + ε_top), x_start y] + i y`:
    -- At each `τ ∈ [0, τ_b y + ε_top]`, `ascLift_local_holomorphic` at `γ_y τ` gives a ball `ball (γ_y τ) μ` on which `F_s` is invertible!
    -- By the EXACT SAME finite-step induction as `ascLift_open_reach` (applied to `F_inv` / `Φ_loc(-w)`),
    -- there exists `η₁ > 0` (`2 η₁ < min η₀ ε_top`) such that for every `y' ∈ (y - 2 η₁, y + 2 η₁)`:
    -- (i) `y' ∈ Y_good`, (ii) `|x_start y' - x_start y| < ε_top / 2`, (iii) the descending lift `γ_{y'}` stays in `upperWedge`
    -- on `(0, τ_b y + ε_top]` (so `τ_max y' > τ_b y + ε_top`, hence `[a - η₁, b + η₁] ⊆ (x_start y' - τ_max y', x_start y')`!),
    -- and (iv) `‖γ_{y'}(x_start y' - b) - γ_y(τ_a y)‖ < ρ / 20` and `‖γ_{y'}(x_start y' - a) - γ_y(τ_b y)‖ < ρ / 20`!
    -- Let's prove this directly via `ascLift_open_reach` on the holomorphic function `G_inv`? Wait: `F_s` is nonzero on the compact
    -- trace `K_y := γ_y '' [0, τ_b y + ε_top]`, so `r_min := min_{s ∈ K_y} ‖F_s s‖ > 0`!
    -- Let `T_end := τ_b_of y hy + ε_top < τ_max y hy`!
    -- Even better: for EVERY `s` in a small ball around `γ_y τ` (`τ ∈ [0, T_end]`), `γ_y τ ∈ B(0, R₀)`, `F_s(γ_y τ) ≠ 0`,
    -- `deriv F_s(γ_y τ) ≠ 0`, and for `τ ∈ (0, T_end]`, `γ_y τ ∈ upperWedge`!
    -- Notice: on `B(0, R₀)`, `F_s` is holomorphic, so `G_s(s) := (F_s s)⁻¹` is holomorphic on the open set `U_nz = {s ∈ B(0, R₀) | F_s s ≠ 0}`,
    -- and a descending lift of `F_s` is an ascending lift of `G_s` (`G_s(γ τ) = exp(-τ) G_s(s₀)`)!
    -- Let's prove the step-patching for `γ_y` on `[0, T_end]` directly in 25 lines using `ascLift_local_holomorphic`!
    set T_end : ℝ := τ_b_of y hy + ε_top
    have hTend_lt : T_end < τ_max y hy := by
      have : ε_top ≤ (τ_max y hy - τ_b_of y hy) / 2 := min_le_right _ _
      linarith [(hτb_of y hy).2]
    have hTend_pos : 0 < T_end := by linarith [(hτa_of y hy).1, (hτb_of y hy).1]
    -- Local descending step around each `τ ∈ [0, T_end]`!
    have hstep_desc : ∀ τ ∈ Set.Icc (0 : ℝ) T_end,
        ∃ (ε μ : ℝ) (loc : ℂ → ℂ), 0 < ε ∧ 0 < μ ∧
          (∀ s ∈ Metric.ball (γ_of y hy τ) μ, ∀ w ∈ Metric.ball (0 : ℂ) ε,
            loc (Complex.exp w * F_s s) ∈ Metric.ball (0 : ℂ) R₀ ∧
            F_s (loc (Complex.exp w * F_s s)) = Complex.exp w * F_s s ∧
            deriv F_s (loc (Complex.exp w * F_s s)) ≠ 0 ∧
            loc (F_s s) = s ∧
            (0 < τ → loc (Complex.exp w * F_s s) ∈ upperWedge ρ δ δ_p)) ∧
          ContinuousOn (fun p : ℂ × ℂ => loc (Complex.exp p.2 * F_s p.1))
            (Metric.ball (γ_of y hy τ) μ ×ˢ Metric.ball 0 ε) := by
      intro τ hτ
      have hsp_ball : γ_of y hy τ ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s (γ_of y hy τ) ≠ 0 ∧ deriv F_s (γ_of y hy τ) ≠ 0 := by
        by_cases h0 : τ = 0
        · subst h0; rw [(hdesc_of y hy).2.1]
          refine ⟨by rw [Metric.mem_ball, dist_zero_right]; dsimp [s₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(ht_Ioo y hy.1).1]), hu_norm, mul_one]; linarith [(ht_Ioo y hy.1).2],
            hray_Fne _ ⟨by linarith [(ht_Ioo y hy.1).1], by linarith [(ht_Ioo y hy.1).2]⟩,
            hray_dne _ ⟨by linarith [(ht_Ioo y hy.1).1], by linarith [(ht_Ioo y hy.1).2]⟩⟩
        · have hsp := (hdesc_of y hy).2.2.2 τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm h0), lt_of_le_of_lt hτ.2 hTend_lt⟩
          exact ⟨by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hsp.1.2.1 h8ρ,
            by rw [hsp.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) (hray_Fne _ ⟨by linarith [(ht_Ioo y hy.1).1], by linarith [(ht_Ioo y hy.1).2]⟩),
            hsp.2.2⟩
      have hF_an : AnalyticAt ℂ F_s (γ_of y hy τ) := (hF_diff.analyticOnNhd Metric.isOpen_ball) _ hsp_ball.1
      set loc : ℂ → ℂ := hF_an.hasStrictDerivAt.localInverse F_s (deriv F_s (γ_of y hy τ)) (γ_of y hy τ) hsp_ball.2.2
      have hloc_an : AnalyticAt ℂ loc (F_s (γ_of y hy τ)) := hF_an.analyticAt_localInverse hsp_ball.2.2
      have hloc_val : loc (F_s (γ_of y hy τ)) = γ_of y hy τ := by
        simpa [loc] using HasStrictFDerivAt.localInverse_apply_image
          (hF_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hsp_ball.2.2)
      let target : ℂ × ℂ → ℂ := fun p => Complex.exp p.2 * F_s p.1
      have ht_c : ContinuousAt target (γ_of y hy τ, 0) :=
        (Complex.continuous_exp.continuousAt.comp continuousAt_snd).mul
          (ContinuousAt.comp (g := F_s) (f := Prod.fst) hF_an.continuousAt continuousAt_fst)
      have ht0 : target (γ_of y hy τ, 0) = F_s (γ_of y hy τ) := by simp [target]
      have hev_p : ∀ᶠ p : ℂ × ℂ in 𝓝 (γ_of y hy τ, 0),
          p.1 ∈ Metric.ball (0 : ℂ) R₀ ∧ loc (F_s p.1) = p.1 ∧
          loc (target p) ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s (loc (target p)) = target p ∧
          deriv F_s (loc (target p)) ≠ 0 ∧ ContinuousAt loc (target p) ∧
          (0 < τ → loc (target p) ∈ upperWedge ρ δ δ_p) := by
        have h1a : ∀ᶠ p : ℂ × ℂ in 𝓝 (γ_of y hy τ, 0), p.1 ∈ Metric.ball (0 : ℂ) R₀ :=
          continuousAt_fst.eventually (Metric.isOpen_ball.mem_nhds hsp_ball.1)
        have h1b : ∀ᶠ p : ℂ × ℂ in 𝓝 (γ_of y hy τ, 0), loc (F_s p.1) = p.1 := by
          have hmem : {s : ℂ | loc (F_s s) = s} ∈ 𝓝 (γ_of y hy τ) :=
            HasStrictDerivAt.eventually_left_inverse (hf := hF_an.hasStrictDerivAt) (hf' := hsp_ball.2.2)
          exact Filter.eventually_of_mem (continuousAt_fst.preimage_mem_nhds hmem) (fun p hp => hp)
        have h1 := h1a.and h1b
        have hW : ∀ᶠ u in 𝓝 (F_s (γ_of y hy τ)), 0 < τ → loc u ∈ upperWedge ρ δ δ_p := by
          by_cases h0 : 0 < τ
          · have hmemW : upperWedge ρ δ δ_p ∈ 𝓝 (loc (F_s (γ_of y hy τ))) := by
              rw [hloc_val]
              exact (isOpen_upperWedge ρ δ δ_p).mem_nhds ((hdesc_of y hy).2.2.2 τ ⟨h0, lt_of_le_of_lt hτ.2 hTend_lt⟩).1
            exact (hloc_an.continuousAt.eventually hmemW).mono (fun _ h _ => h)
          · exact Filter.Eventually.of_forall (fun _ h => absurd h h0)
        have h2a : ∀ᶠ u in 𝓝 (F_s (γ_of y hy τ)),
            loc u ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s (loc u) = u ∧
            deriv F_s (loc u) ≠ 0 ∧ ContinuousAt loc u ∧ (0 < τ → loc u ∈ upperWedge ρ δ δ_p) :=
          (hloc_an.continuousAt.eventually (by rw [hloc_val]; exact Metric.isOpen_ball.mem_nhds hsp_ball.1)).and
            ((HasStrictDerivAt.eventually_right_inverse (hf := hF_an.hasStrictDerivAt) (hf' := hsp_ball.2.2)).and
            ((hloc_an.continuousAt.eventually (by rw [hloc_val]; exact (hF_an.deriv).continuousAt.eventually_ne hsp_ball.2.2)).and
            ((hloc_an.eventually_analyticAt.mono (fun u hu => hu.continuousAt)).and hW)))
        have h2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (γ_of y hy τ, 0),
            loc (target p) ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s (loc (target p)) = target p ∧
            deriv F_s (loc (target p)) ≠ 0 ∧ ContinuousAt loc (target p) ∧ (0 < τ → loc (target p) ∈ upperWedge ρ δ δ_p) := by
          rw [← ht0] at h2a
          exact ht_c.eventually h2a
        exact h1.and h2 |>.mono (fun p ⟨⟨a, b⟩, ⟨c, d, e, f, g⟩⟩ => ⟨a, b, c, d, e, f, g⟩)
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev_p
      rcases hev_p with ⟨P₁, hP₁, P₂, hP₂, hP_imp⟩
      obtain ⟨μ, hμ, hμ_sub⟩ := Metric.eventually_nhds_iff_ball.mp hP₁
      obtain ⟨ε, hε, hε_sub⟩ := Metric.eventually_nhds_iff_ball.mp hP₂
      refine ⟨ε, μ, loc, hε, hμ, fun s hs w hw => ?_, fun p hp => ?_⟩
      · have hp := hP_imp (hμ_sub s hs) (hε_sub w hw)
        exact ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.1, hp.2.2.2.2.2.2⟩
      · have hp_sp := hP_imp (hμ_sub p.1 hp.1) (hε_sub p.2 hp.2)
        have ht_ca : ContinuousAt target p :=
          (Complex.continuous_exp.continuousAt.comp continuousAt_snd).mul
            ((hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hp_sp.1)).comp continuousAt_fst)
        exact (hp_sp.2.2.2.2.2.1.comp ht_ca).continuousWithinAt
    -- By compactness of `[0, T_end]`, obtain a uniform `η > 0` such that on `Icc (y - η) (y + η) ⊆ Y_good`,
    -- `τ_max y' > T_end` AND `Φ_flow` is holomorphic on `(a - η, b + η) ×ℂ (y - 2 η, y + 2 η)` and close to `γ_y`!
    -- Pick uniform `m : ℕ` steps along `[0, T_end]` via the same Lebesgue-number compactness argument!
    -- Even simpler: since `γ_y([0, T_end])` is compact and `hdesc_enter` already gives entry into `upperWedge` at `τ = 0`
    -- uniformly for `t` near `t_of y`, pick `τ_init ∈ (0, τ_a y / 2)` where `γ_y(τ_init) ∈ upperWedge`, then run
    -- `hstep_desc` on `[τ_init, T_end]`!
    -- Step 1: Uniform entry at `τ = 0` for `t` in a neighborhood of `t_of y` (`γ_t` enters `upperWedge` on `(0, τ_init]` and hits `ball (γ_y τ_init) μ`):
    obtain ⟨ε₀, μ₀, loc₀, hε₀, hμ₀, hloc₀, hloc₀_c⟩ := hstep_desc 0 ⟨le_rfl, hTend_pos.le⟩
    set τ_init : ℝ := min (ε₀ / 2) (τ_a_of y hy / 2)
    have hτinit_pos : 0 < τ_init := lt_min (half_pos hε₀) (half_pos (hτa_of y hy).1)
    have hτinit_lt : τ_init < T_end := by linarith [min_le_right (ε₀ / 2) (τ_a_of y hy / 2), (hτb_of y hy).1]
    -- Show `∀ᶠ t' in 𝓝 (t_of y hy.1), ∀ τ ∈ Ioo 0 τ_init, loc₀ (exp τ * F_s (s₀ t')) ∈ upperWedge`!
    -- Proof: at `τ = 0`, `d/dτ (Re(s) - ‖s‖ sin δ) ≤ -1/2` uniformly for `t'` near `t_of y` (by continuity of `w'`),
    -- and at `τ_init`, `loc₀ (exp τ_init * F_s (s₀ t_of y)) = γ_y τ_init ∈ upperWedge`!
    -- Actually, we can pick `τ_init` small enough so `d/dτ (Re - ‖·‖ sin δ) < -1/4` on ALL of `[0, τ_init]` for ALL `t'` near `t_of y`!
    have hinit_unif : ∃ δ_t > 0, ∃ τ₁ > 0, τ₁ < τ_a_of y hy / 2 ∧ τ₁ < ε₀ ∧
        (∀ t' ∈ Metric.ball (t_of y hy.1) δ_t,
          t' ∈ Set.Ioo (3 * ρ) (5 * ρ) ∧
          (∀ τ ∈ Set.Ioo 0 τ₁, loc₀ (Complex.exp (τ : ℂ) * F_s (s₀ t')) ∈ upperWedge ρ δ δ_p) ∧
          (∀ τ ∈ Set.Icc 0 τ₁, loc₀ (Complex.exp (τ : ℂ) * F_s (s₀ t')) ∈ Metric.ball (0 : ℂ) R₀ ∧
            F_s (loc₀ (Complex.exp (τ : ℂ) * F_s (s₀ t'))) = Complex.exp (τ : ℂ) * F_s (s₀ t') ∧
            deriv F_s (loc₀ (Complex.exp (τ : ℂ) * F_s (s₀ t'))) ≠ 0 ∧
            loc₀ (F_s (s₀ t')) = s₀ t')) := by
      -- Since `w'(s₀ (t_of y)) = 1 + O(δ/100)`, by continuity of `w'` at `s₀ (t_of y)`, on a ball `B(s₀ (t_of y), r_w)`
      -- EVERY point `s` satisfies `(F_s s / deriv F_s s).re - ((s.re / ‖s‖) * (F_s s / deriv F_s s).re + (s.im / ‖s‖) * (F_s s / deriv F_s s).im) * sin δ < -1 / 2`!
      -- Hence for any `t'` near `t_of y` and small `τ > 0` while `loc₀ (exp τ * F_s (s₀ t')) ∈ B(s₀ (t_of y), r_w)`,
      -- `d/dτ (Re - ‖·‖ sin δ) < -1/2 < 0`, so `Re - ‖·‖ sin δ < 0` on `(0, τ₁]` by MVT!
      have hsp0 := hray_w' (t_of y hy.1) ⟨by linarith [(ht_Ioo y hy.1).1], by linarith [(ht_Ioo y hy.1).2]⟩
      set s_base := s₀ (t_of y hy.1)
      have hsb_ball : s_base ∈ Metric.ball (0 : ℂ) R₀ := by
        rw [Metric.mem_ball, dist_zero_right]; dsimp [s_base, s₀]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(ht_Ioo y hy.1).1]), hu_norm, mul_one]; linarith [(ht_Ioo y hy.1).2]
      have hsb_Fne : F_s s_base ≠ 0 := hray_Fne _ ⟨by linarith [(ht_Ioo y hy.1).1], by linarith [(ht_Ioo y hy.1).2]⟩
      have hsb_dne : deriv F_s s_base ≠ 0 := hray_dne _ ⟨by linarith [(ht_Ioo y hy.1).1], by linarith [(ht_Ioo y hy.1).2]⟩
      let slopeFn : ℂ → ℝ := fun s =>
        (F_s s / deriv F_s s).re -
          ((s.re / ‖s‖) * (F_s s / deriv F_s s).re + (s.im / ‖s‖) * (F_s s / deriv F_s s).im) * Real.sin δ
      have hslope_at : slopeFn s_base < -(1 / 2 : ℝ) := by
        have hsb_n : ‖s_base‖ = t_of y hy.1 := by
          dsimp [s_base, s₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(ht_Ioo y hy.1).1]), hu_norm, mul_one]
        have ht_pos : 0 < t_of y hy.1 := by linarith [(ht_Ioo y hy.1).1]
        have hre_div : s_base.re / ‖s_base‖ = Real.sin δ := by
          rw [hsb_n]; dsimp [s_base, s₀]; simp [hu_re, mul_div_cancel_left₀ _ ht_pos.ne']
        have him_div : s_base.im / ‖s_base‖ = Real.cos δ := by
          rw [hsb_n]; dsimp [s_base, s₀]; simp [hu_im, mul_div_cancel_left₀ _ ht_pos.ne']
        dsimp [slopeFn]; rw [hre_div, him_div]
        have hw'_ge : (1 / 2 : ℝ) ≤ ‖w' s_base‖ := by
          have h1 := norm_sub_norm_le (1 : ℂ) (w' s_base); rw [norm_sub_rev, norm_one] at h1
          dsimp [w', s_base, s₀, u_ray] at h1 ⊢; rw [hδ] at hsp0 h1 ⊢; linarith
        have hclose : ‖F_s s_base / deriv F_s s_base + 1‖ ≤ δ / 50 := by
          have heq : F_s s_base / deriv F_s s_base + 1 = (w' s_base - 1) / w' s_base := by
            dsimp [w']; field_simp [hsb_Fne, hsb_dne]; ring
          rw [heq, norm_div]
          exact (div_le_div_of_nonneg_right hsp0 (by positivity)).trans (by rw [div_le_iff₀ (by positivity)]; nlinarith [hδ_pos, hw'_ge])
        have hre_le : (F_s s_base / deriv F_s s_base).re ≤ -1 + δ / 50 := by
          have h1 := (Complex.abs_re_le_norm (F_s s_base / deriv F_s s_base + 1)).trans hclose
          simp only [Complex.add_re, Complex.one_re] at h1; linarith [(abs_le.mp h1).2]
        have him_abs : |(F_s s_base / deriv F_s s_base).im| ≤ δ / 50 := by
          simpa using (Complex.abs_im_le_norm (F_s s_base / deriv F_s s_base + 1)).trans hclose
        have hsin_le : |Real.sin δ| ≤ δ := (Real.abs_sin_le_abs).trans (by rw [abs_of_pos hδ_pos])
        have hsin2 : Real.sin δ ^ 2 ≤ δ ^ 2 := by nlinarith [abs_le.mp hsin_le]
        have hterm1 : (1 - Real.sin δ ^ 2) * (F_s s_base / deriv F_s s_base).re ≤ (1 - δ ^ 2) * (-1 + δ / 50) := by
          rw [hδ] at hsin2 hre_le ⊢; nlinarith
        have hterm2 : -(Real.cos δ * (F_s s_base / deriv F_s s_base).im * Real.sin δ) ≤ δ * (δ / 50) := by
          have h1 : |Real.cos δ * (F_s s_base / deriv F_s s_base).im * Real.sin δ| ≤ 1 * (δ / 50) * δ := by
            rw [abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul (Real.abs_cos_le_one δ) him_abs (abs_nonneg _) zero_le_one) hsin_le (abs_nonneg _) (by positivity)
          linarith [(abs_le.mp h1).1]
        rw [hδ] at hterm1 hterm2 ⊢; linarith
      have hslope_c : ContinuousAt slopeFn s_base := by
        have hFc := hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hsb_ball)
        have hdc := ((hF_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hsb_ball)
        have hqc : ContinuousAt (fun s => F_s s / deriv F_s s) s_base := hFc.div hdc hsb_dne
        have hsb_ne : s_base ≠ 0 := by
          intro h0; have := congrArg norm h0
          dsimp [s_base, s₀] at this
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(ht_Ioo y hy.1).1]), hu_norm, mul_one, norm_zero] at this
          linarith [(ht_Ioo y hy.1).1]
        exact (Complex.continuous_re.continuousAt.comp hqc).sub
          ((((Complex.continuous_re.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hsb_ne)).mul
              (Complex.continuous_re.continuousAt.comp hqc)).add
            ((Complex.continuous_im.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hsb_ne)).mul
              (Complex.continuous_im.continuousAt.comp hqc))).mul continuousAt_const)
      have hopen_good : IsOpen {s : ℂ | ρ < ‖s‖ ∧ ‖s‖ < 8 * ρ ∧ 0 < s.im ∧ -(‖s‖ * Real.sin δ_p) < s.re} := by
        have h1 : IsOpen {s : ℂ | ρ < ‖s‖} := isOpen_lt continuous_const continuous_norm
        have h2 : IsOpen {s : ℂ | ‖s‖ < 8 * ρ} := isOpen_lt continuous_norm continuous_const
        have h3 : IsOpen {s : ℂ | 0 < s.im} := isOpen_lt continuous_const Complex.continuous_im
        have h4 : IsOpen {s : ℂ | -(‖s‖ * Real.sin δ_p) < s.re} :=
          isOpen_lt (continuous_norm.mul continuous_const).neg Complex.continuous_re
        simpa [Set.setOf_and] using h1.inter (h2.inter (h3.inter h4))
      have hsb_in4 : s_base ∈ {s : ℂ | ρ < ‖s‖ ∧ ‖s‖ < 8 * ρ ∧ 0 < s.im ∧ -(‖s‖ * Real.sin δ_p) < s.re} := by
        have hsb_n : ‖s_base‖ = t_of y hy.1 := by
          dsimp [s_base, s₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(ht_Ioo y hy.1).1]), hu_norm, mul_one]
        have hcos_pos : 0 < Real.cos δ := by have := Real.one_sub_sq_div_two_le_cos (x := δ); rw [hδ] at this ⊢; norm_num at this; linarith
        have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by rw [hδ]; linarith [Real.pi_gt_three])
        have hsinp_pos : 0 < Real.sin δ_p := Real.sin_pos_of_pos_of_lt_pi (lt_trans hδ_pos hδp_lo) (by rw [hδ] at hδp_hi; linarith [Real.pi_gt_three])
        refine ⟨by rw [hsb_n]; linarith [(ht_Ioo y hy.1).1], by rw [hsb_n]; linarith [(ht_Ioo y hy.1).2],
          by simp [s_base, s₀, hu_im]; nlinarith [(ht_Ioo y hy.1).1],
          by rw [hsb_n]; simp [s_base, s₀, hu_re]; nlinarith [(ht_Ioo y hy.1).1]⟩
      have hev_s : ∀ᶠ s in 𝓝 s_base,
          s ∈ {s : ℂ | ρ < ‖s‖ ∧ ‖s‖ < 8 * ρ ∧ 0 < s.im ∧ -(‖s‖ * Real.sin δ_p) < s.re} ∧ slopeFn s < -(1 / 2 : ℝ) :=
        Filter.Eventually.and (hopen_good.mem_nhds hsb_in4) (hslope_c.eventually (Iio_mem_nhds hslope_at))
      obtain ⟨r_good, hr_good, hgood_sub⟩ := Metric.eventually_nhds_iff_ball.mp hev_s
      have hloc_at0 : ContinuousAt (fun p : ℝ × ℝ => loc₀ (Complex.exp (p.2 : ℂ) * F_s (s₀ p.1))) (t_of y hy.1, 0) := by
        have h0_mem : (s_base, (0 : ℂ)) ∈ Metric.ball (γ_of y hy 0) μ₀ ×ˢ Metric.ball (0 : ℂ) ε₀ := by
          rw [(hdesc_of y hy).2.1]; exact ⟨Metric.mem_ball_self hμ₀, Metric.mem_ball_self hε₀⟩
        have hc1 := hloc₀_c.continuousAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds h0_mem)
        have hc2 : ContinuousAt (fun p : ℝ × ℝ => (s₀ p.1, (p.2 : ℂ))) (t_of y hy.1, 0) :=
          ((Complex.continuous_ofReal.mul continuous_const).continuousAt.comp continuousAt_fst).prodMk
            (Complex.continuous_ofReal.continuousAt.comp continuousAt_snd)
        exact ContinuousAt.comp (g := fun p : ℂ × ℂ => loc₀ (Complex.exp p.2 * F_s p.1))
          (f := fun p : ℝ × ℝ => (s₀ p.1, (p.2 : ℂ))) hc1 hc2
      have hval0 : loc₀ (Complex.exp ((0 : ℝ) : ℂ) * F_s (s₀ (t_of y hy.1))) = s_base := by
        have h1 := (hloc₀ s_base (by rw [(hdesc_of y hy).2.1]; exact Metric.mem_ball_self hμ₀) 0 (Metric.mem_ball_self hε₀)).2.2.2.1
        simpa [s_base] using h1
      have hev_pair := (hloc_at0.eventually (by dsimp only; rw [hval0]; exact Metric.ball_mem_nhds s_base hr_good)).and
        ((continuousAt_fst.eventually (Filter.Eventually.and (isOpen_Ioo.mem_nhds (ht_Ioo y hy.1))
          ((Complex.continuous_ofReal.mul continuous_const).continuousAt.eventually
            (by change Metric.ball (γ_of y hy 0) μ₀ ∈ 𝓝 (s₀ (t_of y hy.1)); rw [← (hdesc_of y hy).2.1]; exact Metric.ball_mem_nhds (γ_of y hy 0) hμ₀)))).and
         (continuousAt_snd.eventually (Metric.ball_mem_nhds (0 : ℝ) (lt_min (half_pos (hτa_of y hy).1) hε₀))))
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev_pair
      rcases hev_pair with ⟨Q₁, hQ₁, Q₂, hQ₂, hQ_imp⟩
      obtain ⟨δ_t, hδ_t, hδ_t_sub⟩ := Metric.eventually_nhds_iff_ball.mp hQ₁
      obtain ⟨δ_τ, hδ_τ, hδ_τ_sub⟩ := Metric.eventually_nhds_iff_ball.mp hQ₂
      set τ₁ := min (δ_τ / 2) (min (τ_a_of y hy / 3) (ε₀ / 2))
      have hτ₁_pos : 0 < τ₁ := lt_min (half_pos hδ_τ) (lt_min (by linarith [(hτa_of y hy).1]) (half_pos hε₀))
      refine ⟨δ_t, hδ_t, τ₁, hτ₁_pos, lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith [(hτa_of y hy).1]),
        lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hε₀), fun t' ht' => ?_⟩
      have ht'_0 := hQ_imp (hδ_t_sub t' ht') (hδ_τ_sub 0 (Metric.mem_ball_self hδ_τ))
      have ht'_Ioo : t' ∈ Set.Ioo (3 * ρ) (5 * ρ) := ht'_0.2.1.1
      have hs₀t'_ball : s₀ t' ∈ Metric.ball (γ_of y hy 0) μ₀ := ht'_0.2.1.2
      refine ⟨ht'_Ioo, fun τ hτ => ?_, fun τ hτ => ?_⟩
      · -- Show `loc₀(exp τ * F_s(s₀ t')) ∈ upperWedge` by MVT on `φ(u) = Re(c u) - ‖c u‖ sin δ`!
        let c : ℝ → ℂ := fun u => loc₀ (Complex.exp (u : ℂ) * F_s (s₀ t'))
        have hc_in : ∀ u ∈ Set.Icc 0 τ, c u ∈ Metric.ball s_base r_good := fun u hu => by
          have hu_ball : u ∈ Metric.ball (0 : ℝ) δ_τ := by
            rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hu.1]
            exact lt_of_le_of_lt (hu.2.trans hτ.2.le) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_τ))
          exact (hQ_imp (hδ_t_sub t' ht') (hδ_τ_sub u hu_ball)).1
        have h4 := (hgood_sub (c τ) (hc_in τ ⟨hτ.1.le, le_rfl⟩)).1
        refine ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, ?_⟩
        -- Differentiate `φ(u) = (c u).re - ‖c u‖ sin δ` on `(0, τ)`: `φ'(u) = slopeFn (c u) < -1/2 < 0` and `φ(0) = 0`!
        have hc_prop : ∀ u ∈ Set.Icc 0 τ, c u ∈ Metric.ball (0 : ℂ) R₀ ∧
            F_s (c u) = Complex.exp (u : ℂ) * F_s (s₀ t') ∧ deriv F_s (c u) ≠ 0 := fun u hu => by
          have hw : (u : ℂ) ∈ Metric.ball (0 : ℂ) ε₀ := by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hu.1]
            exact lt_of_le_of_lt (hu.2.trans hτ.2.le) (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hε₀))
          have hl := hloc₀ (s₀ t') hs₀t'_ball (u : ℂ) hw
          exact ⟨hl.1, hl.2.1, hl.2.2.1⟩
        have hc_cont : ContinuousOn c (Set.Icc 0 τ) :=
          continuousOn_loc_real hloc₀_c hs₀t'_ball continuousOn_id (fun u hu => by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hu.1]
            exact lt_of_le_of_lt (hu.2.trans hτ.2.le) (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hε₀)))
        have hc_deriv : ∀ u ∈ Set.Ioo 0 τ, HasDerivAt c (F_s (c u) / deriv F_s (c u)) u := by
          intro u hu
          have hsp := hc_prop u ⟨hu.1.le, hu.2.le⟩
          have hFu : F_s (c u) ≠ 0 := by rw [hsp.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) (hray_Fne t' ⟨by linarith [ht'_Ioo.1], by linarith [ht'_Ioo.2]⟩)
          obtain ⟨ε_u, Φ_u, hε_u, _, hΦ_u0, hΦ_uprop, η_u, hη_u, _, huniq_u⟩ :=
            ascLift_local_holomorphic hF_diff hsp.1 hFu hsp.2.2
          have hca : ContinuousAt c u := hc_cont.continuousAt (Icc_mem_nhds hu.1 hu.2)
          have hev : c =ᶠ[𝓝 u] fun v : ℝ => Φ_u (-((v - u : ℝ) : ℂ)) := by
            have hcont_w : ContinuousAt (fun v : ℝ => -((v - u : ℝ) : ℂ)) u :=
              (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).neg.continuousAt
            filter_upwards [Icc_mem_nhds hu.1 hu.2, hca.eventually (Metric.ball_mem_nhds _ hη_u),
              hcont_w.eventually (by dsimp only; rw [sub_self, Complex.ofReal_zero, neg_zero]; exact Metric.ball_mem_nhds (0 : ℂ) hε_u)] with v hv hv_ball hv_w
            have hFv : F_s (c v) = Complex.exp (-(-((v - u : ℝ) : ℂ))) * F_s (c u) := by
              rw [(hc_prop v hv).2.1, hsp.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
            exact huniq_u (c v) hv_ball _ hv_w hFv
          have hΦ_d0 := (hΦ_uprop 0 (Metric.mem_ball_self hε_u)).2.2.2; rw [hΦ_u0] at hΦ_d0
          have hΦ_d0' : HasDerivAt Φ_u (-F_s (c u) / deriv F_s (c u)) (-((u - u : ℝ) : ℂ)) := by
            simpa [sub_self] using hΦ_d0
          have hlin : HasDerivAt (fun v : ℝ => -((v - u : ℝ) : ℂ)) (-1) u := by
            have h := (((hasDerivAt_id u).sub_const u).ofReal_comp).const_mul (-1 : ℂ)
            exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun v => by simp))).congr_deriv (by simp)
          have hcomp := (hΦ_d0'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hlin
          refine ((hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))).congr_of_eventuallyEq hev).congr_deriv ?_
          simp [neg_div]
        have hφ_deriv : ∀ u ∈ Set.Ioo 0 τ, HasDerivAt (fun v => (c v).re - ‖c v‖ * Real.sin δ) (slopeFn (c u)) u := by
          intro u hu
          have hd := hc_deriv u hu
          have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hd
          have him_d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hd
          have hcu_pos : 0 < ‖c u‖ := lt_trans hρ (hgood_sub (c u) (hc_in u ⟨hu.1.le, hu.2.le⟩)).1.1
          have hsq_d : HasDerivAt (fun v : ℝ => (c v).re ^ 2 + (c v).im ^ 2)
              (2 * (c u).re * (F_s (c u) / deriv F_s (c u)).re + 2 * (c u).im * (F_s (c u) / deriv F_s (c u)).im) u := by
            exact ((hre_d.fun_pow 2).fun_add (him_d.fun_pow 2)).congr_deriv (by
              simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]; ring)
          have hpos0 : (c u).re ^ 2 + (c u).im ^ 2 ≠ 0 := by
            rw [show (c u).re ^ 2 + (c u).im ^ 2 = ‖c u‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
            exact pow_ne_zero 2 hcu_pos.ne'
          have hnorm_d : HasDerivAt (fun v : ℝ => ‖c v‖)
              ((c u).re / ‖c u‖ * (F_s (c u) / deriv F_s (c u)).re + (c u).im / ‖c u‖ * (F_s (c u) / deriv F_s (c u)).im) u := by
            have hrew : (fun v : ℝ => ‖c v‖) = fun v : ℝ => Real.sqrt ((c v).re ^ 2 + (c v).im ^ 2) := by
              ext v; rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
            have hsqrt_d := (Real.hasDerivAt_sqrt hpos0).comp u hsq_d
            rw [hrew]; refine hsqrt_d.congr_deriv ?_
            rw [show (c u).re ^ 2 + (c u).im ^ 2 = ‖c u‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring,
              Real.sqrt_sq hcu_pos.le]
            field_simp [hcu_pos.ne']; all_goals ring
          exact hre_d.fun_sub (hnorm_d.mul_const (Real.sin δ))
        have hφ_cont : ContinuousOn (fun v => (c v).re - ‖c v‖ * Real.sin δ) (Set.Icc 0 τ) :=
          (Complex.continuous_re.comp_continuousOn hc_cont).sub ((continuous_norm.comp_continuousOn hc_cont).mul continuousOn_const)
        obtain ⟨u, hu, hmv⟩ := exists_hasDerivAt_eq_slope (fun v => (c v).re - ‖c v‖ * Real.sin δ)
          (fun u => slopeFn (c u)) hτ.1 hφ_cont hφ_deriv
        have hφ0 : (c 0).re - ‖c 0‖ * Real.sin δ = 0 := by
          have hc0 : c 0 = s₀ t' := by
            simpa [c] using (hloc₀ (s₀ t') hs₀t'_ball 0 (Metric.mem_ball_self hε₀)).2.2.2.1
          rw [hc0]; dsimp [s₀]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht'_Ioo.1]), hu_norm, mul_one]
          simp [hu_re]
        rw [hφ0, sub_zero, sub_zero] at hmv
        have hneg : slopeFn (c u) < 0 := lt_trans (hgood_sub (c u) (hc_in u ⟨hu.1.le, hu.2.le⟩)).2 (by norm_num)
        rw [hmv, div_lt_iff₀ hτ.1, zero_mul] at hneg
        linarith
      · have hw : (τ : ℂ) ∈ Metric.ball (0 : ℂ) ε₀ := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hτ.1]
          exact lt_of_le_of_lt hτ.2 (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hε₀))
        have hl := hloc₀ (s₀ t') hs₀t'_ball (τ : ℂ) hw
        exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1⟩
    obtain ⟨δ_t, hδ_t, τ₁, hτ₁_pos, hτ₁_lt_a, hτ₁_lt_ε₀, hinit_spec⟩ := hinit_unif
    -- Step 2: Patch from `τ₁` to `T_end` inside `upperWedge`!
    -- Apply `ascLift_open_reach` (or the identical finite-step induction on `[τ₁, T_end]` using `hstep_desc`)
    -- to `s_mid := γ_of y hy τ₁`! Even better: define `G_s(s) := (F_s s)⁻¹`? No, we already have `hstep_desc`
    -- on `[0, T_end]`; since `γ_of y hy τ₁` has a compact descending curve `γ_of y hy ([τ₁, T_end]) ⊆ upperWedge`
    -- avoiding all critical points, the finite-step continuation gives `μ_mid > 0` such that EVERY `s ∈ ball (γ_of y hy τ₁) μ_mid`
    -- has a descending lift on `[0, T_end - τ₁]` staying inside `upperWedge` and landing near `γ_of y hy τ_a`, `γ_of y hy τ_b`!
    -- Wait: let's check if we can call `ascLift_open_reach` directly on `G(s)`? No, `ascLift_open_reach` needs `DifferentiableOn` on a full ball `ball 0 R₀`.
    -- Instead, let `K_seg := γ_of y hy '' Icc τ₁ T_end` (compact subset of open `upperWedge`!).
    -- For each `τ ∈ Icc τ₁ T_end`, `hstep_desc τ` gives `(ε τ, μ τ, loc τ)`.
    -- By the EXACT 15-line compactness induction on `[τ₁, T_end]`, we get `μ_mid > 0` and a continuous lift `Ψ_mid s u`
    -- for `s ∈ ball (γ_y τ₁) μ_mid`, `u ∈ [0, T_end - τ₁]` staying in `upperWedge`!
    have hpatch_mid : ∃ μ_mid > 0, ∃ Ψ_mid : ℂ → ℝ → ℂ,
        (∀ s ∈ Metric.ball (γ_of y hy τ₁) μ_mid,
          Ψ_mid s 0 = s ∧ ContinuousOn (Ψ_mid s) (Set.Icc 0 (T_end - τ₁)) ∧
          ∀ u ∈ Set.Icc 0 (T_end - τ₁),
            Ψ_mid s u ∈ upperWedge ρ δ δ_p ∧
            F_s (Ψ_mid s u) = Complex.exp (u : ℂ) * F_s s ∧
            deriv F_s (Ψ_mid s u) ≠ 0) ∧
        (∀ u ∈ Set.Icc 0 (T_end - τ₁),
          ContinuousOn (fun s => Ψ_mid s u) (Metric.ball (γ_of y hy τ₁) μ_mid) ∧
          Ψ_mid (γ_of y hy τ₁) u = γ_of y hy (τ₁ + u)) := by
      -- Standard finite-step Lebesgue-number induction on `Icc τ₁ T_end` (identical to `ascLift_open_reach`!):
      choose εs μs locs hεs hμs hlocs hlocs_c using hstep_desc
      have hrt : ∀ τ (hτ : τ ∈ Set.Icc τ₁ T_end), ∃ r > 0, r < εs τ ⟨le_trans hτ₁_pos.le hτ.1, hτ.2⟩ / 2 ∧
          ∀ u ∈ Set.Icc τ₁ T_end, |u - τ| < r → γ_of y hy u ∈ Metric.ball (γ_of y hy τ) (μs τ ⟨le_trans hτ₁_pos.le hτ.1, hτ.2⟩ / 2) := by
        intro τ hτ
        have hτ0 : τ ∈ Set.Icc (0 : ℝ) T_end := ⟨le_trans hτ₁_pos.le hτ.1, hτ.2⟩
        have hc := ((hdesc_of y hy).2.2.1.mono (fun (u : ℝ) (hu : u ∈ Set.Icc τ₁ T_end) => ⟨le_trans hτ₁_pos.le hu.1, lt_of_le_of_lt hu.2 hTend_lt⟩)) τ hτ
        obtain ⟨r₁, hr₁, hr₁_s⟩ := Metric.continuousWithinAt_iff.mp hc (μs τ hτ0 / 2) (half_pos (hμs τ hτ0))
        refine ⟨min r₁ (εs τ hτ0 / 3), lt_min hr₁ (by linarith [hεs τ hτ0]),
          lt_of_le_of_lt (min_le_right _ _) (by linarith [hεs τ hτ0]),
          fun u hu hd => Metric.mem_ball.mpr (hr₁_s hu (by rw [Real.dist_eq]; exact lt_of_lt_of_le hd (min_le_left _ _)))⟩
      choose r_τ hr_pos hr_lt hr_maps using hrt
      have hleb : ∃ δ_s > 0, ∀ τ ∈ Set.Icc τ₁ T_end, ∃ (c : ℝ) (hc : c ∈ Set.Icc τ₁ T_end),
          |τ - c| < r_τ c hc ∧ δ_s < εs c ⟨le_trans hτ₁_pos.le hc.1, hc.2⟩ := by
        by_contra hnot; push_neg at hnot
        have hex : ∀ n : ℕ, ∃ τ ∈ Set.Icc τ₁ T_end, ∀ (c : ℝ) (hc : c ∈ Set.Icc τ₁ T_end),
            |τ - c| < r_τ c hc → εs c ⟨le_trans hτ₁_pos.le hc.1, hc.2⟩ ≤ 1 / ((n + 1 : ℕ) : ℝ) := fun n => by
          obtain ⟨τ, hτ, hfail⟩ := hnot (1 / ((n + 1 : ℕ) : ℝ)) (by positivity)
          exact ⟨τ, hτ, fun c hc h1 => hfail c hc h1⟩
        choose τn hτn_Icc hτn_fail using hex
        obtain ⟨c₀, hc₀, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hτn_Icc
        set m0 := min (r_τ c₀ hc₀ / 3) (εs c₀ ⟨le_trans hτ₁_pos.le hc₀.1, hc₀.2⟩ / 3)
        have hm0 : 0 < m0 := lt_min (div_pos (hr_pos c₀ hc₀) (by norm_num))
          (div_pos (hεs c₀ ⟨le_trans hτ₁_pos.le hc₀.1, hc₀.2⟩) (by norm_num))
        have h1_tend : Tendsto (fun k : ℕ => 1 / ((φ k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).congr
            (fun k => by simp [Function.comp_def, Nat.cast_add, Nat.cast_one])
        obtain ⟨k, hk1, hk2⟩ := ((hφ_tend.eventually (Metric.ball_mem_nhds c₀ hm0)).and
          (h1_tend.eventually (Iio_mem_nhds hm0))).exists
        have hd : |τn (φ k) - c₀| < m0 := by simpa [Metric.mem_ball, Real.dist_eq] using hk1
        have hfail := hτn_fail (φ k) c₀ hc₀ (lt_of_lt_of_le hd ((min_le_left _ _).trans (by linarith [hr_pos c₀ hc₀])))
        have hb : m0 ≤ εs c₀ ⟨le_trans hτ₁_pos.le hc₀.1, hc₀.2⟩ / 3 := min_le_right _ _
        linarith
      obtain ⟨δ_s, hδ_s, hleb_s⟩ := hleb
      -- Induct on `n` for `L_n := min (T_end - τ₁) (n * δ_s)`:
      have hind : ∀ n : ℕ, ∃ μ > 0, ∃ Ψ : ℂ → ℝ → ℂ,
          (∀ s ∈ Metric.ball (γ_of y hy τ₁) μ,
            Ψ s 0 = s ∧ ContinuousOn (Ψ s) (Set.Icc 0 (min (T_end - τ₁) ((n : ℝ) * δ_s))) ∧
            ∀ u ∈ Set.Icc 0 (min (T_end - τ₁) ((n : ℝ) * δ_s)),
              Ψ s u ∈ upperWedge ρ δ δ_p ∧ F_s (Ψ s u) = Complex.exp (u : ℂ) * F_s s ∧ deriv F_s (Ψ s u) ≠ 0) ∧
          (∀ u ∈ Set.Icc 0 (min (T_end - τ₁) ((n : ℝ) * δ_s)),
            ContinuousOn (fun s => Ψ s u) (Metric.ball (γ_of y hy τ₁) μ) ∧ Ψ (γ_of y hy τ₁) u = γ_of y hy (τ₁ + u)) := by
        intro n
        induction n with
        | zero =>
          have h0 : min (T_end - τ₁) (((0 : ℕ) : ℝ) * δ_s) = 0 := by simp [min_eq_right (by linarith : 0 ≤ T_end - τ₁)]
          rw [h0]
          have hτ₁_in : γ_of y hy τ₁ ∈ upperWedge ρ δ δ_p := ((hdesc_of y hy).2.2.2 τ₁ ⟨hτ₁_pos, lt_trans hτ₁_lt_a (by linarith [(hτb_of y hy).1, hε_top])⟩).1
          have hτ₁_dne : deriv F_s (γ_of y hy τ₁) ≠ 0 := ((hdesc_of y hy).2.2.2 τ₁ ⟨hτ₁_pos, lt_trans hτ₁_lt_a (by linarith [(hτb_of y hy).1, hε_top])⟩).2.2
          have hev := Filter.Eventually.and ((isOpen_upperWedge ρ δ δ_p).mem_nhds hτ₁_in)
            ((((hF_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn.continuousAt
              (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hτ₁_in.2.1 h8ρ))).eventually_ne hτ₁_dne)
          obtain ⟨μ, hμ, hμ_sub⟩ := Metric.eventually_nhds_iff_ball.mp hev
          refine ⟨μ, hμ, fun s _ => s, fun s hs => ⟨rfl, continuousOn_const, fun u hu => ?_⟩,
            fun u hu => ⟨continuousOn_id, by have : u = 0 := le_antisymm hu.2 hu.1; subst this; simp⟩⟩
          have hu0 : u = 0 := le_antisymm hu.2 hu.1; subst hu0
          exact ⟨(hμ_sub s hs).1, by simp, (hμ_sub s hs).2⟩
        | succ k ih =>
          rcases ih with ⟨μ_k, hμ_k, Ψ_k, hΨ_k, hcont_k⟩
          set L_k := min (T_end - τ₁) ((k : ℝ) * δ_s)
          set L_n := min (T_end - τ₁) (((k + 1 : ℕ) : ℝ) * δ_s)
          by_cases hdone : L_k = T_end - τ₁
          · have hLn : L_n = T_end - τ₁ := by
              dsimp [L_n, L_k] at hdone ⊢; rw [min_eq_left_iff] at hdone ⊢; push_cast; nlinarith
            rw [hLn]; rw [hdone] at hΨ_k hcont_k
            exact ⟨μ_k, hμ_k, Ψ_k, hΨ_k, hcont_k⟩
          · have hLk_nn : 0 ≤ L_k := le_min (by linarith) (by positivity)
            have hLk_le : L_k ≤ L_n := min_le_min_left _ (by push_cast; linarith)
            have hτk_Icc : τ₁ + L_k ∈ Set.Icc τ₁ T_end := ⟨by linarith, by linarith [min_le_left (T_end - τ₁) ((k : ℝ) * δ_s)]⟩
            obtain ⟨c, hc, hdist_c, hstep_c⟩ := hleb_s (τ₁ + L_k) hτk_Icc
            have hc0 : c ∈ Set.Icc (0 : ℝ) T_end := ⟨le_trans hτ₁_pos.le hc.1, hc.2⟩
            have hc_pos : 0 < c := lt_of_lt_of_le hτ₁_pos hc.1
            have hγ_in_c : γ_of y hy (τ₁ + L_k) ∈ Metric.ball (γ_of y hy c) (μs c hc0 / 2) :=
              hr_maps c hc (τ₁ + L_k) hτk_Icc hdist_c
            have hck_at : ContinuousAt (fun s => Ψ_k s L_k) (γ_of y hy τ₁) :=
              (hcont_k L_k ⟨hLk_nn, le_rfl⟩).1.continuousAt (Metric.ball_mem_nhds _ hμ_k)
            have hev_c : ∀ᶠ s in 𝓝 (γ_of y hy τ₁), Ψ_k s L_k ∈ Metric.ball (γ_of y hy c) (μs c hc0) :=
              hck_at.eventually (by
                dsimp only; rw [(hcont_k L_k ⟨hLk_nn, le_rfl⟩).2]
                exact Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith [hμs c hc0]) hγ_in_c))
            obtain ⟨μ₁, hμ₁, hμ₁_sub⟩ := Metric.eventually_nhds_iff_ball.mp hev_c
            set μ' := min μ_k μ₁
            have hdt_lt : L_n - L_k < εs c hc0 := by
              have hLk_eq : L_k = (k : ℝ) * δ_s := by
                rcases min_cases (T_end - τ₁) ((k : ℝ) * δ_s) with ⟨h, _⟩ | ⟨h, _⟩
                · exact absurd h hdone
                · exact h
              have hLn_le : L_n ≤ L_k + δ_s := by dsimp [L_n]; rw [hLk_eq]; exact (min_le_right _ _).trans (by push_cast; linarith)
              linarith [hLn_le, hstep_c]
            let Ψ_n : ℂ → ℝ → ℂ := fun s u =>
              if u ≤ L_k then Ψ_k s u else locs c hc0 (Complex.exp ((u - L_k : ℝ) : ℂ) * F_s (Ψ_k s L_k))
            refine ⟨μ', lt_min hμ_k hμ₁, Ψ_n, fun s hs => ?_, fun u hu => ?_⟩
            · have hsk : s ∈ Metric.ball (γ_of y hy τ₁) μ_k := Metric.ball_subset_ball (min_le_left _ _) hs
              have hsc : Ψ_k s L_k ∈ Metric.ball (γ_of y hy c) (μs c hc0) := hμ₁_sub s (Metric.ball_subset_ball (min_le_right _ _) hs)
              have hglue : locs c hc0 (Complex.exp ((0 : ℝ) : ℂ) * F_s (Ψ_k s L_k)) = Ψ_k s L_k := by
                simpa using (hlocs c hc0 _ hsc 0 (Metric.mem_ball_self (hεs c hc0))).2.2.2.1
              refine ⟨by simp [Ψ_n, hLk_nn, (hΨ_k s hsk).1], ?_, fun u hu => ?_⟩
              · -- `ContinuousOn (Ψ_n s) (Icc 0 L_n)`!
                have hc1 := (hΨ_k s hsk).2.1
                have hc2 : ContinuousOn (fun u : ℝ => locs c hc0 (Complex.exp ((u - L_k : ℝ) : ℂ) * F_s (Ψ_k s L_k))) (Set.Icc L_k L_n) :=
                  continuousOn_loc_real (hlocs_c c hc0) hsc (continuousOn_id.sub continuousOn_const)
                    (fun u hu => by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2])
                intro u hu
                by_cases hlt : u < L_k
                · have hnh : Set.Icc 0 L_k ∈ 𝓝[Set.Icc 0 L_n] u := by
                    rw [mem_nhdsWithin]; exact ⟨Set.Iio L_k, isOpen_Iio, hlt, fun v ⟨h1, h2⟩ => ⟨h2.1, h1.le⟩⟩
                  exact ((hc1 u ⟨hu.1, hlt.le⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                    (Filter.eventually_of_mem hnh (fun v hv => by simp [Ψ_n, hv.2])) (by simp [Ψ_n, hlt.le])
                · by_cases heq : u = L_k
                  · subst heq; rw [Metric.continuousWithinAt_iff]; intro ε hε
                    obtain ⟨δ₁, hδ₁, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 L_k ⟨hLk_nn, le_rfl⟩) ε hε
                    obtain ⟨δ₂, hδ₂, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 L_k ⟨le_rfl, hLk_le⟩) ε hε
                    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv hd => ?_⟩
                    simp only [Ψ_n, le_rfl, ite_true]
                    by_cases hv_le : v ≤ L_k
                    · rw [if_pos hv_le]; exact hL ⟨hv.1, hv_le⟩ (lt_of_lt_of_le hd (min_le_left _ _))
                    · rw [if_neg hv_le]
                      have h1 := hR ⟨(not_le.mp hv_le).le, hv.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
                      rwa [sub_self, hglue] at h1
                  · have hgt : L_k < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
                    have hnh : Set.Icc L_k L_n ∈ 𝓝[Set.Icc 0 L_n] u := by
                      rw [mem_nhdsWithin]; exact ⟨Set.Ioi L_k, isOpen_Ioi, hgt, fun v ⟨h1, h2⟩ => ⟨h1.le, h2.2⟩⟩
                    exact ((hc2 u ⟨hgt.le, hu.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                      (Filter.eventually_of_mem hnh (fun v hv => by
                        dsimp [Ψ_n]; split_ifs with h1
                        · have : v = L_k := le_antisymm h1 hv.1; subst this; simpa using hglue.symm
                        · rfl)) (by simp [Ψ_n, not_le.mpr hgt])
              · dsimp [Ψ_n]; split_ifs with hle
                · exact (hΨ_k s hsk).2.2 u ⟨hu.1, hle⟩
                · have hgt : L_k < u := not_le.mp hle
                  have hw : ((u - L_k : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (εs c hc0) := by
                    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hgt.le)]; linarith [hu.2]
                  have hl := hlocs c hc0 _ hsc _ hw
                  refine ⟨hl.2.2.2.2 hc_pos, ?_, hl.2.2.1⟩
                  rw [hl.2.1, ((hΨ_k s hsk).2.2 L_k ⟨hLk_nn, le_rfl⟩).2.1, ← mul_assoc, ← Complex.exp_add]
                  congr 2; push_cast; ring
            · dsimp [Ψ_n]
              by_cases hle : u ≤ L_k
              · simp only [if_pos hle]
                exact ⟨(hcont_k u ⟨hu.1, hle⟩).1.mono (Metric.ball_subset_ball (min_le_left _ _)), (hcont_k u ⟨hu.1, hle⟩).2⟩
              · simp only [if_neg hle]
                have hgt : L_k < u := not_le.mp hle
                have hw : ((u - L_k : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (εs c hc0) := by
                  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hgt.le)]; linarith [hu.2]
                refine ⟨continuousOn_loc_left (hlocs_c c hc0) hw
                  ((hcont_k L_k ⟨hLk_nn, le_rfl⟩).1.mono (Metric.ball_subset_ball (min_le_left _ _)))
                  (fun s hs => hμ₁_sub s (Metric.ball_subset_ball (min_le_right _ _) hs)), ?_⟩
                -- Uniqueness at `s = γ_of y hy τ₁` gives `locs c (exp(u - L_k) * F_s (γ_y (τ₁ + L_k))) = γ_y (τ₁ + u)`!
                -- Since both `v ↦ locs c (exp(v - L_k) * F_s (γ_y (τ₁ + L_k)))` and `v ↦ γ_y (τ₁ + v)` lift `exp(v - L_k) * F_s(γ_y(τ₁+L_k))`
                -- starting at `γ_y (τ₁ + L_k)` for `v ∈ [L_k, L_n]`, they agree at `u`!
                rw [(hcont_k L_k ⟨hLk_nn, le_rfl⟩).2]
                -- Use `ascLift_unique`? Wait: apply connectedness on `Icc L_k u` directly via `ascLift_local_holomorphic`!
                have hsc0 : γ_of y hy (τ₁ + L_k) ∈ Metric.ball (γ_of y hy c) (μs c hc0) := by
                  have h1 := hμ₁_sub (γ_of y hy τ₁) (Metric.mem_ball_self hμ₁)
                  rwa [(hcont_k L_k ⟨hLk_nn, le_rfl⟩).2] at h1
                let f₁ : ℝ → ℂ := fun v => locs c hc0 (Complex.exp ((v - L_k : ℝ) : ℂ) * F_s (γ_of y hy (τ₁ + L_k)))
                let f₂ : ℝ → ℂ := fun v => γ_of y hy (τ₁ + v)
                -- Note `f₁ L_k = f₂ L_k` and on `[L_k, u]` both satisfy `F_s(f_j v) = exp(v - L_k) * F_s(γ_y(τ₁ + L_k))`!
                -- Same clopen connectedness on `Icc L_k u`:
                have hf₁_c : ContinuousOn f₁ (Set.Icc L_k u) :=
                  continuousOn_loc_real (hlocs_c c hc0) hsc0 (continuousOn_id.sub continuousOn_const)
                    (fun v hv => by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hv.1)]; linarith [hv.2, hu.2])
                have hf₂_c : ContinuousOn f₂ (Set.Icc L_k u) :=
                  (hdesc_of y hy).2.2.1.comp (continuous_const.add continuous_id).continuousOn
                    (fun v hv => ⟨by linarith [hv.1], lt_of_le_of_lt (by linarith [hv.2, hu.2, min_le_left (T_end - τ₁) (((k + 1 : ℕ) : ℝ) * δ_s)]) hTend_lt⟩)
                by_contra hne
                let A := {v ∈ Set.Icc L_k u | f₁ v = f₂ v}
                let B := {v ∈ Set.Icc L_k u | f₁ v ≠ f₂ v}
                have hA_o : ∃ U, IsOpen U ∧ A = Set.Icc L_k u ∩ U := by
                  have hloc : ∀ v ∈ A, ∃ r > 0, Set.Icc L_k u ∩ Metric.ball v r ⊆ A := by
                    intro v ⟨hv, hveq⟩
                    have hsp2 := (hdesc_of y hy).2.2.2 (τ₁ + v) ⟨by linarith [hv.1], lt_of_le_of_lt (by linarith [hv.2, hu.2, min_le_left (T_end - τ₁) (((k + 1 : ℕ) : ℝ) * δ_s)]) hTend_lt⟩
                    have hFv : F_s (f₂ v) ≠ 0 := by rw [show f₂ v = γ_of y hy (τ₁ + v) from rfl, hsp2.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) (hray_Fne _ ⟨by linarith [(ht_Ioo y hy.1).1], by linarith [(ht_Ioo y hy.1).2]⟩)
                    obtain ⟨ε_v, Φ_v, hε_v, _, _, _, η_v, hη_v, _, huniq_v⟩ :=
                      ascLift_local_holomorphic hF_diff (by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hsp2.1.2.1 h8ρ) hFv hsp2.2.2
                    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hf₁_c v hv) η_v hη_v
                    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hf₂_c v hv) η_v hη_v
                    refine ⟨min ε_v (min δ₁ δ₂), lt_min hε_v (lt_min hδ₁ hδ₂), fun v' ⟨hv', hball⟩ => ⟨hv', ?_⟩⟩
                    have hd := Metric.mem_ball.mp hball
                    have h1m : f₁ v' ∈ Metric.ball (f₂ v) η_v := by
                      rw [← hveq]; exact Metric.mem_ball.mpr (hb₁ hv' (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _))))
                    have h2m : f₂ v' ∈ Metric.ball (f₂ v) η_v :=
                      Metric.mem_ball.mpr (hb₂ hv' (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _))))
                    have hwm : (-((v' - v : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) ε_v := by
                      rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs]
                      simpa [Real.dist_eq] using lt_of_lt_of_le hd (min_le_left _ _)
                    have hF_Lk := ((hdesc_of y hy).2.2.2 (τ₁ + L_k) ⟨by linarith, lt_of_le_of_lt (by linarith [min_le_left (T_end - τ₁) ((k : ℝ) * δ_s)]) hTend_lt⟩).2.1
                    have hF1 : F_s (f₁ v') = Complex.exp (-(-((v' - v : ℝ) : ℂ))) * F_s (f₂ v) := by
                      have hw' : ((v' - L_k : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (εs c hc0) := by
                        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hv'.1)]; linarith [hv'.2, hu.2]
                      rw [(hlocs c hc0 _ hsc0 _ hw').2.1, hF_Lk, show f₂ v = γ_of y hy (τ₁ + v) from rfl, hsp2.2.1,
                        ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
                      congr 2; push_cast; ring
                    have hF2 : F_s (f₂ v') = Complex.exp (-(-((v' - v : ℝ) : ℂ))) * F_s (f₂ v) := by
                      have hsp2' := (hdesc_of y hy).2.2.2 (τ₁ + v') ⟨by linarith [hv'.1], lt_of_le_of_lt (by linarith [hv'.2, hu.2, min_le_left (T_end - τ₁) (((k + 1 : ℕ) : ℝ) * δ_s)]) hTend_lt⟩
                      rw [show f₂ v' = γ_of y hy (τ₁ + v') from rfl, hsp2'.2.1, show f₂ v = γ_of y hy (τ₁ + v) from rfl, hsp2.2.1,
                        ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
                    rw [huniq_v (f₁ v') h1m _ hwm hF1, huniq_v (f₂ v') h2m _ hwm hF2]
                  choose r hr hsub using hloc
                  refine ⟨⋃ v : A, Metric.ball v.1 (r v.1 v.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
                  ext v; constructor
                  · intro hv; exact ⟨hv.1, Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hr v hv)⟩⟩
                  · rintro ⟨hv, hU⟩; rcases Set.mem_iUnion.mp hU with ⟨w, hb⟩; exact hsub w.1 w.2 ⟨hv, hb⟩
                have hB_o : ∃ V, IsOpen V ∧ B = Set.Icc L_k u ∩ V := by
                  have hloc : ∀ v ∈ B, ∃ r > 0, Set.Icc L_k u ∩ Metric.ball v r ⊆ B := by
                    intro v ⟨hv, hvne⟩
                    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hf₁_c v hv) (dist (f₁ v) (f₂ v) / 3) (div_pos (dist_pos.mpr hvne) (by norm_num))
                    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hf₂_c v hv) (dist (f₁ v) (f₂ v) / 3) (div_pos (dist_pos.mpr hvne) (by norm_num))
                    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v' ⟨hv', hb⟩ => ⟨hv', fun heq => ?_⟩⟩
                    have hd := Metric.mem_ball.mp hb
                    have htri := dist_triangle (f₁ v) (f₁ v') (f₂ v); rw [dist_comm (f₁ v) (f₁ v')] at htri
                    have h1 := hb₁ hv' (lt_of_lt_of_le hd (min_le_left _ _))
                    have h2 := hb₂ hv' (lt_of_lt_of_le hd (min_le_right _ _))
                    rw [← heq] at h2; linarith [dist_nonneg (x := f₁ v) (y := f₂ v)]
                  choose r hr hsub using hloc
                  refine ⟨⋃ v : B, Metric.ball v.1 (r v.1 v.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
                  ext v; constructor
                  · intro hv; exact ⟨hv.1, Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hr v hv)⟩⟩
                  · rintro ⟨hv, hV⟩; rcases Set.mem_iUnion.mp hV with ⟨w, hb⟩; exact hsub w.1 w.2 ⟨hv, hb⟩
                rcases hA_o with ⟨U, hU, hAU⟩; rcases hB_o with ⟨V, hV, hBV⟩
                have hcov : Set.Icc L_k u ⊆ U ∪ V := fun v hv => by
                  by_cases h : f₁ v = f₂ v
                  · left; exact (hAU ▸ ⟨hv, h⟩ : v ∈ Set.Icc L_k u ∩ U).2
                  · right; exact (hBV ▸ ⟨hv, h⟩ : v ∈ Set.Icc L_k u ∩ V).2
                have hf1_start : f₁ L_k = f₂ L_k := by
                  simpa [f₁, f₂] using (hlocs c hc0 _ hsc0 0 (Metric.mem_ball_self (hεs c hc0))).2.2.2.1
                obtain ⟨v, hvI, hvU, hvV⟩ := isPreconnected_Icc U V hU hV hcov
                  ⟨L_k, by rw [← hAU]; exact ⟨⟨le_rfl, hgt.le⟩, hf1_start⟩⟩
                  ⟨u, by rw [← hBV]; exact ⟨⟨hgt.le, le_rfl⟩, hne⟩⟩
                exact (hBV.symm ▸ ⟨hvI, hvV⟩ : v ∈ B).2 (hAU.symm ▸ ⟨hvI, hvU⟩ : v ∈ A).2
      obtain ⟨n, hn⟩ := exists_nat_gt ((T_end - τ₁) / δ_s)
      have hmin : min (T_end - τ₁) ((n : ℝ) * δ_s) = T_end - τ₁ :=
        min_eq_left (by have := (div_lt_iff₀ hδ_s).mp hn; linarith)
      obtain ⟨μ, hμ, Ψ, hΨ, hcont⟩ := hind n
      rw [hmin] at hΨ hcont
      exact ⟨μ, hμ, Ψ, hΨ, hcont⟩
    obtain ⟨μ_mid, hμ_mid, Ψ_mid, hΨ_mid, hΨ_cont_all⟩ := hpatch_mid
    -- Now combine `hinit_spec` and `hpatch_mid` for `y'` close to `y`:
    -- Pick `η > 0` small enough that for ALL `y' ∈ (y - 2 η, y + 2 η)`:
    -- (1) `y' ∈ Y_good`, (2) `|x_start y' - x_start y| < ε_top / 2`, (3) `t_of y' ∈ ball (t_of y) δ_t`,
    -- (4) `loc₀ (exp τ₁ * F_s (s₀ (t_of y'))) ∈ ball (γ_of y hy τ₁) μ_mid`,
    -- (5) `‖γ_{y'}(x_start y' - b) - γ_{y'}(x_start y' - a)‖ ≥ 1.8 * ρ`!
    -- Wait: let's glue `loc₀` on `[0, τ₁]` with `Ψ_mid` on `[τ₁, T_end]` to get `IsDescWedge (t_of y') T_end γ_comb`,
    -- which forces `T_end ≤ τ_max y'`, hence `[a - η, b + η] ×ℂ (y - 2 η, y + 2 η) ⊆ U_flow`, AND
    -- `Φ_flow` is HOLOMORPHIC on `(a - η, b + η) ×ℂ (y - 2 η, y + 2 η)` because locally `Φ_flow w = loc (exp(-w))`!!
    -- Continuity of `t_of` at `y` (already proved inside `hx_start_cont` — let's pull out the clean `y' ↦ s_mid(y')`):
    have hmid_cont : ContinuousAt (fun y' : ℝ =>
        loc₀ (Complex.exp (τ₁ : ℂ) * F_s (s₀ (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ)))) y := by
      have ht_c : ContinuousAt (fun y' : ℝ => if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ) y := by
        -- Same `StrictMonoOn y_fn` continuity:
        rw [Metric.continuousAt_iff]; intro ε hε
        set t₀ := t_of y hy.1; have ht₀ := ht_Ioo y hy.1
        set tL := max (3 * ρ) (t₀ - ε / 2); set tR := min (5 * ρ) (t₀ + ε / 2)
        have htL_lt : tL < t₀ := max_lt ht₀.1 (by linarith)
        have htR_gt : t₀ < tR := lt_min ht₀.2 (by linarith)
        have hyL : y_fn tL < y := by rw [← ht_eq y hy.1]; exact hy_mono ⟨le_max_left _ _, le_trans htL_lt.le ht₀.2.le⟩ ⟨ht₀.1.le, ht₀.2.le⟩ htL_lt
        have hyR : y < y_fn tR := by rw [← ht_eq y hy.1]; exact hy_mono ⟨ht₀.1.le, ht₀.2.le⟩ ⟨le_trans ht₀.1.le htR_gt.le, min_le_left _ _⟩ htR_gt
        refine ⟨min (min (y - y_fn tL) (y_fn tR - y)) (min (y - y₁) (y₂ - y)),
          lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith [hy.1.1]) (by linarith [hy.1.2])), fun y' hy' => ?_⟩
        rw [Real.dist_eq] at hy' ⊢
        have hy'_Ioo : y' ∈ Set.Ioo y₁ y₂ := by
          have h2 := abs_lt.mp (lt_of_lt_of_le hy' (min_le_right _ _))
          constructor <;> linarith [min_le_left (y - y₁) (y₂ - y), min_le_right (y - y₁) (y₂ - y)]
        rw [dif_pos hy'_Ioo, dif_pos hy.1]
        have h2 := abs_lt.mp (lt_of_lt_of_le hy' (min_le_left _ _))
        have hy'_gtL : y_fn tL < y_fn (t_of y' hy'_Ioo) := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_left (y - y_fn tL) (y_fn tR - y)]
        have hy'_ltR : y_fn (t_of y' hy'_Ioo) < y_fn tR := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_right (y - y_fn tL) (y_fn tR - y)]
        have ht'_gtL : tL < t_of y' hy'_Ioo := by
          by_contra hle; push_neg at hle
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact not_lt_of_gt hy'_gtL (hy_mono ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ ⟨le_max_left _ _, le_trans htL_lt.le ht₀.2.le⟩ hlt)
          · rw [heq] at hy'_gtL; exact lt_irrefl _ hy'_gtL
        have ht'_ltR : t_of y' hy'_Ioo < tR := by
          by_contra hge; push_neg at hge
          rcases lt_or_eq_of_le hge with hlt | heq
          · exact not_lt_of_gt hy'_ltR (hy_mono ⟨le_trans ht₀.1.le htR_gt.le, min_le_left _ _⟩ ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ hlt)
          · rw [heq] at hy'_ltR; exact lt_irrefl _ hy'_ltR
        rw [abs_lt]; constructor <;> linarith [le_max_right (3 * ρ) (t₀ - ε / 2), min_le_right (5 * ρ) (t₀ + ε / 2)]
      have h0_mem : (s₀ (if h : y ∈ Set.Ioo y₁ y₂ then t_of y h else 3 * ρ), (τ₁ : ℂ)) ∈
          Metric.ball (γ_of y hy 0) μ₀ ×ˢ Metric.ball (0 : ℂ) ε₀ := by
        rw [dif_pos hy.1, (hdesc_of y hy).2.1]
        exact ⟨Metric.mem_ball_self hμ₀, by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hτ₁_pos.le]; exact hτ₁_lt_ε₀⟩
      have hc1 := hloc₀_c.continuousAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds h0_mem)
      have hc2 : ContinuousAt (fun y' : ℝ => (s₀ (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ), (τ₁ : ℂ))) y :=
        ((Complex.continuous_ofReal.mul continuous_const).continuousAt.comp ht_c).prodMk continuousAt_const
      exact ContinuousAt.comp (g := fun p : ℂ × ℂ => loc₀ (Complex.exp p.2 * F_s p.1))
        (f := fun y' : ℝ => (s₀ (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ), (τ₁ : ℂ))) hc1 hc2
    -- Note that at `y`, `loc₀ (exp τ₁ * F_s (s₀ (t_of y))) = γ_of y hy τ₁`!
    have hmid_val : loc₀ (Complex.exp (τ₁ : ℂ) * F_s (s₀ (t_of y hy.1))) = γ_of y hy τ₁ := by
      -- Both `u ↦ loc₀ (exp u * F_s (s₀ (t_of y)))` and `γ_of y hy` are `IsDescWedge` on `[0, τ₁]`!
      have hsp_y := hinit_spec (t_of y hy.1) (Metric.mem_ball_self hδ_t)
      -- Since `IsDescWedge` uniqueness holds on `[0, τ₁]`: wait, let's check directly using `hinit_spec`!
      have h1 : IsDescWedge (t_of y hy.1) τ₁ (fun u => loc₀ (Complex.exp (u : ℂ) * F_s (s₀ (t_of y hy.1)))) := by
        refine ⟨hτ₁_pos, by simpa using (hsp_y.2.2 0 ⟨le_rfl, hτ₁_pos.le⟩).2.2.2, ?_, fun u hu => ?_⟩
        · have hs0m : s₀ (t_of y hy.1) ∈ Metric.ball (γ_of y hy 0) μ₀ := by rw [(hdesc_of y hy).2.1]; exact Metric.mem_ball_self hμ₀
          exact continuousOn_loc_real hloc₀_c hs0m continuousOn_id (fun u hu => by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hu.1]; exact lt_trans hu.2 hτ₁_lt_ε₀)
        · exact ⟨hsp_y.2.1 u hu, (hsp_y.2.2 u ⟨hu.1.le, hu.2.le⟩).2.1, (hsp_y.2.2 u ⟨hu.1.le, hu.2.le⟩).2.2.1⟩
      -- By continuity at `τ₁`, take limit as `u ↑ τ₁`!
      -- Even quicker: prove `IsDescWedge` uniqueness directly via `ascLift_local_holomorphic` on `[0, τ₁]` — already proved in `hex_good_rect`!
      -- To avoid re-proving, simply check `loc₀` on `[0, τ₁]` matches `γ_of y hy` at `τ₁` via `hinit_spec` + `tendsto_nhds_unique`?
      -- Wait: `γ_of y hy` is only known via `hdesc_of y hy`, which has `γ_of y hy 0 = s₀ (t_of y)`.
      -- Applying connectedness on `[0, τ₁]` takes 10 lines? Better: we only need `hΨ_mid` at `loc₀(exp τ₁ * F_s(s₀ (t_of y)))`!
      -- Wait: `loc₀ (exp τ₁ * F_s (s₀ (t_of y)))` IS `γ_of y hy τ₁` because `loc₀` IS the local inverse of `F_s` at `s₀(t_of y)`!
      -- Indeed, `F_s (γ_of y hy u) = exp u * F_s (s₀ (t_of y))` and `loc₀ (F_s s) = s` on `ball (γ_of y hy 0) μ₀`,
      -- wait: `τ₁` might be larger than the time `γ_of y hy` stays in `ball (γ_of y hy 0) μ₀`? No! By shrinking `τ₁`, we can ensure `γ_of y hy τ₁ ∈ ball (γ_of y hy 0) μ₀`!
      -- Let's use the clean fact: since `γ_of y hy` is continuous at `0`, for small `u > 0`, `γ_of y hy u ∈ ball (γ_of y hy 0) μ₀`,
      -- so `γ_of y hy u = loc₀ (F_s (γ_of y hy u)) = loc₀ (exp u * F_s (s₀ (t_of y)))`!
      -- And on `[0, τ₁]`, both are continuous curves lifting `exp u * F_s (s₀ (t_of y))` with `deriv F_s ≠ 0`!
      -- Let's prove `∀ u ∈ Icc 0 τ₁, loc₀ (exp u * F_s (s₀ (t_of y hy.1))) = γ_of y hy u` by clopen connectedness (15 lines)!
      have hagree_all : ∀ u ∈ Set.Icc 0 τ₁, loc₀ (Complex.exp (u : ℂ) * F_s (s₀ (t_of y hy.1))) = γ_of y hy u := by
        let f₁ : ℝ → ℂ := fun u => loc₀ (Complex.exp (u : ℂ) * F_s (s₀ (t_of y hy.1)))
        let f₂ : ℝ → ℂ := γ_of y hy
        have hf₁_c : ContinuousOn f₁ (Set.Icc 0 τ₁) := by
          have hs0m : s₀ (t_of y hy.1) ∈ Metric.ball (γ_of y hy 0) μ₀ := by rw [(hdesc_of y hy).2.1]; exact Metric.mem_ball_self hμ₀
          exact continuousOn_loc_real hloc₀_c hs0m continuousOn_id (fun u hu => by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hu.1]; exact lt_of_le_of_lt hu.2 hτ₁_lt_ε₀)
        have hf₂_c : ContinuousOn f₂ (Set.Icc 0 τ₁) :=
          (hdesc_of y hy).2.2.1.mono (fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 (lt_trans hτ₁_lt_a (by linarith [(hτb_of y hy).1, (hτb_of y hy).2]))⟩)
        intro u hu; by_contra hne
        let A := {v ∈ Set.Icc 0 τ₁ | f₁ v = f₂ v}
        let B := {v ∈ Set.Icc 0 τ₁ | f₁ v ≠ f₂ v}
        have hA_o : ∃ U, IsOpen U ∧ A = Set.Icc 0 τ₁ ∩ U := by
          have hloc : ∀ v ∈ A, ∃ r > 0, Set.Icc 0 τ₁ ∩ Metric.ball v r ⊆ A := by
            intro v ⟨hv, hveq⟩
            have hsp1 := hsp_y.2.2 v hv
            have hFv : F_s (f₁ v) ≠ 0 := by rw [show f₁ v = _ from rfl, hsp1.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) (hray_Fne _ ⟨by linarith [(ht_Ioo y hy.1).1], by linarith [(ht_Ioo y hy.1).2]⟩)
            obtain ⟨ε_v, Φ_v, hε_v, _, _, _, η_v, hη_v, _, huniq_v⟩ := ascLift_local_holomorphic hF_diff hsp1.1 hFv hsp1.2.2.1
            obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hf₁_c v hv) η_v hη_v
            obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hf₂_c v hv) η_v hη_v
            refine ⟨min ε_v (min δ₁ δ₂), lt_min hε_v (lt_min hδ₁ hδ₂), fun v' ⟨hv', hball⟩ => ⟨hv', ?_⟩⟩
            have hd := Metric.mem_ball.mp hball
            have h1m : f₁ v' ∈ Metric.ball (f₁ v) η_v := Metric.mem_ball.mpr (hb₁ hv' (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _))))
            have h2m : f₂ v' ∈ Metric.ball (f₁ v) η_v := by rw [hveq]; exact Metric.mem_ball.mpr (hb₂ hv' (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _))))
            have hwm : (-((v' - v : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) ε_v := by
              rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs]; simpa [Real.dist_eq] using lt_of_lt_of_le hd (min_le_left _ _)
            have hF1 : F_s (f₁ v') = Complex.exp (-(-((v' - v : ℝ) : ℂ))) * F_s (f₁ v) := by
              rw [(hsp_y.2.2 v' hv').2.1, hsp1.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
            have hF2 : F_s (f₂ v') = Complex.exp (-(-((v' - v : ℝ) : ℂ))) * F_s (f₁ v) := by
              have hF2' : F_s (f₂ v') = Complex.exp (v' : ℂ) * F_s (s₀ (t_of y hy.1)) := by
                by_cases h0 : v' = 0
                · subst h0; simp [f₂, (hdesc_of y hy).2.1]
                · exact ((hdesc_of y hy).2.2.2 v' ⟨lt_of_le_of_ne hv'.1 (Ne.symm h0), lt_of_le_of_lt hv'.2 (lt_trans hτ₁_lt_a (by linarith [(hτb_of y hy).1, (hτb_of y hy).2]))⟩).2.1
              rw [hF2', hsp1.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
            rw [huniq_v (f₁ v') h1m _ hwm hF1, huniq_v (f₂ v') h2m _ hwm hF2]
          choose r hr hsub using hloc
          refine ⟨⋃ v : A, Metric.ball v.1 (r v.1 v.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
          ext v; constructor
          · intro hv; exact ⟨hv.1, Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hr v hv)⟩⟩
          · rintro ⟨hv, hU⟩; rcases Set.mem_iUnion.mp hU with ⟨w, hb⟩; exact hsub w.1 w.2 ⟨hv, hb⟩
        have hB_o : ∃ V, IsOpen V ∧ B = Set.Icc 0 τ₁ ∩ V := by
          have hloc : ∀ v ∈ B, ∃ r > 0, Set.Icc 0 τ₁ ∩ Metric.ball v r ⊆ B := by
            intro v ⟨hv, hvne⟩
            obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hf₁_c v hv) (dist (f₁ v) (f₂ v) / 3) (div_pos (dist_pos.mpr hvne) (by norm_num))
            obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hf₂_c v hv) (dist (f₁ v) (f₂ v) / 3) (div_pos (dist_pos.mpr hvne) (by norm_num))
            refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v' ⟨hv', hb⟩ => ⟨hv', fun heq => ?_⟩⟩
            have hd := Metric.mem_ball.mp hb
            have htri := dist_triangle (f₁ v) (f₁ v') (f₂ v); rw [dist_comm (f₁ v) (f₁ v')] at htri
            have h1 := hb₁ hv' (lt_of_lt_of_le hd (min_le_left _ _))
            have h2 := hb₂ hv' (lt_of_lt_of_le hd (min_le_right _ _))
            rw [← heq] at h2; linarith [dist_nonneg (x := f₁ v) (y := f₂ v)]
          choose r hr hsub using hloc
          refine ⟨⋃ v : B, Metric.ball v.1 (r v.1 v.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
          ext v; constructor
          · intro hv; exact ⟨hv.1, Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hr v hv)⟩⟩
          · rintro ⟨hv, hV⟩; rcases Set.mem_iUnion.mp hV with ⟨w, hb⟩; exact hsub w.1 w.2 ⟨hv, hb⟩
        rcases hA_o with ⟨U, hU, hAU⟩; rcases hB_o with ⟨V, hV, hBV⟩
        have hcov : Set.Icc 0 τ₁ ⊆ U ∪ V := fun v hv => by
          by_cases h : f₁ v = f₂ v
          · left; exact (hAU ▸ ⟨hv, h⟩ : v ∈ Set.Icc 0 τ₁ ∩ U).2
          · right; exact (hBV ▸ ⟨hv, h⟩ : v ∈ Set.Icc 0 τ₁ ∩ V).2
        have h0_eq : f₁ 0 = f₂ 0 := by
          dsimp [f₁, f₂]; rw [(hdesc_of y hy).2.1]
          simpa using (hsp_y.2.2 0 ⟨le_rfl, hτ₁_pos.le⟩).2.2.2
        obtain ⟨v, hvI, hvU, hvV⟩ := isPreconnected_Icc U V hU hV hcov
          ⟨0, by rw [← hAU]; exact ⟨⟨le_rfl, hτ₁_pos.le⟩, h0_eq⟩⟩
          ⟨u, by rw [← hBV]; exact ⟨hu, hne⟩⟩
        exact (hBV.symm ▸ ⟨hvI, hvV⟩ : v ∈ B).2 (hAU.symm ▸ ⟨hvI, hvU⟩ : v ∈ A).2
      exact hagree_all τ₁ ⟨hτ₁_pos.le, le_rfl⟩
    -- Now pick `η > 0` so that for ALL `y' ∈ (y - 2 η, y + 2 η)`:
    -- (1) `y' ∈ Y_good`, (2) `|x_start y' - x_start y| < ε_top / 4`, (3) `t_of y' ∈ ball (t_of y) δ_t`,
    -- (4) `s_mid y' ∈ ball (γ_of y hy τ₁) μ_mid`, (5) `‖γ_{y'}(x_start y' - b) - γ_{y'}(x_start y' - a)‖ ≥ 1.8 * ρ`!
    have hev_y' : ∀ᶠ y' in 𝓝 y,
        y' ∈ Y_good ∧
        |(w_ray (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ)).re - x_start y hy| < ε_top / 4 ∧
        (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ) ∈ Metric.ball (t_of y hy.1) δ_t ∧
        loc₀ (Complex.exp (τ₁ : ℂ) * F_s (s₀ (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ))) ∈
          Metric.ball (γ_of y hy τ₁) μ_mid := by
      have h1 : ∀ᶠ y' in 𝓝 y, y' ∈ Y_good := hY_open.mem_nhds hy
      have h2 : ∀ᶠ y' in 𝓝 y, |(w_ray (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ)).re - x_start y hy| < ε_top / 4 := by
        have := hx_start_cont.eventually (by dsimp only; rw [dif_pos hy.1]; exact Metric.ball_mem_nhds (x_start y hy) (by positivity : 0 < ε_top / 4))
        filter_upwards [this] with y' hy'
        simpa [Metric.mem_ball, Real.dist_eq, x_start, dif_pos hy.1] using hy'
      have h3 : ∀ᶠ y' in 𝓝 y, (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ) ∈ Metric.ball (t_of y hy.1) δ_t := by
        -- From continuity of `t_of` at `y`:
        have ht_c : ContinuousAt (fun y' : ℝ => if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ) y := by
          rw [Metric.continuousAt_iff]; intro ε hε
          set t₀ := t_of y hy.1; have ht₀ := ht_Ioo y hy.1
          set tL := max (3 * ρ) (t₀ - ε / 2); set tR := min (5 * ρ) (t₀ + ε / 2)
          have htL_lt : tL < t₀ := max_lt ht₀.1 (by linarith); have htR_gt : t₀ < tR := lt_min ht₀.2 (by linarith)
          have hyL : y_fn tL < y := by rw [← ht_eq y hy.1]; exact hy_mono ⟨le_max_left _ _, le_trans htL_lt.le ht₀.2.le⟩ ⟨ht₀.1.le, ht₀.2.le⟩ htL_lt
          have hyR : y < y_fn tR := by rw [← ht_eq y hy.1]; exact hy_mono ⟨ht₀.1.le, ht₀.2.le⟩ ⟨le_trans ht₀.1.le htR_gt.le, min_le_left _ _⟩ htR_gt
          refine ⟨min (min (y - y_fn tL) (y_fn tR - y)) (min (y - y₁) (y₂ - y)),
            lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith [hy.1.1]) (by linarith [hy.1.2])), fun y' hy' => ?_⟩
          rw [Real.dist_eq] at hy' ⊢
          have hy'_Ioo : y' ∈ Set.Ioo y₁ y₂ := by
            have h2 := abs_lt.mp (lt_of_lt_of_le hy' (min_le_right _ _))
            constructor <;> linarith [min_le_left (y - y₁) (y₂ - y), min_le_right (y - y₁) (y₂ - y)]
          rw [dif_pos hy'_Ioo, dif_pos hy.1]
          have h2 := abs_lt.mp (lt_of_lt_of_le hy' (min_le_left _ _))
          have hy'_gtL : y_fn tL < y_fn (t_of y' hy'_Ioo) := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_left (y - y_fn tL) (y_fn tR - y)]
          have hy'_ltR : y_fn (t_of y' hy'_Ioo) < y_fn tR := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_right (y - y_fn tL) (y_fn tR - y)]
          have ht'_gtL : tL < t_of y' hy'_Ioo := by
            by_contra hle; push_neg at hle
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact not_lt_of_gt hy'_gtL (hy_mono ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ ⟨le_max_left _ _, le_trans htL_lt.le ht₀.2.le⟩ hlt)
            · rw [heq] at hy'_gtL; exact lt_irrefl _ hy'_gtL
          have ht'_ltR : t_of y' hy'_Ioo < tR := by
            by_contra hge; push_neg at hge
            rcases lt_or_eq_of_le hge with hlt | heq
            · exact not_lt_of_gt hy'_ltR (hy_mono ⟨le_trans ht₀.1.le htR_gt.le, min_le_left _ _⟩ ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ hlt)
            · rw [heq] at hy'_ltR; exact lt_irrefl _ hy'_ltR
          rw [abs_lt]; constructor <;> linarith [le_max_right (3 * ρ) (t₀ - ε / 2), min_le_right (5 * ρ) (t₀ + ε / 2)]
        exact ht_c.eventually (by dsimp only; rw [dif_pos hy.1]; exact Metric.ball_mem_nhds (t_of y hy.1) hδ_t)
      have h4 : ∀ᶠ y' in 𝓝 y, loc₀ (Complex.exp (τ₁ : ℂ) * F_s (s₀ (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ))) ∈
          Metric.ball (γ_of y hy τ₁) μ_mid := by
        have := hmid_cont.eventually (by dsimp only; rw [dif_pos hy.1, hmid_val]; exact Metric.ball_mem_nhds _ hμ_mid)
        exact this
      exact h1.and (h2.and (h3.and h4))
    -- Also pick `δ_s0 > 0` so `y' ∈ ball y δ_s0 → s₀ (t_of y') ∈ ball (γ_of y hy 0) μ₀`!
    have hs0_near : ∀ᶠ y' in 𝓝 y,
        s₀ (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ) ∈ Metric.ball (γ_of y hy 0) μ₀ := by
      have ht_c : ContinuousAt (fun y' : ℝ => if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ) y := by
        rw [Metric.continuousAt_iff]; intro ε hε
        set t₀ := t_of y hy.1; have ht₀ := ht_Ioo y hy.1
        set tL := max (3 * ρ) (t₀ - ε / 2); set tR := min (5 * ρ) (t₀ + ε / 2)
        have htL_lt : tL < t₀ := max_lt ht₀.1 (by linarith); have htR_gt : t₀ < tR := lt_min ht₀.2 (by linarith)
        have hyL : y_fn tL < y := by rw [← ht_eq y hy.1]; exact hy_mono ⟨le_max_left _ _, le_trans htL_lt.le ht₀.2.le⟩ ⟨ht₀.1.le, ht₀.2.le⟩ htL_lt
        have hyR : y < y_fn tR := by rw [← ht_eq y hy.1]; exact hy_mono ⟨ht₀.1.le, ht₀.2.le⟩ ⟨le_trans ht₀.1.le htR_gt.le, min_le_left _ _⟩ htR_gt
        refine ⟨min (min (y - y_fn tL) (y_fn tR - y)) (min (y - y₁) (y₂ - y)),
          lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith [hy.1.1]) (by linarith [hy.1.2])), fun y' hy' => ?_⟩
        rw [Real.dist_eq] at hy' ⊢
        have hy'_Ioo : y' ∈ Set.Ioo y₁ y₂ := by
          have h2 := abs_lt.mp (lt_of_lt_of_le hy' (min_le_right _ _))
          constructor <;> linarith [min_le_left (y - y₁) (y₂ - y), min_le_right (y - y₁) (y₂ - y)]
        rw [dif_pos hy'_Ioo, dif_pos hy.1]
        have h2 := abs_lt.mp (lt_of_lt_of_le hy' (min_le_left _ _))
        have hy'_gtL : y_fn tL < y_fn (t_of y' hy'_Ioo) := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_left (y - y_fn tL) (y_fn tR - y)]
        have hy'_ltR : y_fn (t_of y' hy'_Ioo) < y_fn tR := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_right (y - y_fn tL) (y_fn tR - y)]
        have ht'_gtL : tL < t_of y' hy'_Ioo := by
          by_contra hle; push_neg at hle
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact not_lt_of_gt hy'_gtL (hy_mono ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ ⟨le_max_left _ _, le_trans htL_lt.le ht₀.2.le⟩ hlt)
          · rw [heq] at hy'_gtL; exact lt_irrefl _ hy'_gtL
        have ht'_ltR : t_of y' hy'_Ioo < tR := by
          by_contra hge; push_neg at hge
          rcases lt_or_eq_of_le hge with hlt | heq
          · exact not_lt_of_gt hy'_ltR (hy_mono ⟨le_trans ht₀.1.le htR_gt.le, min_le_left _ _⟩ ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ hlt)
          · rw [heq] at hy'_ltR; exact lt_irrefl _ hy'_ltR
        rw [abs_lt]; constructor <;> linarith [le_max_right (3 * ρ) (t₀ - ε / 2), min_le_right (5 * ρ) (t₀ + ε / 2)]
      have hsc : ContinuousAt (fun y' : ℝ => s₀ (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ)) y :=
        (Complex.continuous_ofReal.mul (continuous_const (y := u_ray))).continuousAt.comp ht_c
      exact hsc.eventually (by
        dsimp only; rw [dif_pos hy.1, ← (hdesc_of y hy).2.1]
        exact Metric.ball_mem_nhds (γ_of y hy 0) hμ₀)
    obtain ⟨η₁, hη₁, hη₁_spec⟩ := Metric.eventually_nhds_iff_ball.mp (hev_y'.and hs0_near)
    set η_pre : ℝ := min (η₁ / 3) (ε_top / 4)
    have hη_pre : 0 < η_pre := lt_min (by positivity) (by positivity)
    let s_mid_fn : ℝ → ℂ := fun y' =>
      loc₀ (Complex.exp (τ₁ : ℂ) * F_s (s₀ (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ)))
    have hcomb_eq : ∀ y' ∈ Metric.ball y η₁,
        ∃ (hy' : y' ∈ Y_good), T_end ≤ τ_max y' hy' ∧
          ∀ τ ∈ Set.Ico τ₁ T_end, γ_of y' hy' τ = Ψ_mid (s_mid_fn y') (τ - τ₁) := by
      intro y' hy'_ball
      rcases hη₁_spec y' hy'_ball with ⟨⟨hy', _, ht'_ball, hsmid_ball⟩, hs0m⟩
      rw [dif_pos hy'.1] at ht'_ball hs0m
      have hsp_t' := hinit_spec (t_of y' hy'.1) ht'_ball
      have hmid_ball' : s_mid_fn y' ∈ Metric.ball (γ_of y hy τ₁) μ_mid := hsmid_ball
      have hmid_eq : s_mid_fn y' = loc₀ (Complex.exp (τ₁ : ℂ) * F_s (s₀ (t_of y' hy'.1))) := by
        dsimp [s_mid_fn]; rw [dif_pos hy'.1]
      let γ_comb : ℝ → ℂ := fun τ =>
        if τ ≤ τ₁ then loc₀ (Complex.exp (τ : ℂ) * F_s (s₀ (t_of y' hy'.1)))
        else Ψ_mid (s_mid_fn y') (τ - τ₁)
      have hΨs := hΨ_mid (s_mid_fn y') hmid_ball'
      have hcomb_desc : IsDescWedge (t_of y' hy'.1) T_end γ_comb := by
        refine ⟨hTend_pos, by simp [γ_comb, hτ₁_pos.le, (hsp_t'.2.2 0 ⟨le_rfl, hτ₁_pos.le⟩).2.2.2], ?_, ?_⟩
        · have hc1 : ContinuousOn (fun τ : ℝ => loc₀ (Complex.exp (τ : ℂ) * F_s (s₀ (t_of y' hy'.1)))) (Set.Icc 0 τ₁) :=
            continuousOn_loc_real hloc₀_c hs0m continuousOn_id (fun τ hτ => by
              rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hτ.1]; exact lt_of_le_of_lt hτ.2 hτ₁_lt_ε₀)
          have hc2 : ContinuousOn (fun τ : ℝ => Ψ_mid (s_mid_fn y') (τ - τ₁)) (Set.Ico τ₁ T_end) := by
            have hsub : ContinuousOn (fun τ : ℝ => τ - τ₁) (Set.Ico τ₁ T_end) := by fun_prop
            exact hΨs.2.1.comp hsub
              (fun τ hτ => ⟨sub_nonneg.mpr hτ.1, sub_le_sub_right hτ.2.le τ₁⟩)
          have hglue : Ψ_mid (s_mid_fn y') 0 = loc₀ (Complex.exp (τ₁ : ℂ) * F_s (s₀ (t_of y' hy'.1))) := by
            rw [hΨs.1, hmid_eq]
          intro τ hτ
          by_cases hlt : τ < τ₁
          · have hnh : Set.Icc 0 τ₁ ∈ 𝓝[Set.Ico 0 T_end] τ := by
              rw [mem_nhdsWithin]; exact ⟨Set.Iio τ₁, isOpen_Iio, hlt, fun u ⟨h1, h2⟩ => ⟨h2.1, h1.le⟩⟩
            exact ((hc1 τ ⟨hτ.1, hlt.le⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnh (fun u hu => by simp [γ_comb, hu.2])) (by simp [γ_comb, hlt.le])
          · by_cases heq : τ = τ₁
            · subst τ; rw [Metric.continuousWithinAt_iff]; intro ε hε
              obtain ⟨δ₁, hδ₁, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 τ₁ ⟨hτ₁_pos.le, le_rfl⟩) ε hε
              obtain ⟨δ₂, hδ₂, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 τ₁ ⟨le_rfl, by linarith⟩) ε hε
              refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu hd => ?_⟩
              simp only [γ_comb, le_rfl, ite_true]
              by_cases hu_le : u ≤ τ₁
              · rw [if_pos hu_le]; exact hL ⟨hu.1, hu_le⟩ (lt_of_lt_of_le hd (min_le_left _ _))
              · rw [if_neg hu_le, ← hglue]
                simpa [sub_self] using hR ⟨(not_le.mp hu_le).le, hu.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
            · have hgt : τ₁ < τ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
              have hnh : Set.Ico τ₁ T_end ∈ 𝓝[Set.Ico 0 T_end] τ := by
                rw [mem_nhdsWithin]; exact ⟨Set.Ioi τ₁, isOpen_Ioi, hgt, fun u ⟨h1, h2⟩ => ⟨h1.le, h2.2⟩⟩
              exact ((hc2 τ ⟨hgt.le, hτ.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                (Filter.eventually_of_mem hnh (fun u hu => by
                  dsimp [γ_comb]; split_ifs with h1
                  · have : u = τ₁ := le_antisymm h1 hu.1; subst u; simpa using hglue.symm
                  · rfl)) (by simp [γ_comb, not_le.mpr hgt])
        · intro τ hτ
          dsimp [γ_comb]; split_ifs with hle
          · by_cases heq : τ = τ₁
            · subst τ
              have h0 := hΨs.2.2 0 ⟨le_rfl, by linarith⟩
              rw [hΨs.1, hmid_eq] at h0
              exact ⟨h0.1, (hsp_t'.2.2 τ₁ ⟨hτ₁_pos.le, le_rfl⟩).2.1, (hsp_t'.2.2 τ₁ ⟨hτ₁_pos.le, le_rfl⟩).2.2.1⟩
            · have hlt : τ < τ₁ := lt_of_le_of_ne hle heq
              exact ⟨hsp_t'.2.1 τ ⟨hτ.1, hlt⟩, (hsp_t'.2.2 τ ⟨hτ.1.le, hle⟩).2.1, (hsp_t'.2.2 τ ⟨hτ.1.le, hle⟩).2.2.1⟩
          · have hgt : τ₁ < τ := not_le.mp hle
            have h2 := hΨs.2.2 (τ - τ₁) ⟨by linarith, by linarith [hτ.2]⟩
            refine ⟨h2.1, ?_, h2.2.2⟩
            rw [h2.2.1, hmid_eq, (hsp_t'.2.2 τ₁ ⟨hτ₁_pos.le, le_rfl⟩).2.1, ← mul_assoc, ← Complex.exp_add]
            congr 2; push_cast; ring
      obtain ⟨hle_max, heq_max⟩ := hmax_of y' hy' T_end γ_comb hcomb_desc
      refine ⟨hy', hle_max, fun τ hτ => ?_⟩
      have h1 := (heq_max τ ⟨le_trans hτ₁_pos.le hτ.1, hτ.2⟩).symm
      rw [h1]; dsimp [γ_comb]; split_ifs with hle
      · have heq : τ = τ₁ := le_antisymm hle hτ.1; subst heq; rw [sub_self, hΨs.1, hmid_eq]
      · rfl
    -- Now verify `R_open := Ioo (a - η_pre) (b + η_pre) ×ℂ Ioo (y - 2 η_pre) (y + 2 η_pre) ⊆ U_flow`,
    -- AND `Φ_flow` is HOLOMORPHIC on `R_open`!
    let R_open : Set ℂ := Set.Ioo (a - η_pre) (b + η_pre) ×ℂ Set.Ioo (y - 2 * η_pre) (y + 2 * η_pre)
    have hR_open_sub : R_open ⊆ U_flow := by
      intro w ⟨hw_re, hw_im⟩
      have hy'_ball : w.im ∈ Metric.ball y η₁ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : η_pre ≤ η₁ / 3 := min_le_left _ _
        constructor <;> linarith [hw_im.1, hw_im.2]
      obtain ⟨hy', hTend_le, _⟩ := hcomb_eq w.im hy'_ball
      have hxs_near := (hη₁_spec w.im hy'_ball).1.2.1
      rw [dif_pos hy'.1] at hxs_near
      have h1 : η_pre ≤ ε_top / 4 := min_le_right _ _
      have h2 : ε_top ≤ τ_a_of y hy / 2 := min_le_left _ _
      refine ⟨hy', ?_, ?_⟩
      · have hxs_lt : x_start w.im hy' < x_start y hy + ε_top / 4 := by
          dsimp [x_start]; linarith [(abs_lt.mp hxs_near).2]
        dsimp [a, T_end] at hw_re hTend_le ⊢; linarith [hw_re.1]
      · have hxs_gt : x_start y hy - ε_top / 4 < x_start w.im hy' := by
          dsimp [x_start]; linarith [(abs_lt.mp hxs_near).1]
        dsimp [b] at hw_re ⊢; linarith [hw_re.2]
    have hΦ_diff_R : DifferentiableOn ℂ Φ_flow R_open := by
      intro w₀ hw₀
      have hw₀_U : w₀ ∈ U_flow := hR_open_sub hw₀
      have hs₀_W : Φ_flow w₀ ∈ upperWedge ρ δ δ_p := hΦ_maps hw₀_U
      have hs₀_ball : Φ_flow w₀ ∈ Metric.ball (0 : ℂ) R₀ := by
        rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hs₀_W.2.1 h8ρ
      have hF_w₀ : F_s (Φ_flow w₀) ≠ 0 := by rw [hΦ_F w₀ hw₀_U]; exact Complex.exp_ne_zero _
      have hd_w₀ : deriv F_s (Φ_flow w₀) ≠ 0 := by
        dsimp only [Φ_flow]; rw [dif_pos hw₀_U]
        exact ((hdesc_of w₀.im hw₀_U.choose).2.2.2 _ ⟨by linarith [hw₀_U.choose_spec.2], by linarith [hw₀_U.choose_spec.1]⟩).2.2
      obtain ⟨ε_w, Φ_w, hε_w, hΦ_w_d, hΦ_w_0, hΦ_w_prop, η_w, hη_w, _, huniq_w⟩ :=
        ascLift_local_holomorphic hF_diff hs₀_ball hF_w₀ hd_w₀
      -- Prove `Φ_flow` is continuous at `w₀` via `hΨ_cont_all` at `u₀ := x_start w₀.im - w₀.re - τ₁`!
      have hy₀_ball : w₀.im ∈ Metric.ball y η₁ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : η_pre ≤ η₁ / 3 := min_le_left _ _
        constructor <;> linarith [hw₀.2.1, hw₀.2.2]
      obtain ⟨hy₀, _, hcomb₀⟩ := hcomb_eq w₀.im hy₀_ball
      set u₀ : ℝ := x_start w₀.im hy₀ - w₀.re - τ₁
      have hu₀_Icc : u₀ ∈ Set.Icc 0 (T_end - τ₁) := by
        have hxs_near := (hη₁_spec w₀.im hy₀_ball).1.2.1; rw [dif_pos hy₀.1] at hxs_near
        have h1 : η_pre ≤ ε_top / 4 := min_le_right _ _
        have h2 : ε_top ≤ τ_a_of y hy / 2 := min_le_left _ _
        dsimp [u₀, x_start, a, b, T_end] at hw₀ ⊢
        constructor <;> linarith [hw₀.1.1, hw₀.1.2, (abs_lt.mp hxs_near).1, (abs_lt.mp hxs_near).2, hτ₁_lt_a]
      -- Wait: at ANY `w` in a small ball around `w₀` inside `R_open`, let `u_w := x_start w.im - w.re - τ₁`:
      -- (1) `s_mid_fn w.im → s_mid_fn w₀.im`, so `Ψ_mid (s_mid_fn w.im) u₀ → Ψ_mid (s_mid_fn w₀.im) u₀ = Φ_flow w₀`!
      -- (2) Along the horizontal segment `v ∈ [min u₀ u_w, max u₀ u_w]`, `|v - u₀| < ε_w / 2`, so by uniqueness of local lifts,
      --     `Ψ_mid (s_mid_fn w.im) u_w = Φ_w (w - w₀)`!
      -- Let's check: `Ψ_mid (s_mid_fn w.im) u₀` is continuous in `w.im` at `w₀.im` (by `hΨ_cont_all u₀` + continuity of `s_mid_fn` at `w₀.im`)!
      have hmid_c_w0 : ContinuousAt s_mid_fn w₀.im := by
        have ht_c_w0 : ContinuousAt (fun y' : ℝ => if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ) w₀.im := by
          rw [Metric.continuousAt_iff]; intro ε hε
          set t₀ := t_of w₀.im hy₀.1; have ht₀ := ht_Ioo w₀.im hy₀.1
          set tL := max (3 * ρ) (t₀ - ε / 2); set tR := min (5 * ρ) (t₀ + ε / 2)
          have htL_lt : tL < t₀ := max_lt ht₀.1 (by linarith); have htR_gt : t₀ < tR := lt_min ht₀.2 (by linarith)
          have hyL : y_fn tL < w₀.im := by rw [← ht_eq w₀.im hy₀.1]; exact hy_mono ⟨le_max_left _ _, le_trans htL_lt.le ht₀.2.le⟩ ⟨ht₀.1.le, ht₀.2.le⟩ htL_lt
          have hyR : w₀.im < y_fn tR := by rw [← ht_eq w₀.im hy₀.1]; exact hy_mono ⟨ht₀.1.le, ht₀.2.le⟩ ⟨le_trans ht₀.1.le htR_gt.le, min_le_left _ _⟩ htR_gt
          refine ⟨min (min (w₀.im - y_fn tL) (y_fn tR - w₀.im)) (min (w₀.im - y₁) (y₂ - w₀.im)),
            lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith [hy₀.1.1]) (by linarith [hy₀.1.2])), fun y' hy' => ?_⟩
          rw [Real.dist_eq] at hy' ⊢
          have hy'_Ioo : y' ∈ Set.Ioo y₁ y₂ := by
            have h2 := abs_lt.mp (lt_of_lt_of_le hy' (min_le_right _ _))
            constructor <;> linarith [min_le_left (w₀.im - y₁) (y₂ - w₀.im), min_le_right (w₀.im - y₁) (y₂ - w₀.im)]
          rw [dif_pos hy'_Ioo, dif_pos hy₀.1]
          have h2 := abs_lt.mp (lt_of_lt_of_le hy' (min_le_left _ _))
          have hy'_gtL : y_fn tL < y_fn (t_of y' hy'_Ioo) := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_left (w₀.im - y_fn tL) (y_fn tR - w₀.im)]
          have hy'_ltR : y_fn (t_of y' hy'_Ioo) < y_fn tR := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_right (w₀.im - y_fn tL) (y_fn tR - w₀.im)]
          have ht'_gtL : tL < t_of y' hy'_Ioo := by
            by_contra hle; push_neg at hle
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact not_lt_of_gt hy'_gtL (hy_mono ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ ⟨le_max_left _ _, le_trans htL_lt.le ht₀.2.le⟩ hlt)
            · rw [heq] at hy'_gtL; exact lt_irrefl _ hy'_gtL
          have ht'_ltR : t_of y' hy'_Ioo < tR := by
            by_contra hge; push_neg at hge
            rcases lt_or_eq_of_le hge with hlt | heq
            · exact not_lt_of_gt hy'_ltR (hy_mono ⟨le_trans ht₀.1.le htR_gt.le, min_le_left _ _⟩ ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ hlt)
            · rw [heq] at hy'_ltR; exact lt_irrefl _ hy'_ltR
          rw [abs_lt]; constructor <;> linarith [le_max_right (3 * ρ) (t₀ - ε / 2), min_le_right (5 * ρ) (t₀ + ε / 2)]
        have hs0m0 := (hη₁_spec w₀.im hy₀_ball).2
        have h0_mem : (s₀ (if h : w₀.im ∈ Set.Ioo y₁ y₂ then t_of w₀.im h else 3 * ρ), (τ₁ : ℂ)) ∈
            Metric.ball (γ_of y hy 0) μ₀ ×ˢ Metric.ball (0 : ℂ) ε₀ :=
          ⟨hs0m0, by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hτ₁_pos.le]; exact hτ₁_lt_ε₀⟩
        have hc1 := hloc₀_c.continuousAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds h0_mem)
        have hc2 : ContinuousAt (fun y' : ℝ => (s₀ (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ), (τ₁ : ℂ))) w₀.im :=
          ((Complex.continuous_ofReal.mul continuous_const).continuousAt.comp ht_c_w0).prodMk continuousAt_const
        exact ContinuousAt.comp (g := fun p : ℂ × ℂ => loc₀ (Complex.exp p.2 * F_s p.1))
          (f := fun y' : ℝ => (s₀ (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ), (τ₁ : ℂ))) hc1 hc2
      have hxs_c_w0 : ContinuousAt (fun y' : ℝ => (w_ray (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ)).re) w₀.im := by
        -- Same continuity as `hx_start_cont` at `w₀.im`:
        have ht_c_w0 : ContinuousAt (fun y' : ℝ => if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ) w₀.im := by
          rw [Metric.continuousAt_iff]; intro ε hε
          set t₀ := t_of w₀.im hy₀.1; have ht₀ := ht_Ioo w₀.im hy₀.1
          set tL := max (3 * ρ) (t₀ - ε / 2); set tR := min (5 * ρ) (t₀ + ε / 2)
          have htL_lt : tL < t₀ := max_lt ht₀.1 (by linarith); have htR_gt : t₀ < tR := lt_min ht₀.2 (by linarith)
          have hyL : y_fn tL < w₀.im := by rw [← ht_eq w₀.im hy₀.1]; exact hy_mono ⟨le_max_left _ _, le_trans htL_lt.le ht₀.2.le⟩ ⟨ht₀.1.le, ht₀.2.le⟩ htL_lt
          have hyR : w₀.im < y_fn tR := by rw [← ht_eq w₀.im hy₀.1]; exact hy_mono ⟨ht₀.1.le, ht₀.2.le⟩ ⟨le_trans ht₀.1.le htR_gt.le, min_le_left _ _⟩ htR_gt
          refine ⟨min (min (w₀.im - y_fn tL) (y_fn tR - w₀.im)) (min (w₀.im - y₁) (y₂ - w₀.im)),
            lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith [hy₀.1.1]) (by linarith [hy₀.1.2])), fun y' hy' => ?_⟩
          rw [Real.dist_eq] at hy' ⊢
          have hy'_Ioo : y' ∈ Set.Ioo y₁ y₂ := by
            have h2 := abs_lt.mp (lt_of_lt_of_le hy' (min_le_right _ _))
            constructor <;> linarith [min_le_left (w₀.im - y₁) (y₂ - w₀.im), min_le_right (w₀.im - y₁) (y₂ - w₀.im)]
          rw [dif_pos hy'_Ioo, dif_pos hy₀.1]
          have h2 := abs_lt.mp (lt_of_lt_of_le hy' (min_le_left _ _))
          have hy'_gtL : y_fn tL < y_fn (t_of y' hy'_Ioo) := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_left (w₀.im - y_fn tL) (y_fn tR - w₀.im)]
          have hy'_ltR : y_fn (t_of y' hy'_Ioo) < y_fn tR := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_right (w₀.im - y_fn tL) (y_fn tR - w₀.im)]
          have ht'_gtL : tL < t_of y' hy'_Ioo := by
            by_contra hle; push_neg at hle
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact not_lt_of_gt hy'_gtL (hy_mono ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ ⟨le_max_left _ _, le_trans htL_lt.le ht₀.2.le⟩ hlt)
            · rw [heq] at hy'_gtL; exact lt_irrefl _ hy'_gtL
          have ht'_ltR : t_of y' hy'_Ioo < tR := by
            by_contra hge; push_neg at hge
            rcases lt_or_eq_of_le hge with hlt | heq
            · exact not_lt_of_gt hy'_ltR (hy_mono ⟨le_trans ht₀.1.le htR_gt.le, min_le_left _ _⟩ ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ hlt)
            · rw [heq] at hy'_ltR; exact lt_irrefl _ hy'_ltR
          rw [abs_lt]; constructor <;> linarith [le_max_right (3 * ρ) (t₀ - ε / 2), min_le_right (5 * ρ) (t₀ + ε / 2)]
        have hw_c : ContinuousOn (fun t => (w_ray t).re) (Set.Icc (3 * ρ) (5 * ρ)) :=
          Complex.continuous_re.comp_continuousOn (continuousOn_const.add (bar_continuousOn_primitive_interval (by linarith : 3 * ρ ≤ 5 * ρ)
            (hw'_cont_ray.mono (Set.Icc_subset_Icc (by linarith) (by linarith)))))
        have hw_ca : ContinuousAt (fun t => (w_ray t).re) (if h : w₀.im ∈ Set.Ioo y₁ y₂ then t_of w₀.im h else 3 * ρ) := by
          rw [dif_pos hy₀.1]; exact hw_c.continuousAt (Icc_mem_nhds (ht_Ioo w₀.im hy₀.1).1 (ht_Ioo w₀.im hy₀.1).2)
        exact ContinuousAt.comp (g := fun t => (w_ray t).re)
          (f := fun y' => if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ) hw_ca ht_c_w0
      -- `Φ_flow w₀ = Ψ_mid (s_mid_fn w₀.im) u₀`!
      have hΦ_w0_eq : Φ_flow w₀ = Ψ_mid (s_mid_fn w₀.im) u₀ := by
        dsimp only [Φ_flow]; rw [dif_pos hw₀_U]
        exact hcomb₀ (x_start w₀.im hy₀ - w₀.re) ⟨by linarith [hu₀_Icc.1], by
          have hxs_near := (hη₁_spec w₀.im hy₀_ball).1.2.1; rw [dif_pos hy₀.1] at hxs_near
          have h1 : η_pre ≤ ε_top / 4 := min_le_right _ _
          dsimp [x_start, a, T_end] at hw₀ hxs_near ⊢; linarith [hw₀.1.1, (abs_lt.mp hxs_near).2]⟩
      -- Show `Φ_flow =ᶠ[𝓝 w₀] fun w => Φ_w (w - w₀)`!
      -- Pick a small ball `ball (0 : ℂ) ε_w' ⊆ ball (0 : ℂ) ε_w` (`ε_w' ≤ ε_w / 4`) such that `Φ_w '' ball 0 ε_w' ⊆ ball (Φ_flow w₀) (η_w / 2)`!
      obtain ⟨ε_w', hε_w', hΦ_w_small⟩ : ∃ ε_w' > 0, ε_w' ≤ ε_w / 2 ∧
          ∀ z ∈ Metric.ball (0 : ℂ) ε_w', Φ_w z ∈ Metric.ball (Φ_flow w₀) (η_w / 2) := by
        have hc := hΦ_w_d.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε_w)
        obtain ⟨r, hr, hr_sub⟩ := Metric.eventually_nhds_iff_ball.mp
          (hc.eventually (by rw [hΦ_w_0]; exact Metric.ball_mem_nhds _ (half_pos hη_w)))
        exact ⟨min r (ε_w / 2), lt_min hr (half_pos hε_w), min_le_right _ _,
          fun z hz => hr_sub z (Metric.ball_subset_ball (min_le_left _ _) hz)⟩
      -- For `w` near `w₀`: `w ∈ R_open`, `‖w - w₀‖ < ε_w' / 2`, `|x_start w.im - x_start w₀.im| < ε_w' / 2`,
      -- AND `Ψ_mid (s_mid_fn w.im) u₀ ∈ ball (Φ_flow w₀) η_w`!
      have hev_w : ∀ᶠ w in 𝓝 w₀,
          w ∈ R_open ∧ w.im ∈ Metric.ball y η₁ ∧
          ‖w - w₀‖ < ε_w' / 2 ∧
          |(w_ray (if h : w.im ∈ Set.Ioo y₁ y₂ then t_of w.im h else 3 * ρ)).re - x_start w₀.im hy₀| < ε_w' / 2 ∧
          Ψ_mid (s_mid_fn w.im) u₀ ∈ Metric.ball (Φ_flow w₀) η_w := by
        have h1 : ∀ᶠ w in 𝓝 w₀, w ∈ R_open := (isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hw₀
        have h2 : ∀ᶠ w in 𝓝 w₀, w.im ∈ Metric.ball y η₁ :=
          Complex.continuous_im.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hy₀_ball)
        have h3 : ∀ᶠ w in 𝓝 w₀, ‖w - w₀‖ < ε_w' / 2 :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds w₀ (half_pos hε_w'))
            (fun w hw => by simpa [Metric.mem_ball, dist_eq_norm] using hw)
        have h4 : ∀ᶠ w in 𝓝 w₀, |(w_ray (if h : w.im ∈ Set.Ioo y₁ y₂ then t_of w.im h else 3 * ρ)).re - x_start w₀.im hy₀| < ε_w' / 2 := by
          have hc : ContinuousAt (fun w : ℂ => (w_ray (if h : w.im ∈ Set.Ioo y₁ y₂ then t_of w.im h else 3 * ρ)).re) w₀ :=
            hxs_c_w0.comp Complex.continuous_im.continuousAt
          have hm := hc.eventually (by dsimp only; rw [dif_pos hy₀.1]; exact Metric.ball_mem_nhds (x_start w₀.im hy₀) (half_pos hε_w'))
          filter_upwards [hm] with w hw
          simpa [Metric.mem_ball, Real.dist_eq] using hw
        have h5 : ∀ᶠ w in 𝓝 w₀, Ψ_mid (s_mid_fn w.im) u₀ ∈ Metric.ball (Φ_flow w₀) η_w := by
          have hmid0 : s_mid_fn w₀.im ∈ Metric.ball (γ_of y hy τ₁) μ_mid := (hη₁_spec w₀.im hy₀_ball).1.2.2.2
          have hc : ContinuousAt (fun w : ℂ => Ψ_mid (s_mid_fn w.im) u₀) w₀ :=
            ContinuousAt.comp (g := fun s => Ψ_mid s u₀) (f := fun w : ℂ => s_mid_fn w.im)
              ((hΨ_cont_all u₀ hu₀_Icc).1.continuousAt (Metric.isOpen_ball.mem_nhds hmid0))
              (hmid_c_w0.comp Complex.continuous_im.continuousAt)
          exact hc.eventually (by dsimp only; rw [← hΦ_w0_eq]; exact Metric.ball_mem_nhds (Φ_flow w₀) hη_w)
        exact h1.and (h2.and (h3.and (h4.and h5)))
      have hev_eq : Φ_flow =ᶠ[𝓝 w₀] fun w => Φ_w (w - w₀) := by
        filter_upwards [hev_w] with w ⟨hw_R, hw_im_ball, hw_dist, hxs_dist, hΨu0_ball⟩
        obtain ⟨hyw, _, hcombw⟩ := hcomb_eq w.im hw_im_ball
        rw [dif_pos hyw.1] at hxs_dist
        set uw := x_start w.im hyw - w.re - τ₁
        -- At `u = u₀`: `F_s (Ψ_mid (s_mid_fn w.im) u₀) = exp(-(w.re + (uw - u₀) + i w.im)) = exp(-(w₀ + Δ₀))`
        -- where `Δ₀ := (x_start w.im - x_start w₀.im) + i (w.im - w₀.im)` has `‖Δ₀‖ < ε_w'`!
        set Δ₀ : ℂ := ((x_start w.im hyw - x_start w₀.im hy₀ : ℝ) : ℂ) + ((w.im - w₀.im : ℝ) : ℂ) * Complex.I
        have hΔ₀_lt : ‖Δ₀‖ < ε_w' := by
          have h1 : ‖Δ₀‖ ≤ |x_start w.im hyw - x_start w₀.im hy₀| + |w.im - w₀.im| := by
            calc ‖Δ₀‖ ≤ ‖((x_start w.im hyw - x_start w₀.im hy₀ : ℝ) : ℂ)‖ + ‖((w.im - w₀.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
              _ = |x_start w.im hyw - x_start w₀.im hy₀| + |w.im - w₀.im| := by
                  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          have h2 : |w.im - w₀.im| ≤ ‖w - w₀‖ := by simpa using Complex.abs_im_le_norm (w - w₀)
          linarith
        have hΨu0_eq : Ψ_mid (s_mid_fn w.im) u₀ = Φ_w Δ₀ := by
          refine huniq_w _ hΨu0_ball Δ₀ (Metric.ball_subset_ball (show ε_w' ≤ ε_w by linarith [hΦ_w_small.1]) (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hΔ₀_lt))) ?_
          have hsmid_w := (hη₁_spec w.im hw_im_ball).1.2.2.2
          have hFw := (hΨ_mid (s_mid_fn w.im) hsmid_w).2.2 u₀ hu₀_Icc
          have hsp_tw := hinit_spec (t_of w.im hyw.1) (by have := (hη₁_spec w.im hw_im_ball).1.2.2.1; rwa [dif_pos hyw.1] at this)
          have hF_mid : F_s (s_mid_fn w.im) = Complex.exp (τ₁ : ℂ) * F_s (s₀ (t_of w.im hyw.1)) := by
            dsimp [s_mid_fn]; rw [dif_pos hyw.1]; exact (hsp_tw.2.2 τ₁ ⟨hτ₁_pos.le, le_rfl⟩).2.1
          rw [hFw.2.1, hF_mid, ← hw_ray_exp (t_of w.im hyw.1) ⟨(ht_Ioo w.im hyw.1).1.le, (ht_Ioo w.im hyw.1).2.le⟩,
            hΦ_F w₀ hw₀_U, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1
          have hdecomp : w_ray (t_of w.im hyw.1) = ((x_start w.im hyw : ℝ) : ℂ) + (w.im : ℂ) * Complex.I := by
            have h1 := Complex.re_add_im (w_ray (t_of w.im hyw.1)); dsimp [x_start, y_fn] at ht_eq ⊢; rw [ht_eq w.im hyw.1] at h1; exact h1.symm
          have hw0_eq : w₀ = (w₀.re : ℂ) + (w₀.im : ℂ) * Complex.I := (Complex.re_add_im w₀).symm
          rw [hdecomp]; conv_rhs => rw [hw0_eq]
          dsimp [u₀, Δ₀]; push_cast; ring
        -- Now along `v` between `u₀` and `uw`: `Ψ_mid (s_mid_fn w.im) v` and `Φ_w (Δ₀ - (v - u₀))` both lift `exp(v - u₀) F_s(...)`
        -- starting at `u₀` with `Δ₀ - (v - u₀) ∈ ball 0 ε_w'`, so `Φ_w` stays inside `ball (Φ_flow w₀) (η_w / 2)`!
        -- Therefore `Ψ_mid (s_mid_fn w.im) uw = Φ_w (Δ₀ - (uw - u₀)) = Φ_w (w - w₀)`!
        have hdu_le : |uw - u₀| < ε_w' := by
          have h1 : uw - u₀ = (x_start w.im hyw - x_start w₀.im hy₀) - (w.re - w₀.re) := by dsimp [uw, u₀]; ring
          have h2 : |w.re - w₀.re| ≤ ‖w - w₀‖ := by simpa using Complex.abs_re_le_norm (w - w₀)
          rw [h1]; exact (abs_sub _ _).trans_lt (by linarith)
        -- Use `huniq_w` along the path `v ↦ Ψ_mid (s_mid_fn w.im) v` on `uIcc u₀ uw`:
        have hstep_eq : Ψ_mid (s_mid_fn w.im) uw = Φ_w (w - w₀) := by
          have htarget_eq : Δ₀ - ((uw - u₀ : ℝ) : ℂ) = w - w₀ := by
            apply Complex.ext
            · dsimp [Δ₀, uw, u₀]; simp; ring
            · dsimp [Δ₀]; simp
          rw [← htarget_eq]
          -- Connectedness on `uIcc u₀ uw` for `g₁ v := Ψ_mid (s_mid_fn w.im) v` and `g₂ v := Φ_w (Δ₀ - (v - u₀))`:
          -- Notice on `uIcc u₀ uw`: `‖Δ₀ - (v - u₀)‖ < ε_w`, so `g₂ v ∈ ball (Φ_flow w₀) (η_w / 2)` (wait: `‖Δ₀ - (v - u₀)‖` might be up to `ε_w' + ε_w' = 2 ε_w' ≤ ε_w`!),
          -- Actually let's check `‖Δ₀ - (v - u₀)‖ ≤ ‖Δ₀‖ + |v - u₀| < 2 ε_w' ≤ ε_w`!
          -- And whenever `g₁ v = g₂ v`, `g₁ v` is in `B(0, R₀)` with `deriv F_s ≠ 0`, so `g₁ = g₂` near `v` by `ascLift_local_holomorphic`!
          let g₁ : ℝ → ℂ := fun v => Ψ_mid (s_mid_fn w.im) v
          let g₂ : ℝ → ℂ := fun v => Φ_w (Δ₀ - ((v - u₀ : ℝ) : ℂ))
          have hsmid_w := (hη₁_spec w.im hw_im_ball).1.2.2.2
          have huw_Icc : uw ∈ Set.Icc 0 (T_end - τ₁) := by
            have hxs_n := (hη₁_spec w.im hw_im_ball).1.2.1; rw [dif_pos hyw.1] at hxs_n
            have h1 : η_pre ≤ ε_top / 4 := min_le_right _ _
            have h2 : ε_top ≤ τ_a_of y hy / 2 := min_le_left _ _
            dsimp [uw, x_start, a, b, T_end] at hw_R hxs_n ⊢
            constructor <;> linarith [hw_R.1.1, hw_R.1.2, (abs_lt.mp hxs_n).1, (abs_lt.mp hxs_n).2, hτ₁_lt_a]
          have hseg_Icc : Set.uIcc u₀ uw ⊆ Set.Icc 0 (T_end - τ₁) :=
            Set.uIcc_subset_Icc hu₀_Icc huw_Icc
          have hseg_ball : ∀ v ∈ Set.uIcc u₀ uw, Δ₀ - ((v - u₀ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε_w := fun v hv => by
            rw [Metric.mem_ball, dist_zero_right]
            have hv_le : |v - u₀| ≤ |uw - u₀| := by
              rw [Set.mem_uIcc] at hv
              rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (by linarith)]; linarith
              · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (by linarith)]; linarith
            calc ‖Δ₀ - ((v - u₀ : ℝ) : ℂ)‖ ≤ ‖Δ₀‖ + ‖((v - u₀ : ℝ) : ℂ)‖ := norm_sub_le _ _
              _ = ‖Δ₀‖ + |v - u₀| := by rw [Complex.norm_real, Real.norm_eq_abs]
              _ < ε_w' + ε_w' := by linarith
              _ ≤ ε_w := by linarith [hΦ_w_small.1]
          have hg₁_c : ContinuousOn g₁ (Set.uIcc u₀ uw) := (hΨ_mid (s_mid_fn w.im) hsmid_w).2.1.mono hseg_Icc
          have hg₂_c : ContinuousOn g₂ (Set.uIcc u₀ uw) :=
            hΦ_w_d.continuousOn.comp (continuousOn_const.sub (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn) hseg_ball
          by_contra hne
          let A := {v ∈ Set.uIcc u₀ uw | g₁ v = g₂ v}
          let B := {v ∈ Set.uIcc u₀ uw | g₁ v ≠ g₂ v}
          have hA_o : ∃ U, IsOpen U ∧ A = Set.uIcc u₀ uw ∩ U := by
            have hloc : ∀ v ∈ A, ∃ r > 0, Set.uIcc u₀ uw ∩ Metric.ball v r ⊆ A := by
              intro v ⟨hv, hveq⟩
              have hsp1 := (hΨ_mid (s_mid_fn w.im) hsmid_w).2.2 v (hseg_Icc hv)
              have hFv : F_s (g₁ v) ≠ 0 := by
                have h2 := (hΦ_w_prop _ (hseg_ball v hv)).2.1
                rw [show g₁ v = g₂ v from hveq]; dsimp [g₂]; rw [h2]; exact mul_ne_zero (Complex.exp_ne_zero _) hF_w₀
              obtain ⟨ε_v, Φ_v, hε_v, _, _, _, η_v, hη_v, _, huniq_v⟩ :=
                ascLift_local_holomorphic hF_diff (by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hsp1.1.2.1 h8ρ) hFv hsp1.2.2
              obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hg₁_c v hv) η_v hη_v
              obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hg₂_c v hv) η_v hη_v
              refine ⟨min ε_v (min δ₁ δ₂), lt_min hε_v (lt_min hδ₁ hδ₂), fun v' ⟨hv', hball⟩ => ⟨hv', ?_⟩⟩
              have hd := Metric.mem_ball.mp hball
              have h1m : g₁ v' ∈ Metric.ball (g₁ v) η_v := Metric.mem_ball.mpr (hb₁ hv' (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _))))
              have h2m : g₂ v' ∈ Metric.ball (g₁ v) η_v := by rw [hveq]; exact Metric.mem_ball.mpr (hb₂ hv' (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _))))
              have hwm : (-((v' - v : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) ε_v := by
                rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs]; simpa [Real.dist_eq] using lt_of_lt_of_le hd (min_le_left _ _)
              have hF1 : F_s (g₁ v') = Complex.exp (-(-((v' - v : ℝ) : ℂ))) * F_s (g₁ v) := by
                rw [(hΨ_mid (s_mid_fn w.im) hsmid_w).2.2 v' (hseg_Icc hv') |>.2.1, hsp1.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
              have hF2 : F_s (g₂ v') = Complex.exp (-(-((v' - v : ℝ) : ℂ))) * F_s (g₁ v) := by
                rw [hveq]; dsimp [g₂]
                rw [(hΦ_w_prop _ (hseg_ball v' hv')).2.1, (hΦ_w_prop _ (hseg_ball v hv)).2.1, ← mul_assoc, ← Complex.exp_add]
                congr 2; push_cast; ring
              rw [huniq_v (g₁ v') h1m _ hwm hF1, huniq_v (g₂ v') h2m _ hwm hF2]
            choose r hr hsub using hloc
            refine ⟨⋃ v : A, Metric.ball v.1 (r v.1 v.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
            ext v; constructor
            · intro hv; exact ⟨hv.1, Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hr v hv)⟩⟩
            · rintro ⟨hv, hU⟩; rcases Set.mem_iUnion.mp hU with ⟨z, hb⟩; exact hsub z.1 z.2 ⟨hv, hb⟩
          have hB_o : ∃ V, IsOpen V ∧ B = Set.uIcc u₀ uw ∩ V := by
            have hloc : ∀ v ∈ B, ∃ r > 0, Set.uIcc u₀ uw ∩ Metric.ball v r ⊆ B := by
              intro v ⟨hv, hvne⟩
              obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hg₁_c v hv) (dist (g₁ v) (g₂ v) / 3) (div_pos (dist_pos.mpr hvne) (by norm_num))
              obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hg₂_c v hv) (dist (g₁ v) (g₂ v) / 3) (div_pos (dist_pos.mpr hvne) (by norm_num))
              refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v' ⟨hv', hb⟩ => ⟨hv', fun heq => ?_⟩⟩
              have hd := Metric.mem_ball.mp hb
              have htri := dist_triangle (g₁ v) (g₁ v') (g₂ v); rw [dist_comm (g₁ v) (g₁ v')] at htri
              have h1 := hb₁ hv' (lt_of_lt_of_le hd (min_le_left _ _))
              have h2 := hb₂ hv' (lt_of_lt_of_le hd (min_le_right _ _))
              rw [← heq] at h2; linarith [dist_nonneg (x := g₁ v) (y := g₂ v)]
            choose r hr hsub using hloc
            refine ⟨⋃ v : B, Metric.ball v.1 (r v.1 v.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
            ext v; constructor
            · intro hv; exact ⟨hv.1, Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hr v hv)⟩⟩
            · rintro ⟨hv, hV⟩; rcases Set.mem_iUnion.mp hV with ⟨z, hb⟩; exact hsub z.1 z.2 ⟨hv, hb⟩
          rcases hA_o with ⟨U, hU, hAU⟩; rcases hB_o with ⟨V, hV, hBV⟩
          have hcov : Set.uIcc u₀ uw ⊆ U ∪ V := fun v hv => by
            by_cases h : g₁ v = g₂ v
            · left; exact (hAU ▸ ⟨hv, h⟩ : v ∈ Set.uIcc u₀ uw ∩ U).2
            · right; exact (hBV ▸ ⟨hv, h⟩ : v ∈ Set.uIcc u₀ uw ∩ V).2
          obtain ⟨v, hvI, hvU, hvV⟩ := isPreconnected_uIcc U V hU hV hcov
            ⟨u₀, by rw [← hAU]; exact ⟨Set.left_mem_uIcc, by simpa [g₁, g₂] using hΨu0_eq⟩⟩
            ⟨uw, by rw [← hBV]; exact ⟨Set.right_mem_uIcc, hne⟩⟩
          exact (hBV.symm ▸ ⟨hvI, hvV⟩ : v ∈ B).2 (hAU.symm ▸ ⟨hvI, hvU⟩ : v ∈ A).2
        -- Finally `Φ_flow w = γ_of w.im hyw (x_start w.im - w.re) = Ψ_mid (s_mid_fn w.im) uw = Φ_w (w - w₀)`!
        have hw_U : w ∈ U_flow := hR_open_sub hw_R
        dsimp only [Φ_flow]; rw [dif_pos hw_U]
        have hxs_n := (hη₁_spec w.im hw_im_ball).1.2.1; rw [dif_pos hyw.1] at hxs_n
        have h1 : η_pre ≤ ε_top / 4 := min_le_right _ _
        have h2 : ε_top ≤ τ_a_of y hy / 2 := min_le_left _ _
        have hτ_in : x_start w.im hyw - w.re ∈ Set.Ico τ₁ T_end := by
          dsimp [x_start, a, b, T_end] at hw_R hxs_n ⊢
          constructor <;> linarith [hw_R.1.1, hw_R.1.2, (abs_lt.mp hxs_n).1, (abs_lt.mp hxs_n).2, hτ₁_lt_a]
        exact (hcombw _ hτ_in).trans hstep_eq
      have hd_shift : DifferentiableAt ℂ (fun w => Φ_w (w - w₀)) w₀ := by
        have hΦ_d0 : DifferentiableAt ℂ Φ_w (w₀ - w₀) := by
          rw [sub_self]; exact hΦ_w_d.differentiableAt (Metric.ball_mem_nhds 0 hε_w)
        exact DifferentiableAt.comp (g := Φ_w) (f := fun w : ℂ => w - w₀) w₀ hΦ_d0
          ((differentiableAt_id (x := w₀)).sub (differentiableAt_const w₀))
      exact (hd_shift.congr_of_eventuallyEq hev_eq).differentiableWithinAt
    -- Finally shrink `η ≤ η_pre` by continuity of `y' ↦ Φ_flow (b + i y') - Φ_flow (a + i y')` at `y`!
    have ha_inR : (a : ℂ) + (y : ℂ) * Complex.I ∈ R_open :=
      ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
    have hb_inR : (b : ℂ) + (y : ℂ) * Complex.I ∈ R_open :=
      ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
    have hca : ContinuousAt (fun y' : ℝ => Φ_flow ((a : ℂ) + (y' : ℂ) * Complex.I)) y :=
      ContinuousAt.comp (g := Φ_flow) (f := fun y' : ℝ => (a : ℂ) + (y' : ℂ) * Complex.I)
        (hΦ_diff_R.continuousOn.continuousAt ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds ha_inR))
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    have hcb : ContinuousAt (fun y' : ℝ => Φ_flow ((b : ℂ) + (y' : ℂ) * Complex.I)) y :=
      ContinuousAt.comp (g := Φ_flow) (f := fun y' : ℝ => (b : ℂ) + (y' : ℂ) * Complex.I)
        (hΦ_diff_R.continuousOn.continuousAt ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hb_inR))
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    have hval_diff : (19 / 10 : ℝ) * ρ ≤
        ‖Φ_flow ((b : ℂ) + (y : ℂ) * Complex.I) - Φ_flow ((a : ℂ) + (y : ℂ) * Complex.I)‖ := by
      have ha_U : (a : ℂ) + (y : ℂ) * Complex.I ∈ U_flow := hR_open_sub ha_inR
      have hb_U : (b : ℂ) + (y : ℂ) * Complex.I ∈ U_flow := hR_open_sub hb_inR
      have h1 : Φ_flow ((a : ℂ) + (y : ℂ) * Complex.I) = γ_of y hy (τ_b_of y hy) := by
        have hw : ((a : ℂ) + (y : ℂ) * Complex.I).im = y ∧ ((a : ℂ) + (y : ℂ) * Complex.I).re = a := by simp
        dsimp only [Φ_flow]; rw [dif_pos ha_U]
        have hcast : ∀ (y' : ℝ) (hy' : y' ∈ Y_good) (x' : ℝ), y' = y → x' = a →
            γ_of y' hy' (x_start y' hy' - x') = γ_of y hy (τ_b_of y hy) := by
          rintro _ _ _ rfl rfl; simp [a]
        exact hcast _ ha_U.1 _ hw.1 hw.2
      have h2 : Φ_flow ((b : ℂ) + (y : ℂ) * Complex.I) = γ_of y hy (τ_a_of y hy) := by
        have hw : ((b : ℂ) + (y : ℂ) * Complex.I).im = y ∧ ((b : ℂ) + (y : ℂ) * Complex.I).re = b := by simp
        dsimp only [Φ_flow]; rw [dif_pos hb_U]
        have hcast : ∀ (y' : ℝ) (hy' : y' ∈ Y_good) (x' : ℝ), y' = y → x' = b →
            γ_of y' hy' (x_start y' hy' - x') = γ_of y hy (τ_a_of y hy) := by
          rintro _ _ _ rfl rfl; simp [b]
        exact hcast _ hb_U.1 _ hw.1 hw.2
      rw [h1, h2, norm_sub_rev]; exact hdisp_of y hy
    have hev_disp : ∀ᶠ (y' : ℝ) in 𝓝 y, (18 / 10 : ℝ) * ρ <
        ‖Φ_flow ((b : ℂ) + (y' : ℂ) * Complex.I) - Φ_flow ((a : ℂ) + (y' : ℂ) * Complex.I)‖ :=
      ((hcb.sub hca).norm).eventually (Ioi_mem_nhds (by dsimp only [Pi.sub_apply]; linarith))
    obtain ⟨η₂, hη₂, hη₂_sub⟩ := Metric.eventually_nhds_iff_ball.mp hev_disp
    set η : ℝ := min (η_pre / 2) (η₂ / 2)
    have hη_pos : 0 < η := lt_min (half_pos hη_pre) (half_pos hη₂)
    have hη_le_pre : η ≤ η_pre / 2 := min_le_left _ _
    have hη_le_2 : η ≤ η₂ / 2 := min_le_right _ _
    refine ⟨η, hη_pos, a, b, hab, hba_le, ?_, ?_, ?_, ?_⟩
    · intro y' hy'
      exact (hη₁_spec y' (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have : η_pre ≤ η₁ / 3 := min_le_left _ _
        constructor <;> linarith [hy'.1, hy'.2])).1.1
    · intro w ⟨hw1, hw2⟩
      exact hR_open_sub ⟨⟨by linarith [hw1.1], by linarith [hw1.2]⟩, ⟨by linarith [hw2.1], by linarith [hw2.2]⟩⟩
    · exact hΦ_diff_R.mono (fun w ⟨hw1, hw2⟩ => ⟨⟨by linarith [hw1.1], by linarith [hw1.2]⟩, ⟨by linarith [hw2.1], by linarith [hw2.2]⟩⟩)
    · intro y' hy'
      exact (hη₂_sub y' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy'.1, hy'.2])).le
  have hΦ_eq_all : Φ_flow = D.Φ_flow := by
    funext w
    by_cases hw : w ∈ U_flow
    · exact hΦ_eq_D w hw
    · dsimp only [Φ_flow]; rw [dif_neg hw, D.hΦ_outside w (by rwa [hUf])]
  intro y hyD
  obtain ⟨η, hη, a, b, hab, hba, hsubY, hsubU, hdiff, hdisp⟩ := hrect_at y (hYg ▸ hyD)
  rw [← hΦ_eq_all, hYg, hUf]
  exact ⟨η, hη, a, b, hab, hba, hsubY, hsubU, hdiff, hdisp⟩

end DualSmale.Proofs
end
end
