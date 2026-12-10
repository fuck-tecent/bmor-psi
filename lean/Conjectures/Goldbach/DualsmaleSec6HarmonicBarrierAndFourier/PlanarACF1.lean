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


/-! ### Part 1: Real Partial Derivatives, Polar Energies & Subharmonic Phases -/

/-- Real directional derivative `∂_x v(z)` of a scalar function `v : ℂ → ℝ`. -/
def partialX (v : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ v z 1

/-- Real directional derivative `∂_y v(z)` of a scalar function `v : ℂ → ℝ`. -/
def partialY (v : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ v z Complex.I

/-- Squared Euclidean gradient `|∇v(z)|² = (∂_x v)² + (∂_y v)²`. -/
def gradSqReal (v : ℂ → ℝ) (z : ℂ) : ℝ := (partialX v z) ^ 2 + (partialY v z) ^ 2

/-- Real Laplacian `Δv(z) = ∂_{xx} v(z) + ∂_{yy} v(z)`. -/
def laplacianReal (v : ℂ → ℝ) (z : ℂ) : ℝ :=
  partialX (partialX v) z + partialY (partialY v) z

/-- Phase gradient squared `|∇w(z)|²` on `{w > 0}`, extended by `0` on `{w ≤ 0}`. -/
def phaseGradSq (w : ℂ → ℝ) (z : ℂ) : ℝ :=
  if 0 < w z then gradSqReal w z else 0

/-- Circle mean-square integral `m_w(z₀, r) = ∫₀^{2π} w(z₀ + r e^{iθ})² dθ`. -/
def circleMeanSq (w : ℂ → ℝ) (z₀ : ℂ) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2

/-- Circle average `(2π)⁻¹ ∫₀^{2π} w(z₀ + r e^{iθ}) dθ`. -/
def circleMean (w : ℂ → ℝ) (z₀ : ℂ) (r : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

/-- Radial derivative density `e_w(z₀, r) = r ∫₀^{2π} |∇w(z₀ + r e^{iθ})|² dθ` of `I_w(z₀, r)`. -/
def circleEnergyDensity (w : ℂ → ℝ) (z₀ : ℂ) (r : ℝ) : ℝ :=
  r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    phaseGradSq w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

/-- Planar Dirichlet energy `I_w(z₀, r) = ∫₀^r ρ ∫₀^{2π} |∇w(z₀ + ρ e^{iθ})|² dθ dρ`. -/
def dirichletEnergy (w : ℂ → ℝ) (z₀ : ℂ) (r : ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..r, circleEnergyDensity w z₀ ρ

/-- Disc average `avg_{B(z₀, r)} w² = (π r²)⁻¹ ∫₀^r ρ m_w(z₀, ρ) dρ`. -/
def discAvgSq (w : ℂ → ℝ) (z₀ : ℂ) (r : ℝ) : ℝ :=
  (Real.pi * r ^ 2)⁻¹ * ∫ ρ in (0 : ℝ)..r, ρ * circleMeanSq w z₀ ρ

/-- Angular measure `θ_w(z₀, r) = |{θ ∈ (0, 2π) : w(z₀ + r e^{iθ}) > 0}|` on `∂B(z₀, r)`. -/
def posAngleMeasure (w : ℂ → ℝ) (z₀ : ℂ) (r : ℝ) : ℝ :=
  MeasureTheory.volume.real
    {θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) |
      0 < w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))}

/-- Nonnegative continuous locally Lipschitz subharmonic phase on `B(z₀, R)` that is `C²` with
    `Δw ≥ 0` on its open positivity set `{w > 0} ∩ B(z₀, R)`. Every phase in Sections 4–6
    (`H_i`, `P`, `N_i`, `p_d`, `n_d`, `u_1`, `u_2`) satisfies this structure. -/
structure IsSubharmonicPhase (w : ℂ → ℝ) (z₀ : ℂ) (R : ℝ) : Prop where
  nonneg : ∀ z ∈ Metric.ball z₀ R, 0 ≤ w z
  continuousOn : ContinuousOn w (Metric.ball z₀ R)
  grad_bounded : ∀ r, 0 < r → r < R →
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ Metric.closedBall z₀ r, 0 < w z → gradSqReal w z ≤ L ^ 2
  contDiffOn_pos : ContDiffOn ℝ 2 w {z ∈ Metric.ball z₀ R | 0 < w z}
  laplacian_nonneg_pos : ∀ z ∈ Metric.ball z₀ R, 0 < w z → 0 ≤ laplacianReal w z

lemma phaseGradSq_nonneg (w : ℂ → ℝ) (z : ℂ) : 0 ≤ phaseGradSq w z := by
  unfold phaseGradSq gradSqReal
  split_ifs <;> positivity

lemma gradSqReal_nonneg (v : ℂ → ℝ) (z : ℂ) : 0 ≤ gradSqReal v z := by
  unfold gradSqReal; positivity

lemma IsSubharmonicPhase.isOpen_pos {w : ℂ → ℝ} {z₀ : ℂ} {R : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) :
    IsOpen {z ∈ Metric.ball z₀ R | 0 < w z} := by
  have h1 : IsOpen (Metric.ball z₀ R ∩ w ⁻¹' Set.Ioi 0) :=
    hw.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioi
  convert h1 using 1; ext z; simp

lemma IsSubharmonicPhase.mono_radius {w : ℂ → ℝ} {z₀ : ℂ} {R R' : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hR' : R' ≤ R) :
    IsSubharmonicPhase w z₀ R' where
  nonneg z hz := hw.nonneg z (Metric.ball_subset_ball hR' hz)
  continuousOn := hw.continuousOn.mono (Metric.ball_subset_ball hR')
  grad_bounded r hr0 hrR' := hw.grad_bounded r hr0 (lt_of_lt_of_le hrR' hR')
  contDiffOn_pos := hw.contDiffOn_pos.mono (fun z hz => ⟨Metric.ball_subset_ball hR' hz.1, hz.2⟩)
  laplacian_nonneg_pos z hz hpos := hw.laplacian_nonneg_pos z (Metric.ball_subset_ball hR' hz) hpos

lemma IsSubharmonicPhase.shift_ball {w : ℂ → ℝ} {z₀ y : ℂ} {R ρ : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hsub : Metric.ball y ρ ⊆ Metric.ball z₀ R) :
    IsSubharmonicPhase w y ρ where
  nonneg z hz := hw.nonneg z (hsub hz)
  continuousOn := hw.continuousOn.mono hsub
  grad_bounded r hr0 hrρ := by
    have hcomp : IsCompact (Metric.closedBall y r) := isCompact_closedBall y r
    have hcsub : Metric.closedBall y r ⊆ Metric.ball z₀ R :=
      (Metric.closedBall_subset_ball hrρ).trans hsub
    -- `closedBall y r ⊆ closedBall z₀ (‖y - z₀‖ + r)` and `‖y - z₀‖ + r < R`!
    have hdist_lt : dist y z₀ + r < R := by
      -- Since `y + r * ... ∈ closedBall y r ⊆ ball z₀ R`, pick the point furthest from `z₀`!
      by_cases hyz : y = z₀
      · subst hyz
        have h0 : dist y y + r = r := by simp
        rw [h0]
        have hmem := hcsub (Metric.mem_closedBall_self hr0.le)
        -- Actually pick a point at distance `r` from `y`!
        have hmemr : y + (r : ℂ) ∈ Metric.closedBall y r := by
          simp [Metric.mem_closedBall, dist_eq_norm, Real.norm_of_nonneg hr0.le]
        have := hcsub hmemr
        simpa [Metric.mem_ball, dist_eq_norm, Real.norm_of_nonneg hr0.le] using this
      · set u : ℂ := (y - z₀) / (‖y - z₀‖ : ℂ)
        have hnorm_yz : 0 < ‖y - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
        have hu_norm : ‖u‖ = 1 := by
          dsimp [u]
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_yz.le, div_self hnorm_yz.ne']
        have hmem : y + (r : ℂ) * u ∈ Metric.closedBall y r := by
          simp [Metric.mem_closedBall, dist_eq_norm, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr0.le, hu_norm]
        have hball := hcsub hmem
        rw [Metric.mem_ball, dist_eq_norm] at hball
        have hsum : y + (r : ℂ) * u - z₀ = ((‖y - z₀‖ + r : ℝ) : ℂ) * u := by
          dsimp [u]
          have hne : (‖y - z₀‖ : ℂ) ≠ 0 := by exact_mod_cast hnorm_yz.ne'
          push_cast
          field_simp [hne]
          ring
        rw [hsum, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hu_norm, mul_one] at hball
        simpa [dist_eq_norm] using hball
    obtain ⟨L, hL0, hL⟩ := hw.grad_bounded (dist y z₀ + r) (by positivity) hdist_lt
    refine ⟨L, hL0, fun z hz hpos => hL z ?_ hpos⟩
    rw [Metric.mem_closedBall] at hz ⊢
    exact (dist_triangle z y z₀).trans (by linarith)
  contDiffOn_pos := hw.contDiffOn_pos.mono (fun z hz => ⟨hsub hz.1, hz.2⟩)
  laplacian_nonneg_pos z hz hpos := hw.laplacian_nonneg_pos z (hsub hz) hpos

/-- Linear decomposition of any real-differentiable `v : ℂ → ℝ` into `partialX` and `partialY`. -/
lemma hasFDerivAt_eq_partialXY {v : ℂ → ℝ} {z : ℂ} (hv : DifferentiableAt ℝ v z) :
    HasFDerivAt v
      (Complex.reCLM.smulRight (partialX v z) + Complex.imCLM.smulRight (partialY v z)) z := by
  have hfd := hv.hasFDerivAt
  convert hfd using 1
  ext u
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, partialX, partialY]
  have hu : u = u.re • (1 : ℂ) + u.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_rhs => rw [hu, map_add, map_smul, map_smul]
  simp [smul_eq_mul]

/-- Polar radial and angular derivatives of a real-differentiable function `v : ℂ → ℝ`. -/
lemma hasDerivAt_polar_radial {v : ℂ → ℝ} {z₀ : ℂ} {ρ θ : ℝ}
    (hv : DifferentiableAt ℝ v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :
    HasDerivAt (fun r : ℝ => v (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (Real.cos θ * partialX v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
       Real.sin θ * partialY v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ρ := by
  set e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hlin : HasDerivAt (fun r : ℝ => z₀ + (r : ℂ) * e) e ρ := by
    simpa [one_mul] using ((hasDerivAt_id ρ).ofReal_comp.mul_const e).const_add z₀
  have hcomp := (hasFDerivAt_eq_partialXY hv).comp_hasDerivAt ρ hlin
  refine hcomp.congr_deriv ?_
  simp [e, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, smul_eq_mul]

lemma hasDerivAt_polar_angular {v : ℂ → ℝ} {z₀ : ℂ} {ρ θ : ℝ}
    (hv : DifferentiableAt ℝ v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :
    HasDerivAt (fun φ : ℝ => v (z₀ + (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
      (ρ * (-Real.sin θ * partialX v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            Real.cos θ * partialY v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) θ := by
  set e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hexp : HasDerivAt (fun φ : ℝ => Complex.exp ((φ : ℂ) * Complex.I)) (Complex.I * e) θ := by
    have h1 : HasDerivAt (fun φ : ℝ => (φ : ℂ) * Complex.I) Complex.I θ := by
      simpa [one_mul] using (hasDerivAt_id θ).ofReal_comp.mul_const Complex.I
    exact (h1.cexp).congr_deriv (by dsimp [e]; ring)
  have hcurve : HasDerivAt (fun φ : ℝ => z₀ + (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
      ((ρ : ℂ) * (Complex.I * e)) θ :=
    (hexp.const_mul (ρ : ℂ)).const_add z₀
  have hcomp := (hasFDerivAt_eq_partialXY hv).comp_hasDerivAt θ hcurve
  refine hcomp.congr_deriv ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, e]
  have hre : ((ρ : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))).re = -(ρ * Real.sin θ) := by
    simp [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have him : ((ρ : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))).im = ρ * Real.cos θ := by
    simp [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [hre, him]
  ring

/-- Polar gradient identity `(u_ρ)² + (u_θ / ρ)² = |∇v|²`. -/
lemma polar_grad_sq_eq (θ vx vy : ℝ) :
    (Real.cos θ * vx + Real.sin θ * vy) ^ 2 +
      (-Real.sin θ * vx + Real.cos θ * vy) ^ 2 = vx ^ 2 + vy ^ 2 := by
  have hcs := Real.cos_sq_add_sin_sq θ
  linear_combination (vx ^ 2 + vy ^ 2) * hcs

/-- Cauchy–Riemann formulas for `v = Re H` where `H : ℂ → ℂ` is holomorphic on an open set `U`:
    `v` is `C²` on `U`, `|∇v|² = |H'|²`, and `Δv = 0`. -/
theorem re_holomorphic_grad_and_laplacian {U : Set ℂ} (hU : IsOpen U) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H U) :
    ContDiffOn ℝ 2 (fun z => (H z).re) U ∧
    (∀ z ∈ U, partialX (fun w => (H w).re) z = (deriv H z).re ∧
      partialY (fun w => (H w).re) z = -(deriv H z).im ∧
      gradSqReal (fun w => (H w).re) z = ‖deriv H z‖ ^ 2 ∧
      laplacianReal (fun w => (H w).re) z = 0) := by
  have hH_an : AnalyticOnNhd ℂ H U := hH.analyticOnNhd hU
  have hH_cd : ContDiffOn ℝ 2 H U :=
    ((hH_an.contDiffOn hU.uniqueDiffOn).of_le le_top).restrict_scalars ℝ
  have hre_cd : ContDiffOn ℝ 2 (fun z => (H z).re) U :=
    Complex.reCLM.contDiff.comp_contDiffOn hH_cd
  have hpxy : ∀ z ∈ U,
      partialX (fun w => (H w).re) z = (deriv H z).re ∧
      partialY (fun w => (H w).re) z = -(deriv H z).im := by
    intro z hz
    have hdH := (hH.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hfd_H : HasFDerivAt H (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv H z)) z :=
      hdH.hasFDerivAt
    have hfd_re : HasFDerivAt (fun w => (H w).re)
        (Complex.reCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv H z)).restrictScalars ℝ)) z :=
      Complex.reCLM.hasFDerivAt.comp z (hfd_H.restrictScalars ℝ)
    have hfderiv_eq := hfd_re.fderiv
    constructor
    · simp [partialX, hfderiv_eq]
    · simp [partialY, hfderiv_eq]
  refine ⟨hre_cd, fun z hz => ?_⟩
  obtain ⟨hpx, hpy⟩ := hpxy z hz
  have hgsq : gradSqReal (fun w => (H w).re) z = ‖deriv H z‖ ^ 2 := by
    rw [gradSqReal, hpx, hpy, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hH'_diff : DifferentiableOn ℂ (deriv H) U :=
    (hH_an.deriv).differentiableOn
  have hdH' := (hH'_diff.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hpx_ev : partialX (fun w => (H w).re) =ᶠ[𝓝 z] fun w => (deriv H w).re :=
    Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw => (hpxy w hw).1)
  have hpy_ev : partialY (fun w => (H w).re) =ᶠ[𝓝 z] fun w => -(deriv H w).im :=
    Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw => (hpxy w hw).2)
  have hfd_H' : HasFDerivAt (deriv H)
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (deriv H) z)) z := hdH'.hasFDerivAt
  have hpxx : partialX (partialX (fun w => (H w).re)) z = (deriv (deriv H) z).re := by
    have h1 : HasFDerivAt (fun w => (deriv H w).re)
        (Complex.reCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (deriv H) z)).restrictScalars ℝ)) z :=
      Complex.reCLM.hasFDerivAt.comp z (hfd_H'.restrictScalars ℝ)
    have h2 : fderiv ℝ (partialX (fun w => (H w).re)) z = fderiv ℝ (fun w => (deriv H w).re) z :=
      hpx_ev.fderiv_eq
    simp [partialX, h2, h1.fderiv]
  have hpyy : partialY (partialY (fun w => (H w).re)) z = -(deriv (deriv H) z).re := by
    have h1 : HasFDerivAt (fun w => -(deriv H w).im)
        ((-Complex.imCLM).comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (deriv H) z)).restrictScalars ℝ)) z :=
      ((-Complex.imCLM).hasFDerivAt).comp z (hfd_H'.restrictScalars ℝ)
    have h2 : fderiv ℝ (partialY (fun w => (H w).re)) z = fderiv ℝ (fun w => -(deriv H w).im) z :=
      hpy_ev.fderiv_eq
    simp [partialY, h2, h1.fderiv]
  exact ⟨hpx, hpy, hgsq, by rw [laplacianReal, hpxx, hpyy, add_neg_cancel]⟩

/-- Positive part `(Re H)_+` of a holomorphic function on `B(z₀, R)` is an `IsSubharmonicPhase`. -/
theorem isSubharmonicPhase_re_pos_part {z₀ : ℂ} {R : ℝ} {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (Metric.ball z₀ R)) :
    IsSubharmonicPhase (fun z => max (H z).re 0) z₀ R := by
  have hre_cont : ContinuousOn (fun z => (H z).re) (Metric.ball z₀ R) :=
    Complex.continuous_re.comp_continuousOn hH.continuousOn
  have hmax_cont : ContinuousOn (fun z => max (H z).re 0) (Metric.ball z₀ R) :=
    continuous_max.comp_continuousOn (hre_cont.prodMk continuousOn_const)
  have hU_open : IsOpen {z ∈ Metric.ball z₀ R | 0 < max (H z).re 0} := by
    have h1 : IsOpen (Metric.ball z₀ R ∩ (fun z => max (H z).re 0) ⁻¹' Set.Ioi 0) :=
      hmax_cont.isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioi
    convert h1 using 1; ext z; simp
  have heq_pos : ∀ z ∈ {z ∈ Metric.ball z₀ R | 0 < max (H z).re 0},
      max (H z).re 0 = (H z).re := fun z hz => by
    have hpos : 0 < (H z).re := by
      rcases lt_max_iff.mp hz.2 with h | h
      · exact h
      · exact absurd h (lt_irrefl 0)
    exact max_eq_left hpos.le
  have hH_pos : DifferentiableOn ℂ H {z ∈ Metric.ball z₀ R | 0 < max (H z).re 0} :=
    hH.mono (fun _ hz => hz.1)
  obtain ⟨hcd_re, hprop_re⟩ := re_holomorphic_grad_and_laplacian hU_open hH_pos
  have hH'_cont : ContinuousOn (deriv H) (Metric.ball z₀ R) :=
    ((hH.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn
  refine
    { nonneg := fun _ _ => le_max_right _ _
      continuousOn := hmax_cont
      grad_bounded := fun r hr0 hrR => by
        have hcomp : IsCompact (Metric.closedBall z₀ r) := isCompact_closedBall z₀ r
        have hcsub : Metric.closedBall z₀ r ⊆ Metric.ball z₀ R := Metric.closedBall_subset_ball hrR
        obtain ⟨L, hL⟩ := hcomp.exists_bound_of_continuousOn (hH'_cont.mono hcsub)
        refine ⟨max L 0, le_max_right _ _, fun z hz hpos => ?_⟩
        have hzU : z ∈ {w ∈ Metric.ball z₀ R | 0 < max (H w).re 0} := ⟨hcsub hz, hpos⟩
        have hev : (fun w => max (H w).re 0) =ᶠ[𝓝 z] fun w => (H w).re :=
          Filter.eventually_of_mem (hU_open.mem_nhds hzU) heq_pos
        have hg_eq : gradSqReal (fun w => max (H w).re 0) z = gradSqReal (fun w => (H w).re) z := by
          simp [gradSqReal, partialX, partialY, hev.fderiv_eq]
        rw [hg_eq, (hprop_re z hzU).2.2.1]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hL z hz).trans (le_max_left _ _)) 2
      contDiffOn_pos := hcd_re.congr heq_pos
      laplacian_nonneg_pos := fun z hz hpos => by
        have hzU : z ∈ {w ∈ Metric.ball z₀ R | 0 < max (H w).re 0} := ⟨hz, hpos⟩
        have hev : (fun w => max (H w).re 0) =ᶠ[𝓝 z] fun w => (H w).re :=
          Filter.eventually_of_mem (hU_open.mem_nhds hzU) heq_pos
        have hpx_ev : partialX (fun w => max (H w).re 0) =ᶠ[𝓝 z] partialX (fun w => (H w).re) :=
          Filter.eventually_of_mem (hU_open.mem_nhds hzU) (fun w hw => by
            have hevw : (fun u => max (H u).re 0) =ᶠ[𝓝 w] fun u => (H u).re :=
              Filter.eventually_of_mem (hU_open.mem_nhds hw) heq_pos
            simp [partialX, hevw.fderiv_eq])
        have hpy_ev : partialY (fun w => max (H w).re 0) =ᶠ[𝓝 z] partialY (fun w => (H w).re) :=
          Filter.eventually_of_mem (hU_open.mem_nhds hzU) (fun w hw => by
            have hevw : (fun u => max (H u).re 0) =ᶠ[𝓝 w] fun u => (H u).re :=
              Filter.eventually_of_mem (hU_open.mem_nhds hw) heq_pos
            simp [partialY, hevw.fderiv_eq])
        have hlap_eq : laplacianReal (fun w => max (H w).re 0) z =
            laplacianReal (fun w => (H w).re) z := by
          simp [laplacianReal, partialX, partialY, hpx_ev.fderiv_eq, hpy_ev.fderiv_eq]
        rw [hlap_eq, (hprop_re z hzU).2.2.2] }

/-- `log⁺ |H(z)| = max (log ‖H z‖) 0` for a holomorphic function `H` on `B(z₀, R)` is an
    `IsSubharmonicPhase`. -/
theorem isSubharmonicPhase_log_norm_pos {z₀ : ℂ} {R : ℝ} {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (Metric.ball z₀ R)) :
    IsSubharmonicPhase (fun z => max (Real.log ‖H z‖) 0) z₀ R := by
  -- Note `Real.log ‖H z‖ > 0 ↔ 1 < ‖H z‖`, so on `{w > 0}` we have `H z ≠ 0` and locally
  -- `Real.log ‖H z‖ = (Complex.log (H z / H z_1) + ...).re`!
  have hw_cont : ContinuousOn (fun z => max (Real.log ‖H z‖) 0) (Metric.ball z₀ R) := by
    intro z hz
    by_cases hHz : H z = 0
    · -- Near `z` with `H z = 0`, `‖H w‖ < 1`, so `max (log ‖H w‖) 0 = 0`!
      have hH_c : ContinuousAt H z := hH.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz)
      have hlt : ∀ᶠ w in 𝓝 z, ‖H w‖ < 1 := by
        have hnorm : Tendsto (fun w => ‖H w‖) (𝓝 z) (𝓝 0) := by
          simpa [hHz] using hH_c.norm.tendsto
        exact hnorm.eventually (Iio_mem_nhds one_pos)
      have hev : (fun w => max (Real.log ‖H w‖) 0) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hlt] with w hw
        have hlog : Real.log ‖H w‖ ≤ 0 := by
          rcases eq_or_lt_of_le (norm_nonneg (H w)) with h0 | hpos
          · rw [← h0, Real.log_zero]
          · exact Real.log_nonpos hpos.le hw.le
        exact max_eq_right hlog
      exact ((continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℝ)) z).congr hev.symm).continuousWithinAt
    · have hH_c : ContinuousAt H z := hH.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz)
      have hlog_c : ContinuousAt (fun w => Real.log ‖H w‖) z :=
        ContinuousAt.comp (g := Real.log) (f := fun w => ‖H w‖)
          (Real.continuousAt_log (norm_ne_zero_iff.mpr hHz)) hH_c.norm
      exact (continuous_max.continuousAt.comp (hlog_c.prodMk continuousAt_const)).continuousWithinAt
  have hU_open : IsOpen {z ∈ Metric.ball z₀ R | 0 < max (Real.log ‖H z‖) 0} := by
    have h1 : IsOpen (Metric.ball z₀ R ∩ (fun z => max (Real.log ‖H z‖) 0) ⁻¹' Set.Ioi 0) :=
      hw_cont.isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioi
    convert h1 using 1; ext z; simp
  have hnorm_gt1 : ∀ z ∈ {w ∈ Metric.ball z₀ R | 0 < max (Real.log ‖H w‖) 0}, 1 < ‖H z‖ := by
    intro z hz
    have hlog_pos : 0 < Real.log ‖H z‖ := (lt_max_iff.mp hz.2).resolve_right (lt_irrefl 0)
    by_contra hle
    push_neg at hle
    rcases eq_or_lt_of_le (norm_nonneg (H z)) with h0 | hpos
    · rw [← h0, Real.log_zero] at hlog_pos; exact lt_irrefl 0 hlog_pos
    · linarith [Real.log_nonpos hpos.le hle]
  -- Local holomorphic log representation near every point `z ∈ U`:
  have hlocal : ∀ z ∈ {w ∈ Metric.ball z₀ R | 0 < max (Real.log ‖H w‖) 0},
      ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧ V ⊆ {w ∈ Metric.ball z₀ R | 0 < max (Real.log ‖H w‖) 0} ∧
      ∃ L : ℂ → ℂ, DifferentiableOn ℂ L V ∧
        (∀ w ∈ V, max (Real.log ‖H w‖) 0 = (L w).re) ∧
        (∀ w ∈ V, deriv L w = deriv H w / H w) := by
    intro z hz
    have hHz_ne : H z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one (hnorm_gt1 z hz))
    have hH_c : ContinuousAt H z := hH.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz.1)
    let V : Set ℂ := {w ∈ Metric.ball z₀ R | 0 < max (Real.log ‖H w‖) 0} ∩
      {w : ℂ | ‖H w / H z - 1‖ < 1}
    have hV_open : IsOpen V := by
      have hcont_q : ContinuousOn (fun w => ‖H w / H z - 1‖) (Metric.ball z₀ R) :=
        ((hH.continuousOn.div_const (H z)).sub continuousOn_const).norm
      have hopen2 : IsOpen (Metric.ball z₀ R ∩ (fun w => ‖H w / H z - 1‖) ⁻¹' Set.Iio 1) :=
        hcont_q.isOpen_inter_preimage Metric.isOpen_ball isOpen_Iio
      have : V = {w ∈ Metric.ball z₀ R | 0 < max (Real.log ‖H w‖) 0} ∩
          (Metric.ball z₀ R ∩ (fun w => ‖H w / H z - 1‖) ⁻¹' Set.Iio 1) := by
        ext w; simp only [V, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Iio]
        tauto
      rw [this]
      exact hU_open.inter hopen2
    have hzV : z ∈ V := ⟨hz, by simp [div_self hHz_ne]⟩
    let L : ℂ → ℂ := fun w => Complex.log (H w / H z) + (Real.log ‖H z‖ : ℂ)
    have hL_diff : DifferentiableOn ℂ L V := by
      intro w hw
      have hmem : 0 < (H w / H z).re := by
        have h1 : ‖H w / H z - 1‖ < 1 := hw.2
        have h2 : |(H w / H z - 1).re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm _) h1
        have h3 := (abs_lt.mp h2).1
        simp only [Complex.sub_re, Complex.one_re] at h3
        linarith
      have hlog_d : DifferentiableAt ℂ Complex.log (H w / H z) :=
        (Complex.hasDerivAt_log (Or.inl hmem)).differentiableAt
      have hq_d : DifferentiableAt ℂ (fun u => H u / H z) w :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hw.1.1)).div_const (H z)
      exact ((hlog_d.comp w hq_d).add_const _).differentiableWithinAt
    have hL_re : ∀ w ∈ V, max (Real.log ‖H w‖) 0 = (L w).re := by
      intro w hw
      have hHw_ne : H w ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one (hnorm_gt1 w hw.1))
      have hlog_pos : 0 < Real.log ‖H w‖ := Real.log_pos (hnorm_gt1 w hw.1)
      rw [max_eq_left hlog_pos.le]
      simp only [L, Complex.add_re, Complex.log_re, Complex.ofReal_re, norm_div]
      rw [Real.log_div (norm_ne_zero_iff.mpr hHw_ne) (norm_ne_zero_iff.mpr hHz_ne)]
      ring
    have hL_deriv : ∀ w ∈ V, deriv L w = deriv H w / H w := by
      intro w hw
      have hmem : 0 < (H w / H z).re := by
        have h1 : ‖H w / H z - 1‖ < 1 := hw.2
        have h2 : |(H w / H z - 1).re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm _) h1
        have h3 := (abs_lt.mp h2).1
        simp only [Complex.sub_re, Complex.one_re] at h3
        linarith
      have hHw_ne : H w ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one (hnorm_gt1 w hw.1))
      have hdH := (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hw.1.1)).hasDerivAt
      have hdq : HasDerivAt (fun u => H u / H z) (deriv H w / H z) w := hdH.div_const (H z)
      have hdL : HasDerivAt L ((H w / H z)⁻¹ * (deriv H w / H z)) w := by
        simpa [L, Function.comp_def] using ((Complex.hasDerivAt_log (Or.inl hmem)).comp w hdq).add_const (Real.log ‖H z‖ : ℂ)
      rw [hdL.deriv]
      field_simp [hHz_ne, hHw_ne]
    exact ⟨V, hV_open, hzV, fun _ hw => hw.1, L, hL_diff, hL_re, hL_deriv⟩
  have hH'_cont : ContinuousOn (deriv H) (Metric.ball z₀ R) :=
    ((hH.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn
  refine
    { nonneg := fun _ _ => le_max_right _ _
      continuousOn := hw_cont
      grad_bounded := fun r hr0 hrR => by
        have hcomp : IsCompact (Metric.closedBall z₀ r) := isCompact_closedBall z₀ r
        have hcsub : Metric.closedBall z₀ r ⊆ Metric.ball z₀ R := Metric.closedBall_subset_ball hrR
        obtain ⟨L0, hL0⟩ := hcomp.exists_bound_of_continuousOn (hH'_cont.mono hcsub)
        refine ⟨max L0 0, le_max_right _ _, fun z hz hpos => ?_⟩
        have hzU : z ∈ {w ∈ Metric.ball z₀ R | 0 < max (Real.log ‖H w‖) 0} := ⟨hcsub hz, hpos⟩
        obtain ⟨V, hV_open, hzV, _, L, hL_diff, hL_re, hL_deriv⟩ := hlocal z hzU
        obtain ⟨_, hL_prop⟩ := re_holomorphic_grad_and_laplacian hV_open hL_diff
        have hev : (fun w => max (Real.log ‖H w‖) 0) =ᶠ[𝓝 z] fun w => (L w).re :=
          Filter.eventually_of_mem (hV_open.mem_nhds hzV) hL_re
        have hg_eq : gradSqReal (fun w => max (Real.log ‖H w‖) 0) z = gradSqReal (fun w => (L w).re) z := by
          simp [gradSqReal, partialX, partialY, hev.fderiv_eq]
        rw [hg_eq, (hL_prop z hzV).2.2.1, hL_deriv z hzV, norm_div]
        have hHz_gt1 : 1 < ‖H z‖ := hnorm_gt1 z hzU
        have hdiv_le : ‖deriv H z‖ / ‖H z‖ ≤ max L0 0 :=
          (div_le_self (norm_nonneg _) hHz_gt1.le).trans ((hL0 z hz).trans (le_max_left _ _))
        exact pow_le_pow_left₀ (by positivity) hdiv_le 2
      contDiffOn_pos := by
        intro z hz
        obtain ⟨V, hV_open, hzV, _, L, hL_diff, hL_re, _⟩ := hlocal z hz
        obtain ⟨hcd_L, _⟩ := re_holomorphic_grad_and_laplacian hV_open hL_diff
        have hev : (fun w => max (Real.log ‖H w‖) 0) =ᶠ[𝓝 z] fun w => (L w).re :=
          Filter.eventually_of_mem (hV_open.mem_nhds hzV) hL_re
        exact ((hcd_L.contDiffAt (hV_open.mem_nhds hzV)).congr_of_eventuallyEq hev).contDiffWithinAt
      laplacian_nonneg_pos := fun z hz hpos => by
        have hzU : z ∈ {w ∈ Metric.ball z₀ R | 0 < max (Real.log ‖H w‖) 0} := ⟨hz, hpos⟩
        obtain ⟨V, hV_open, hzV, _, L, hL_diff, hL_re, _⟩ := hlocal z hzU
        obtain ⟨_, hL_prop⟩ := re_holomorphic_grad_and_laplacian hV_open hL_diff
        have hpx_ev : partialX (fun w => max (Real.log ‖H w‖) 0) =ᶠ[𝓝 z] partialX (fun w => (L w).re) :=
          Filter.eventually_of_mem (hV_open.mem_nhds hzV) (fun w hw => by
            have hevw : (fun u => max (Real.log ‖H u‖) 0) =ᶠ[𝓝 w] fun u => (L u).re :=
              Filter.eventually_of_mem (hV_open.mem_nhds hw) hL_re
            simp [partialX, hevw.fderiv_eq])
        have hpy_ev : partialY (fun w => max (Real.log ‖H w‖) 0) =ᶠ[𝓝 z] partialY (fun w => (L w).re) :=
          Filter.eventually_of_mem (hV_open.mem_nhds hzV) (fun w hw => by
            have hevw : (fun u => max (Real.log ‖H u‖) 0) =ᶠ[𝓝 w] fun u => (L u).re :=
              Filter.eventually_of_mem (hV_open.mem_nhds hw) hL_re
            simp [partialY, hevw.fderiv_eq])
        have hlap_eq : laplacianReal (fun w => max (Real.log ‖H w‖) 0) z =
            laplacianReal (fun w => (L w).re) z := by
          simp [laplacianReal, partialX, partialY, hpx_ev.fderiv_eq, hpy_ev.fderiv_eq]
        rw [hlap_eq, (hL_prop z hzV).2.2.2] }

/-! ### Part 2: Smooth Convex Truncation `ψ_ε` and Global `C²` Regularization `w_ε = ψ_ε ∘ w` -/

/-- `C²` convex nondecreasing approximation `ψ_ε(t)` of `max t 0`, vanishing identically on `(-∞, ε]`
    and agreeing with `t - (3/2) ε` on `[2ε, ∞)`. -/
def smoothPosApprox (ε t : ℝ) : ℝ :=
  if t ≤ ε then 0
  else if t < 2 * ε then
    let s := (t - ε) / ε
    ε * (s ^ 3 - (1 / 2 : ℝ) * s ^ 4)
  else t - (3 / 2 : ℝ) * ε

/-- First derivative `ψ_ε'(t)` of `smoothPosApprox ε`. -/
def smoothPosApproxDeriv (ε t : ℝ) : ℝ :=
  if t ≤ ε then 0
  else if t < 2 * ε then
    let s := (t - ε) / ε
    3 * s ^ 2 - 2 * s ^ 3
  else 1

/-- Second derivative `ψ_ε''(t)` of `smoothPosApprox ε`. -/
def smoothPosApproxDeriv2 (ε t : ℝ) : ℝ :=
  if t ≤ ε then 0
  else if t < 2 * ε then
    let s := (t - ε) / ε
    (6 / ε) * s * (1 - s)
  else 0

lemma smoothPosApprox_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ smoothPosApprox ε t := by
  unfold smoothPosApprox
  split_ifs with h1 h2
  · exact le_rfl
  · have hs0 : 0 ≤ (t - ε) / ε := div_nonneg (by linarith) hε.le
    have hs1 : (t - ε) / ε ≤ 1 := (div_le_one hε).mpr (by linarith)
    have hpoly : 0 ≤ ((t - ε) / ε) ^ 3 - (1 / 2 : ℝ) * ((t - ε) / ε) ^ 4 := by
      have : ((t - ε) / ε) ^ 3 - (1 / 2 : ℝ) * ((t - ε) / ε) ^ 4 =
          ((t - ε) / ε) ^ 3 * (1 - (1 / 2 : ℝ) * ((t - ε) / ε)) := by ring
      rw [this]
      exact mul_nonneg (pow_nonneg hs0 3) (by linarith)
    exact mul_nonneg hε.le hpoly
  · linarith

lemma smoothPosApprox_le_max {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    smoothPosApprox ε t ≤ max t 0 := by
  unfold smoothPosApprox
  split_ifs with h1 h2
  · exact le_max_right _ _
  · have hs0 : 0 ≤ (t - ε) / ε := div_nonneg (by linarith) hε.le
    have hs1 : (t - ε) / ε ≤ 1 := (div_le_one hε).mpr (by linarith)
    have hpoly : ((t - ε) / ε) ^ 3 - (1 / 2 : ℝ) * ((t - ε) / ε) ^ 4 ≤ (t - ε) / ε := by
      nlinarith [sq_nonneg ((t - ε) / ε), sq_nonneg (1 - (t - ε) / ε)]
    have hmul : ε * (((t - ε) / ε) ^ 3 - (1 / 2 : ℝ) * ((t - ε) / ε) ^ 4) ≤ ε * ((t - ε) / ε) :=
      mul_le_mul_of_nonneg_left hpoly hε.le
    rw [mul_div_cancel₀ _ hε.ne'] at hmul
    exact (by linarith : ε * (((t - ε) / ε) ^ 3 - (1 / 2 : ℝ) * ((t - ε) / ε) ^ 4) ≤ t).trans
      (le_max_left _ _)
  · exact (by linarith : t - (3 / 2 : ℝ) * ε ≤ t).trans (le_max_left _ _)

lemma smoothPosApprox_ge_sub {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    max t 0 - 2 * ε ≤ smoothPosApprox ε t := by
  unfold smoothPosApprox
  split_ifs with h1 h2
  · rcases le_or_gt t 0 with ht | ht
    · rw [max_eq_right ht]; linarith
    · rw [max_eq_left ht.le]; linarith
  · have hnn : 0 ≤ ε * (((t - ε) / ε) ^ 3 - (1 / 2 : ℝ) * ((t - ε) / ε) ^ 4) := by
      have hs0 : 0 ≤ (t - ε) / ε := div_nonneg (by linarith) hε.le
      have hs1 : (t - ε) / ε ≤ 1 := (div_le_one hε).mpr (by linarith)
      have : ((t - ε) / ε) ^ 3 - (1 / 2 : ℝ) * ((t - ε) / ε) ^ 4 =
          ((t - ε) / ε) ^ 3 * (1 - (1 / 2 : ℝ) * ((t - ε) / ε)) := by ring
      rw [this]
      exact mul_nonneg hε.le (mul_nonneg (pow_nonneg hs0 3) (by linarith))
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ t)]
    linarith
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ t)]
    linarith

lemma smoothPosApproxDeriv_bounds {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ smoothPosApproxDeriv ε t ∧ smoothPosApproxDeriv ε t ≤ 1 := by
  unfold smoothPosApproxDeriv
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · have hs0 : 0 ≤ (t - ε) / ε := div_nonneg (by linarith) hε.le
    have hs1 : (t - ε) / ε ≤ 1 := (div_le_one hε).mpr (by linarith)
    constructor
    · nlinarith [sq_nonneg ((t - ε) / ε)]
    · have hid : 1 - (3 * ((t - ε) / ε) ^ 2 - 2 * ((t - ε) / ε) ^ 3) =
          (1 - (t - ε) / ε) ^ 2 * (1 + 2 * ((t - ε) / ε)) := by ring
      have : 0 ≤ (1 - (t - ε) / ε) ^ 2 * (1 + 2 * ((t - ε) / ε)) := by positivity
      linarith
  · exact ⟨zero_le_one, le_rfl⟩

lemma smoothPosApproxDeriv2_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ smoothPosApproxDeriv2 ε t := by
  unfold smoothPosApproxDeriv2
  split_ifs with h1 h2
  · exact le_rfl
  · have hs0 : 0 ≤ (t - ε) / ε := div_nonneg (by linarith) hε.le
    have hs1 : (t - ε) / ε ≤ 1 := (div_le_one hε).mpr (by linarith)
    have h1ms : 0 ≤ 1 - (t - ε) / ε := sub_nonneg.mpr hs1
    positivity
  · exact le_rfl

lemma smoothPosApproxDeriv_eq_zero_of_le {ε t : ℝ} (ht : t ≤ ε) :
    smoothPosApproxDeriv ε t = 0 := by
  unfold smoothPosApproxDeriv; rw [if_pos ht]

lemma smoothPosApproxDeriv_eq_one_of_ge {ε t : ℝ} (hε : 0 < ε) (ht : 2 * ε ≤ t) :
    smoothPosApproxDeriv ε t = 1 := by
  unfold smoothPosApproxDeriv
  rw [if_neg (by linarith), if_neg (by linarith)]

lemma smoothPosApprox_hasDerivAt {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (smoothPosApprox ε) (smoothPosApproxDeriv ε t) t := by
  rcases lt_trichotomy t ε with hlt | heq | hgt
  · have hev : smoothPosApprox ε =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) (fun x hx => by
        unfold smoothPosApprox; rw [if_pos (le_of_lt hx)])
    have hval : smoothPosApproxDeriv ε t = 0 := smoothPosApproxDeriv_eq_zero_of_le hlt.le
    rw [hval]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · subst t
    -- At `t = ε`: derivative is `0` since `|ψ_ε(x)| ≤ (x - ε)^3 / ε^2` for `x ∈ (ε, 2ε)`.
    have hval : smoothPosApproxDeriv ε ε = 0 := smoothPosApproxDeriv_eq_zero_of_le le_rfl
    rw [hval, hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min hε (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < η * ε ^ 2))))] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hh1 : |h| < ε := lt_of_lt_of_le hh (min_le_left _ _)
    have hh2 : |h| < Real.sqrt (η * ε ^ 2) := lt_of_lt_of_le hh (min_le_right _ _)
    rw [dist_zero_right, Real.norm_eq_abs]
    simp only [smul_eq_mul, smoothPosApprox, le_refl, ↓reduceIte, sub_zero]
    by_cases hhle : ε + h ≤ ε
    · rw [if_pos hhle, mul_zero, abs_zero]; exact hη
    · have hhpos : 0 < h := by linarith
      have hh2e : ε + h < 2 * ε := by linarith [(abs_lt.mp hh1).2]
      rw [if_neg hhle, if_pos hh2e]
      have hsimp : h⁻¹ * (ε * (((ε + h - ε) / ε) ^ 3 - 1 / 2 * ((ε + h - ε) / ε) ^ 4)) =
          (h ^ 2 / ε ^ 2) * (1 - h / (2 * ε)) := by
        field_simp [hε.ne', hhpos.ne']; ring
      rw [hsimp, abs_of_nonneg (by
        have : h / (2 * ε) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        exact mul_nonneg (by positivity) (by linarith))]
      have hsq : h ^ 2 < η * ε ^ 2 := by
        have hlt_sq := pow_lt_pow_left₀ hh2 (abs_nonneg h) two_ne_zero
        rw [sq_abs, Real.sq_sqrt (by positivity)] at hlt_sq
        exact hlt_sq
      have hdiv_lt : h ^ 2 / ε ^ 2 < η := (div_lt_iff₀ (sq_pos_of_pos hε)).mpr hsq
      have hfac : 1 - h / (2 * ε) ≤ 1 := by linarith [div_nonneg hhpos.le (by positivity : (0 : ℝ) ≤ 2 * ε)]
      nlinarith [div_nonneg (sq_nonneg h) (sq_nonneg ε)]
  · rcases lt_trichotomy t (2 * ε) with hlt2 | heq2 | hgt2
    · have hev : smoothPosApprox ε =ᶠ[𝓝 t]
          fun x => ε * (((x - ε) / ε) ^ 3 - (1 / 2 : ℝ) * ((x - ε) / ε) ^ 4) := by
        filter_upwards [Ioo_mem_nhds hgt hlt2] with x hx
        unfold smoothPosApprox
        rw [if_neg (not_le_of_gt hx.1), if_pos hx.2]
      have hs : HasDerivAt (fun x : ℝ => (x - ε) / ε) (1 / ε) t := by
        simpa using ((hasDerivAt_id' t).sub_const ε).div_const ε
      have hd : HasDerivAt (fun x : ℝ => ε * (((x - ε) / ε) ^ 3 - (1 / 2 : ℝ) * ((x - ε) / ε) ^ 4))
          (smoothPosApproxDeriv ε t) t := by
        have h1 := ((hs.fun_pow 3).fun_sub ((hs.fun_pow 4).const_mul (1 / 2 : ℝ))).const_mul ε
        refine h1.congr_deriv ?_
        unfold smoothPosApproxDeriv
        rw [if_neg (not_le_of_gt hgt), if_pos hlt2]
        simp only [Nat.reduceSub, Nat.cast_ofNat]
        field_simp [hε.ne']
        ring
      exact hd.congr_of_eventuallyEq hev
    · subst t
      -- At `t = 2ε`: derivative is `1`!
      have hval : smoothPosApproxDeriv ε (2 * ε) = 1 :=
        smoothPosApproxDeriv_eq_one_of_ge hε le_rfl
      rw [hval, hasDerivAt_iff_tendsto_slope_zero]
      rw [Metric.tendsto_nhds]
      intro η hη
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min hε (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < η * ε ^ 2 / 3))))] with h hne hh
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      have hh1 : |h| < ε := lt_of_lt_of_le hh (min_le_left _ _)
      have hh2 : |h| < Real.sqrt (η * ε ^ 2 / 3) := lt_of_lt_of_le hh (min_le_right _ _)
      rw [dist_eq_norm, Real.norm_eq_abs]
      have hbase : smoothPosApprox ε (2 * ε) = (1 / 2 : ℝ) * ε := by
        unfold smoothPosApprox
        rw [if_neg (by linarith), if_neg (lt_irrefl _)]; ring
      by_cases hhge : 0 ≤ h
      · have hval2 : smoothPosApprox ε (2 * ε + h) = 2 * ε + h - (3 / 2 : ℝ) * ε := by
          unfold smoothPosApprox
          rw [if_neg (by linarith), if_neg (by linarith)]
        by_cases hh0 : h = 0
        · exact absurd hh0 hne
        · rw [smul_eq_mul, hval2, hbase]
          have : h⁻¹ * (2 * ε + h - 3 / 2 * ε - 1 / 2 * ε) - 1 = 0 := by
            field_simp [hh0]; ring
          rw [this, abs_zero]; exact hη
      · push_neg at hhge
        have hgt_e : ε < 2 * ε + h := by linarith [(abs_lt.mp hh1).1]
        have hval2 : smoothPosApprox ε (2 * ε + h) =
            ε * (((2 * ε + h - ε) / ε) ^ 3 - (1 / 2 : ℝ) * ((2 * ε + h - ε) / ε) ^ 4) := by
          unfold smoothPosApprox
          rw [if_neg (not_le_of_gt hgt_e), if_pos (by linarith)]
        rw [smul_eq_mul, hval2, hbase]
        have hid : h⁻¹ * (ε * (((2 * ε + h - ε) / ε) ^ 3 - 1 / 2 * ((2 * ε + h - ε) / ε) ^ 4) - 1 / 2 * ε) - 1 =
            -((h ^ 2 / ε ^ 2) * (1 + h / (2 * ε))) := by
          field_simp [hε.ne', hhge.ne]; ring
        rw [hid, abs_neg, abs_of_nonneg (by
          have : -1 ≤ h / (2 * ε) := by
            rw [le_div_iff₀ (by positivity)]; linarith [(abs_lt.mp hh1).1]
          exact mul_nonneg (by positivity) (by linarith))]
        have hsq : h ^ 2 < η * ε ^ 2 / 3 := by
          have hlt_sq := pow_lt_pow_left₀ hh2 (abs_nonneg h) two_ne_zero
          rw [sq_abs, Real.sq_sqrt (by positivity)] at hlt_sq
          exact hlt_sq
        have hdiv_lt : h ^ 2 / ε ^ 2 < η / 3 := by
          rw [div_lt_div_iff₀ (sq_pos_of_pos hε) (by norm_num)]; linarith
        have hfac : 1 + h / (2 * ε) ≤ 1 := by
          have : h / (2 * ε) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hhge.le (by positivity)
          linarith
        nlinarith [div_nonneg (sq_nonneg h) (sq_nonneg ε)]
    · have hev : smoothPosApprox ε =ᶠ[𝓝 t] fun x => x - (3 / 2 : ℝ) * ε :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt2) (fun x hx => by
          unfold smoothPosApprox
          rw [if_neg (by linarith [Set.mem_Ioi.mp hx]), if_neg (by linarith [Set.mem_Ioi.mp hx])])
      have hval : smoothPosApproxDeriv ε t = 1 :=
        smoothPosApproxDeriv_eq_one_of_ge hε hgt2.le
      rw [hval]
      exact ((hasDerivAt_id t).sub_const ((3 / 2 : ℝ) * ε)).congr_of_eventuallyEq hev

lemma smoothPosApproxDeriv_hasDerivAt {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (smoothPosApproxDeriv ε) (smoothPosApproxDeriv2 ε t) t := by
  rcases lt_trichotomy t ε with hlt | heq | hgt
  · have hev : smoothPosApproxDeriv ε =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) (fun x hx => smoothPosApproxDeriv_eq_zero_of_le (le_of_lt hx))
    have hval : smoothPosApproxDeriv2 ε t = 0 := by unfold smoothPosApproxDeriv2; rw [if_pos hlt.le]
    rw [hval]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · subst t
    have hval : smoothPosApproxDeriv2 ε ε = 0 := by unfold smoothPosApproxDeriv2; rw [if_pos le_rfl]
    rw [hval, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro η hη
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min hε (by positivity : (0 : ℝ) < η * ε ^ 2 / 4)))] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hh1 : |h| < ε := lt_of_lt_of_le hh (min_le_left _ _)
    have hh2 : |h| < η * ε ^ 2 / 4 := lt_of_lt_of_le hh (min_le_right _ _)
    rw [dist_zero_right, Real.norm_eq_abs, smul_eq_mul]
    simp only [smoothPosApproxDeriv, le_refl, ↓reduceIte, sub_zero]
    by_cases hhle : ε + h ≤ ε
    · rw [if_pos hhle, mul_zero, abs_zero]; exact hη
    · have hhpos : 0 < h := by linarith
      rw [if_neg hhle, if_pos (by linarith [(abs_lt.mp hh1).2])]
      have hid : h⁻¹ * (3 * ((ε + h - ε) / ε) ^ 2 - 2 * ((ε + h - ε) / ε) ^ 3) =
          (h / ε ^ 2) * (3 - 2 * h / ε) := by
        field_simp [hε.ne', hhpos.ne']; ring
      rw [hid, abs_of_nonneg (by
        have : 2 * h / ε ≤ 2 := by rw [div_le_iff₀ hε]; linarith [(abs_lt.mp hh1).2]
        exact mul_nonneg (by positivity) (by linarith))]
      have hlt_h : h < η * ε ^ 2 / 4 := by rwa [abs_of_pos hhpos] at hh2
      have hdiv : h / ε ^ 2 < η / 4 := by
        rw [div_lt_div_iff₀ (sq_pos_of_pos hε) (by norm_num)]; linarith
      have hfac : 3 - 2 * h / ε ≤ 3 := by linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hhpos.le) hε.le]
      nlinarith [div_nonneg hhpos.le (sq_nonneg ε)]
  · rcases lt_trichotomy t (2 * ε) with hlt2 | heq2 | hgt2
    · have hev : smoothPosApproxDeriv ε =ᶠ[𝓝 t]
          fun x => 3 * ((x - ε) / ε) ^ 2 - 2 * ((x - ε) / ε) ^ 3 := by
        filter_upwards [Ioo_mem_nhds hgt hlt2] with x hx
        unfold smoothPosApproxDeriv
        rw [if_neg (not_le_of_gt hx.1), if_pos hx.2]
      have hs : HasDerivAt (fun x : ℝ => (x - ε) / ε) (1 / ε) t := by
        simpa using ((hasDerivAt_id' t).sub_const ε).div_const ε
      have hd : HasDerivAt (fun x : ℝ => 3 * ((x - ε) / ε) ^ 2 - 2 * ((x - ε) / ε) ^ 3)
          (smoothPosApproxDeriv2 ε t) t := by
        have h1 := ((hs.fun_pow 2).const_mul 3).fun_sub ((hs.fun_pow 3).const_mul 2)
        refine h1.congr_deriv ?_
        unfold smoothPosApproxDeriv2
        rw [if_neg (not_le_of_gt hgt), if_pos hlt2]
        simp only [Nat.reduceSub, Nat.cast_ofNat]
        field_simp [hε.ne']
        ring
      exact hd.congr_of_eventuallyEq hev
    · subst t
      have hval : smoothPosApproxDeriv2 ε (2 * ε) = 0 := by
        unfold smoothPosApproxDeriv2; rw [if_neg (by linarith), if_neg (lt_irrefl _)]
      rw [hval, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
      intro η hη
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min hε (by positivity : (0 : ℝ) < η * ε ^ 2 / 4)))] with h hh
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      have hh1 : |h| < ε := lt_of_lt_of_le hh (min_le_left _ _)
      have hh2 : |h| < η * ε ^ 2 / 4 := lt_of_lt_of_le hh (min_le_right _ _)
      rw [dist_zero_right, Real.norm_eq_abs, smul_eq_mul]
      have hbase : smoothPosApproxDeriv ε (2 * ε) = 1 := smoothPosApproxDeriv_eq_one_of_ge hε le_rfl
      by_cases hhge : 0 ≤ h
      · rw [smoothPosApproxDeriv_eq_one_of_ge hε (by linarith), hbase, sub_self, mul_zero, abs_zero]
        exact hη
      · push_neg at hhge
        have hgt_e : ε < 2 * ε + h := by linarith [(abs_lt.mp hh1).1]
        have hval2 : smoothPosApproxDeriv ε (2 * ε + h) =
            3 * ((2 * ε + h - ε) / ε) ^ 2 - 2 * ((2 * ε + h - ε) / ε) ^ 3 := by
          unfold smoothPosApproxDeriv
          rw [if_neg (not_le_of_gt hgt_e), if_pos (by linarith)]
        rw [hval2, hbase]
        have hid : h⁻¹ * (3 * ((2 * ε + h - ε) / ε) ^ 2 - 2 * ((2 * ε + h - ε) / ε) ^ 3 - 1) =
            ((-h) / ε ^ 2) * (3 + 2 * h / ε) := by
          field_simp [hε.ne', hhge.ne]; ring
        rw [hid, abs_of_nonneg (by
          have : -2 ≤ 2 * h / ε := by
            rw [le_div_iff₀ hε]; linarith [(abs_lt.mp hh1).1]
          exact mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (by linarith))]
        have hlt_h : -h < η * ε ^ 2 / 4 := by rwa [abs_of_neg hhge] at hh2
        have hdiv : (-h) / ε ^ 2 < η / 4 := by
          rw [div_lt_div_iff₀ (sq_pos_of_pos hε) (by norm_num)]; linarith
        have hfac : 3 + 2 * h / ε ≤ 3 := by
          have : 2 * h / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
          linarith
        nlinarith [div_nonneg (neg_nonneg.mpr hhge.le) (sq_nonneg ε)]
    · have hev : smoothPosApproxDeriv ε =ᶠ[𝓝 t] fun _ => 1 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt2) (fun x hx => smoothPosApproxDeriv_eq_one_of_ge hε (le_of_lt hx))
      have hval : smoothPosApproxDeriv2 ε t = 0 := by
        unfold smoothPosApproxDeriv2; rw [if_neg (by linarith), if_neg (by linarith)]
      rw [hval]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev

lemma smoothPosApproxDeriv2_continuous {ε : ℝ} (hε : 0 < ε) :
    Continuous (smoothPosApproxDeriv2 ε) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t ε with hlt | heq | hgt
  · have hev : smoothPosApproxDeriv2 ε =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) (fun x hx => by
        unfold smoothPosApproxDeriv2; rw [if_pos (le_of_lt hx)])
    exact continuousAt_const.congr hev.symm
  · subst t
    rw [Metric.continuousAt_iff]
    intro η hη
    refine ⟨min ε (η * ε ^ 2 / 7), lt_min hε (by positivity), fun x hx => ?_⟩
    rw [Real.dist_eq] at hx ⊢
    have hx1 : |x - ε| < ε := lt_of_lt_of_le hx (min_le_left _ _)
    have hx2 : |x - ε| < η * ε ^ 2 / 7 := lt_of_lt_of_le hx (min_le_right _ _)
    have hbase : smoothPosApproxDeriv2 ε ε = 0 := by unfold smoothPosApproxDeriv2; rw [if_pos le_rfl]
    rw [hbase, sub_zero]
    unfold smoothPosApproxDeriv2
    split_ifs with h1 h2
    · simpa using hη
    · have hs0 : 0 ≤ (x - ε) / ε := div_nonneg (by linarith) hε.le
      have hs1 : (x - ε) / ε ≤ 1 := (div_le_one hε).mpr (by linarith)
      rw [abs_of_nonneg (by positivity)]
      have hxm : x - ε < η * ε ^ 2 / 7 := by rwa [abs_of_pos (by linarith)] at hx2
      have hdiv : (x - ε) / ε ^ 2 < η / 7 := by
        rw [div_lt_div_iff₀ (sq_pos_of_pos hε) (by norm_num)]; linarith
      have hrew : 6 / ε * ((x - ε) / ε) * (1 - (x - ε) / ε) =
          6 * ((x - ε) / ε ^ 2) * (1 - (x - ε) / ε) := by ring
      rw [hrew]
      nlinarith [div_nonneg (by linarith : 0 ≤ x - ε) (sq_nonneg ε)]
    · simpa using hη
  · rcases lt_trichotomy t (2 * ε) with hlt2 | rfl | hgt2
    · have hev : smoothPosApproxDeriv2 ε =ᶠ[𝓝 t]
          fun x => (6 / ε) * ((x - ε) / ε) * (1 - (x - ε) / ε) := by
        filter_upwards [Ioo_mem_nhds hgt hlt2] with x hx
        unfold smoothPosApproxDeriv2
        rw [if_neg (not_le_of_gt hx.1), if_pos hx.2]
      have hc : Continuous (fun x : ℝ => (6 / ε) * ((x - ε) / ε) * (1 - (x - ε) / ε)) := by fun_prop
      exact hc.continuousAt.congr hev.symm
    · rw [Metric.continuousAt_iff]
      intro η hη
      refine ⟨min ε (η * ε ^ 2 / 7), lt_min hε (by positivity), fun x hx => ?_⟩
      rw [Real.dist_eq] at hx ⊢
      have hx1 : |x - 2 * ε| < ε := lt_of_lt_of_le hx (min_le_left _ _)
      have hx2 : |x - 2 * ε| < η * ε ^ 2 / 7 := lt_of_lt_of_le hx (min_le_right _ _)
      have hbase : smoothPosApproxDeriv2 ε (2 * ε) = 0 := by
        unfold smoothPosApproxDeriv2; rw [if_neg (by linarith), if_neg (lt_irrefl _)]
      rw [hbase, sub_zero]
      unfold smoothPosApproxDeriv2
      split_ifs with h1 h2
      · simpa using hη
      · have hs0 : 0 ≤ (x - ε) / ε := div_nonneg (by linarith) hε.le
        have hs1 : (x - ε) / ε ≤ 1 := (div_le_one hε).mpr (by linarith)
        rw [abs_of_nonneg (by positivity)]
        have hxm : 2 * ε - x < η * ε ^ 2 / 7 := by
          have : |x - 2 * ε| = 2 * ε - x := by rw [abs_of_neg (by linarith)]; ring
          linarith
        have hdiv : (2 * ε - x) / ε ^ 2 < η / 7 := by
          rw [div_lt_div_iff₀ (sq_pos_of_pos hε) (by norm_num)]; linarith
        have hrew : 6 / ε * ((x - ε) / ε) * (1 - (x - ε) / ε) =
            6 * ((2 * ε - x) / ε ^ 2) * ((x - ε) / ε) := by
          field_simp [hε.ne']; ring
        rw [hrew]
        nlinarith [div_nonneg (by linarith : 0 ≤ 2 * ε - x) (sq_nonneg ε)]
      · simpa using hη
    · have hev : smoothPosApproxDeriv2 ε =ᶠ[𝓝 t] fun _ => 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt2) (fun x hx => by
          unfold smoothPosApproxDeriv2
          rw [if_neg (by linarith [Set.mem_Ioi.mp hx]), if_neg (by linarith [Set.mem_Ioi.mp hx])])
      exact continuousAt_const.congr hev.symm

lemma smoothPosApprox_contDiff {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (smoothPosApprox ε) := by
  have hd0 : ContDiff ℝ 0 (smoothPosApproxDeriv2 ε) :=
    contDiff_zero.mpr (smoothPosApproxDeriv2_continuous hε)
  have hd1 : ContDiff ℝ 1 (smoothPosApproxDeriv ε) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t => (smoothPosApproxDeriv_hasDerivAt hε t).differentiableAt, by simp, ?_⟩
    have heq : deriv (smoothPosApproxDeriv ε) = smoothPosApproxDeriv2 ε :=
      funext (fun t => (smoothPosApproxDeriv_hasDerivAt hε t).deriv)
    rwa [heq]
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (smoothPosApprox_hasDerivAt hε t).differentiableAt, by simp, ?_⟩
  have heq : deriv (smoothPosApprox ε) = smoothPosApproxDeriv ε :=
    funext (fun t => (smoothPosApprox_hasDerivAt hε t).deriv)
  rwa [heq]

lemma smoothPosApprox_tendsto (t : ℝ) :
    Tendsto (fun ε : ℝ => smoothPosApprox ε t) (𝓝[>] 0) (𝓝 (max t 0)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun ε : ℝ => max t 0 - 2 * ε) (h := fun _ => max t 0) ?_ tendsto_const_nhds ?_ ?_
  · have h1 : Tendsto (fun ε : ℝ => max t 0 - 2 * ε) (𝓝 (0 : ℝ)) (𝓝 (max t 0 - 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)
    simpa using h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact smoothPosApprox_ge_sub hε t
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact smoothPosApprox_le_max hε t

lemma smoothPosApproxDeriv_tendsto (t : ℝ) :
    Tendsto (fun ε : ℝ => smoothPosApproxDeriv ε t) (𝓝[>] 0)
      (𝓝 (if 0 < t then (1 : ℝ) else 0)) := by
  by_cases ht : 0 < t
  · rw [if_pos ht]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos ht)] with ε hε
    exact (smoothPosApproxDeriv_eq_one_of_ge hε.1 (by linarith [hε.2])).symm
  · rw [if_neg ht]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (smoothPosApproxDeriv_eq_zero_of_le (by linarith [not_lt.mp ht, Set.mem_Ioi.mp hε])).symm

/-- Global `C²` subharmonic regularization `w_ε = ψ_ε ∘ w` of an `IsSubharmonicPhase`. -/
def regPhase (ε : ℝ) (w : ℂ → ℝ) (z : ℂ) : ℝ := smoothPosApprox ε (w z)

theorem IsSubharmonicPhase.reg_properties {w : ℂ → ℝ} {z₀ : ℂ} {R ε : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hε : 0 < ε) :
    ContDiffOn ℝ 2 (regPhase ε w) (Metric.ball z₀ R) ∧
    (∀ z ∈ Metric.ball z₀ R, 0 ≤ regPhase ε w z ∧ regPhase ε w z ≤ w z) ∧
    (∀ z ∈ Metric.ball z₀ R,
      gradSqReal (regPhase ε w) z = (smoothPosApproxDeriv ε (w z)) ^ 2 * phaseGradSq w z) ∧
    (∀ z ∈ Metric.ball z₀ R, 0 ≤ laplacianReal (regPhase ε w) z) := by
  have hlt_open : IsOpen {z ∈ Metric.ball z₀ R | w z < ε} := by
    have h1 := hw.continuousOn.isOpen_inter_preimage Metric.isOpen_ball (isOpen_Iio (a := ε))
    convert h1 using 1; ext z; simp
  have hpos_open : IsOpen {z ∈ Metric.ball z₀ R | 0 < w z} := hw.isOpen_pos
  have hcd : ContDiffOn ℝ 2 (regPhase ε w) (Metric.ball z₀ R) := by
    intro z hz
    by_cases hwz : w z < ε
    · have hz_lt : z ∈ {u ∈ Metric.ball z₀ R | w u < ε} := ⟨hz, hwz⟩
      have hev : regPhase ε w =ᶠ[𝓝 z] fun _ => 0 :=
        Filter.eventually_of_mem (hlt_open.mem_nhds hz_lt) (fun u hu => by
          unfold regPhase smoothPosApprox; rw [if_pos (le_of_lt hu.2)])
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hpos : 0 < w z := lt_of_lt_of_le hε (not_lt.mp hwz)
      have hz_pos : z ∈ {u ∈ Metric.ball z₀ R | 0 < w u} := ⟨hz, hpos⟩
      have hw_cd : ContDiffAt ℝ 2 w z := hw.contDiffOn_pos.contDiffAt (hpos_open.mem_nhds hz_pos)
      exact ((smoothPosApprox_contDiff hε).contDiffAt.comp z hw_cd).contDiffWithinAt
  have hbounds : ∀ z ∈ Metric.ball z₀ R, 0 ≤ regPhase ε w z ∧ regPhase ε w z ≤ w z := by
    intro z hz
    refine ⟨smoothPosApprox_nonneg hε (w z), ?_⟩
    have hle := smoothPosApprox_le_max hε (w z)
    rwa [max_eq_left (hw.nonneg z hz)] at hle
  -- Pointwise chain rule for `partialX`, `partialY`, `gradSqReal`, and `laplacianReal`!
  have hpxy_lt : ∀ z ∈ Metric.ball z₀ R, w z < ε →
      partialX (regPhase ε w) z = 0 ∧ partialY (regPhase ε w) z = 0 ∧
      laplacianReal (regPhase ε w) z = 0 := by
    intro z hz hlt
    have hz_lt : z ∈ {u ∈ Metric.ball z₀ R | w u < ε} := ⟨hz, hlt⟩
    have hev : regPhase ε w =ᶠ[𝓝 z] fun _ => 0 :=
      Filter.eventually_of_mem (hlt_open.mem_nhds hz_lt) (fun u hu => by
        unfold regPhase smoothPosApprox; rw [if_pos (le_of_lt hu.2)])
    have hpx_ev : partialX (regPhase ε w) =ᶠ[𝓝 z] fun _ => 0 :=
      Filter.eventually_of_mem (hlt_open.mem_nhds hz_lt) (fun u hu => by
        have hevu : regPhase ε w =ᶠ[𝓝 u] fun _ => 0 :=
          Filter.eventually_of_mem (hlt_open.mem_nhds hu) (fun y hy => by
            unfold regPhase smoothPosApprox; rw [if_pos (le_of_lt hy.2)])
        simp [partialX, hevu.fderiv_eq])
    have hpy_ev : partialY (regPhase ε w) =ᶠ[𝓝 z] fun _ => 0 :=
      Filter.eventually_of_mem (hlt_open.mem_nhds hz_lt) (fun u hu => by
        have hevu : regPhase ε w =ᶠ[𝓝 u] fun _ => 0 :=
          Filter.eventually_of_mem (hlt_open.mem_nhds hu) (fun y hy => by
            unfold regPhase smoothPosApprox; rw [if_pos (le_of_lt hy.2)])
        simp [partialY, hevu.fderiv_eq])
    refine ⟨by simp [partialX, hev.fderiv_eq], by simp [partialY, hev.fderiv_eq], ?_⟩
    simp [laplacianReal, partialX, partialY, hpx_ev.fderiv_eq, hpy_ev.fderiv_eq]
  have hpxy_pos : ∀ z ∈ Metric.ball z₀ R, 0 < w z →
      partialX (regPhase ε w) z = smoothPosApproxDeriv ε (w z) * partialX w z ∧
      partialY (regPhase ε w) z = smoothPosApproxDeriv ε (w z) * partialY w z := by
    intro z hz hpos
    have hw_cd : ContDiffAt ℝ 2 w z := hw.contDiffOn_pos.contDiffAt (hpos_open.mem_nhds ⟨hz, hpos⟩)
    have hw_d : DifferentiableAt ℝ w z := hw_cd.differentiableAt (by norm_num)
    have hcomp := (smoothPosApprox_hasDerivAt hε (w z)).hasFDerivAt.comp z hw_d.hasFDerivAt
    have hfeq := hcomp.fderiv
    constructor
    · change fderiv ℝ (smoothPosApprox ε ∘ w) z 1 = smoothPosApproxDeriv ε (w z) * fderiv ℝ w z 1
      rw [hfeq]; simp [smul_eq_mul, mul_comm]
    · change fderiv ℝ (smoothPosApprox ε ∘ w) z Complex.I = smoothPosApproxDeriv ε (w z) * fderiv ℝ w z Complex.I
      rw [hfeq]; simp [smul_eq_mul, mul_comm]
  have hgrad : ∀ z ∈ Metric.ball z₀ R,
      gradSqReal (regPhase ε w) z = (smoothPosApproxDeriv ε (w z)) ^ 2 * phaseGradSq w z := by
    intro z hz
    by_cases hpos : 0 < w z
    · obtain ⟨hpx, hpy⟩ := hpxy_pos z hz hpos
      rw [gradSqReal, hpx, hpy, phaseGradSq, if_pos hpos, gradSqReal]
      ring
    · have hlt : w z < ε := lt_of_le_of_lt (not_lt.mp hpos) hε
      obtain ⟨hpx, hpy, _⟩ := hpxy_lt z hz hlt
      rw [gradSqReal, hpx, hpy, phaseGradSq, if_neg hpos]
      ring
  have hlap : ∀ z ∈ Metric.ball z₀ R, 0 ≤ laplacianReal (regPhase ε w) z := by
    intro z hz
    by_cases hwz : w z < ε
    · rw [(hpxy_lt z hz hwz).2.2]
    · have hpos : 0 < w z := lt_of_lt_of_le hε (not_lt.mp hwz)
      have hz_pos : z ∈ {u ∈ Metric.ball z₀ R | 0 < w u} := ⟨hz, hpos⟩
      have hw_cd : ContDiffAt ℝ 2 w z := hw.contDiffOn_pos.contDiffAt (hpos_open.mem_nhds hz_pos)
      have hw_d : DifferentiableAt ℝ w z := hw_cd.differentiableAt (by norm_num)
      have hfd_cd : ContDiffAt ℝ 1 (fderiv ℝ w) z := hw_cd.fderiv_right (by norm_num)
      have hpx_d : DifferentiableAt ℝ (partialX w) z :=
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.contDiffAt.comp z hfd_cd).differentiableAt (by norm_num)
      have hpy_d : DifferentiableAt ℝ (partialY w) z :=
        ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.contDiffAt.comp z hfd_cd).differentiableAt (by norm_num)
      have hψ'_d := (smoothPosApproxDeriv_hasDerivAt hε (w z)).hasFDerivAt.comp z hw_d.hasFDerivAt
      have hpx_ev : partialX (regPhase ε w) =ᶠ[𝓝 z]
          fun u => smoothPosApproxDeriv ε (w u) * partialX w u :=
        Filter.eventually_of_mem (hpos_open.mem_nhds hz_pos) (fun u hu => (hpxy_pos u hu.1 hu.2).1)
      have hpy_ev : partialY (regPhase ε w) =ᶠ[𝓝 z]
          fun u => smoothPosApproxDeriv ε (w u) * partialY w u :=
        Filter.eventually_of_mem (hpos_open.mem_nhds hz_pos) (fun u hu => (hpxy_pos u hu.1 hu.2).2)
      have hpxx_fd := hψ'_d.mul hpx_d.hasFDerivAt
      have hpyy_fd := hψ'_d.mul hpy_d.hasFDerivAt
      have hpxx : partialX (partialX (regPhase ε w)) z =
          smoothPosApproxDeriv2 ε (w z) * (partialX w z) ^ 2 +
          smoothPosApproxDeriv ε (w z) * partialX (partialX w) z := by
        have h1 : fderiv ℝ (partialX (regPhase ε w)) z =
            fderiv ℝ (smoothPosApproxDeriv ε ∘ w * partialX w) z := hpx_ev.fderiv_eq
        rw [partialX, h1, hpxx_fd.fderiv]
        simp [partialX, smul_eq_mul]
        ring
      have hpyy : partialY (partialY (regPhase ε w)) z =
          smoothPosApproxDeriv2 ε (w z) * (partialY w z) ^ 2 +
          smoothPosApproxDeriv ε (w z) * partialY (partialY w) z := by
        have h1 : fderiv ℝ (partialY (regPhase ε w)) z =
            fderiv ℝ (smoothPosApproxDeriv ε ∘ w * partialY w) z := hpy_ev.fderiv_eq
        rw [partialY, h1, hpyy_fd.fderiv]
        simp [partialY, smul_eq_mul]
        ring
      rw [laplacianReal, hpxx, hpyy]
      have hrew :
          (smoothPosApproxDeriv2 ε (w z) * (partialX w z) ^ 2 +
            smoothPosApproxDeriv ε (w z) * partialX (partialX w) z) +
          (smoothPosApproxDeriv2 ε (w z) * (partialY w z) ^ 2 +
            smoothPosApproxDeriv ε (w z) * partialY (partialY w) z) =
          smoothPosApproxDeriv2 ε (w z) * gradSqReal w z +
          smoothPosApproxDeriv ε (w z) * laplacianReal w z := by
        unfold gradSqReal laplacianReal; ring
      rw [hrew]
      exact add_nonneg
        (mul_nonneg (smoothPosApproxDeriv2_nonneg hε _) (gradSqReal_nonneg w z))
        (mul_nonneg (smoothPosApproxDeriv_bounds hε _).1 (hw.laplacian_nonneg_pos z hz hpos))
  exact ⟨hcd, hbounds, hgrad, hlap⟩

/-! ### Part 3: Classical `C²` Polar Green Identities and Polar Area Formula -/

/-- Fubini swap for a continuous real function on a compact rectangle `[a, b] × [c, d]`. -/
lemma intervalIntegral_swap_continuous {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (Function.uncurry F) (Set.Icc a b ×ˢ Set.Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, F x y) = ∫ y in c..d, ∫ x in a..b, F x y := by
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    have hcomp : IsCompact (Set.Icc a b ×ˢ Set.Icc c d) := isCompact_Icc.prod isCompact_Icc
    exact (hF.integrableOn_compact hcomp).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  exact MeasureTheory.integral_integral_swap hint

/-- Polar area identity on a disc `B(z₀, r)` for a continuous real function on `closedBall z₀ r`. -/
theorem integral_ball_eq_polar (z₀ : ℂ) {r : ℝ} (hr : 0 < r) {g : ℂ → ℝ}
    (hg : ContinuousOn g (Metric.closedBall z₀ r)) :
    ∫ z in Metric.ball z₀ r, g z =
      ∫ ρ in (0 : ℝ)..r, ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        g (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  -- Shift center to `0`: `∫_{B(z₀, r)} g z = ∫_{B(0, r)} g(z₀ + w)`.
  have hshift : ∫ z in Metric.ball z₀ r, g z =
      ∫ w, (Metric.ball (0 : ℂ) r).indicator (fun w => g (z₀ + w)) w := by
    rw [← MeasureTheory.integral_indicator Metric.isOpen_ball.measurableSet]
    have h1 := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (f := fun w => (Metric.ball z₀ r).indicator g w) z₀
    rw [← h1]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ Metric.ball (0 : ℂ) r
    · have hw' : z₀ + w ∈ Metric.ball z₀ r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      rw [Set.indicator_of_mem hw]; dsimp only; rw [Set.indicator_of_mem hw']
    · have hw' : z₀ + w ∉ Metric.ball z₀ r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      rw [Set.indicator_of_notMem hw]; dsimp only; rw [Set.indicator_of_notMem hw']
  rw [hshift, ← Complex.integral_comp_polarCoord_symm]
  rw [show polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from Complex.polarCoord_target]
  -- Indicator restricts `Ioi 0` to `Ioo 0 r` since `‖polarCoord.symm (ρ, θ)‖ = ρ` for `ρ > 0`.
  let G : ℝ × ℝ → ℝ := fun p => p.1 * g (z₀ + Complex.polarCoord.symm p)
  have hcongr : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • (Metric.ball (0 : ℂ) r).indicator (fun w => g (z₀ + w)) (Complex.polarCoord.symm p) =
      ∫ p in Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi, G p := by
    rw [← MeasureTheory.integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← MeasureTheory.integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ⟨ρ, θ⟩ => ?_)
    by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
    · by_cases hρ0 : 0 < ρ
      · by_cases hρr : ρ < r
        · have hmem1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hρ0, hθ⟩
          have hmem2 : (ρ, θ) ∈ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hρ0, hρr⟩, hθ⟩
          have hball : Complex.polarCoord.symm (ρ, θ) ∈ Metric.ball (0 : ℂ) r := by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hρ0]
            exact hρr
          rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, Set.indicator_of_mem hball,
            smul_eq_mul]
        · have hmem1 : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hρ0, hθ⟩
          have hmem2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi :=
            fun h => hρr h.1.2
          have hball : Complex.polarCoord.symm (ρ, θ) ∉ Metric.ball (0 : ℂ) r := by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hρ0]
            exact hρr
          rw [Set.indicator_of_mem hmem1, Set.indicator_of_notMem hmem2, Set.indicator_of_notMem hball,
            smul_zero]
      · have h1 : (ρ, θ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρ0 h.1
        have h2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hρ0 h.1.1
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · have h1 : (ρ, θ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hθ h.2
      have h2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h => hθ h.2
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [hcongr]
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) r ×ˢ Set.Icc (-Real.pi) Real.pi) := by
    have hmap : Continuous (fun p : ℝ × ℝ => z₀ + Complex.polarCoord.symm p) := by
      have : (fun p : ℝ × ℝ => z₀ + Complex.polarCoord.symm p) =
          fun p => z₀ + (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) := by
        ext ⟨ρ, θ⟩; simp [Complex.polarCoord_symm_apply]
      rw [this]; fun_prop
    have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + Complex.polarCoord.symm p)
        (Set.Icc (0 : ℝ) r ×ˢ Set.Icc (-Real.pi) Real.pi) (Metric.closedBall z₀ r) := by
      rintro ⟨ρ, θ⟩ ⟨⟨hρ0, hρr⟩, _⟩
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
        Complex.norm_polarCoord_symm, abs_of_nonneg hρ0]
      exact hρr
    exact continuous_fst.continuousOn.mul (hg.comp hmap.continuousOn hmaps)
  have hG_int : IntegrableOn G (Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi) volume :=
    (hG_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  simp only [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hr.le,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  refine intervalIntegral.integral_congr (fun ρ hρ => ?_)
  dsimp [G]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hper : Function.Periodic (fun θ : ℝ => g (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (2 * Real.pi) := fun θ => by
    have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
      rw [h2pi, mul_one]
    dsimp only; rw [hexp]
  have heq_symm : ∀ θ : ℝ, Complex.polarCoord.symm (ρ, θ) =
      (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := fun θ => by
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp_rw [heq_symm]
  have hper_eq := hper.intervalIntegral_add_eq (-Real.pi) 0
  have h1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
  rw [h1, h2] at hper_eq
  exact hper_eq

/-- For a `C²` function `v : ℂ → ℝ` on `B(z₀, R)` and `0 < δ < r < R`, polar integration by parts
    gives both the Laplacian mean-value identity and the Dirichlet energy-flux identity. -/
theorem c2_polar_green_identities {v : ℂ → ℝ} {z₀ : ℂ} {R δ r : ℝ}
    (hv : ContDiffOn ℝ 2 v (Metric.ball z₀ R)) (hδ : 0 < δ) (hδr : δ < r) (hrR : r < R) :
    let u : ℝ → ℝ → ℝ := fun ρ θ => v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    let uρ : ℝ → ℝ → ℝ := fun ρ θ =>
      Real.cos θ * partialX v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
      Real.sin θ * partialY v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    (∫ ρ in δ..r, ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      r * (∫ θ in (0 : ℝ)..(2 * Real.pi), uρ r θ) -
      δ * (∫ θ in (0 : ℝ)..(2 * Real.pi), uρ δ θ) ∧
    (∫ ρ in δ..r, ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
         v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
           laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) =
      r * (∫ θ in (0 : ℝ)..(2 * Real.pi), u r θ * uρ r θ) -
      δ * (∫ θ in (0 : ℝ)..(2 * Real.pi), u δ θ * uρ δ θ) := by
  intro u uρ
  -- Extract regularity of `v`, `vx`, `vy`, `vxx`, `vxy`, `vyx`, `vyy` on `B(z₀, R)`.
  have hv_diff : ∀ z ∈ Metric.ball z₀ R, DifferentiableAt ℝ v z := fun z hz =>
    (hv.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ v) (Metric.ball z₀ R) := fun z hz =>
    ((hv.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
  have hvx_cd : ContDiffOn ℝ 1 (partialX v) (Metric.ball z₀ R) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd
  have hvy_cd : ContDiffOn ℝ 1 (partialY v) (Metric.ball z₀ R) :=
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd
  have hvx_diff : ∀ z ∈ Metric.ball z₀ R, DifferentiableAt ℝ (partialX v) z := fun z hz =>
    (hvx_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
  have hvy_diff : ∀ z ∈ Metric.ball z₀ R, DifferentiableAt ℝ (partialY v) z := fun z hz =>
    (hvy_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
  have hvxx_cont : ContinuousOn (partialX (partialX v)) (Metric.ball z₀ R) := by
    intro z hz
    have h1 : ContDiffAt ℝ 0 (fderiv ℝ (partialX v)) z :=
      (hvx_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.contDiffAt.comp z h1).continuousAt.continuousWithinAt
  have hvxy_cont : ContinuousOn (partialY (partialX v)) (Metric.ball z₀ R) := by
    intro z hz
    have h1 : ContDiffAt ℝ 0 (fderiv ℝ (partialX v)) z :=
      (hvx_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.contDiffAt.comp z h1).continuousAt.continuousWithinAt
  have hvyx_cont : ContinuousOn (partialX (partialY v)) (Metric.ball z₀ R) := by
    intro z hz
    have h1 : ContDiffAt ℝ 0 (fderiv ℝ (partialY v)) z :=
      (hvy_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.contDiffAt.comp z h1).continuousAt.continuousWithinAt
  have hvyy_cont : ContinuousOn (partialY (partialY v)) (Metric.ball z₀ R) := by
    intro z hz
    have h1 : ContDiffAt ℝ 0 (fderiv ℝ (partialY v)) z :=
      (hvy_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.contDiffAt.comp z h1).continuousAt.continuousWithinAt
  have hmap_ball : ∀ ρ ∈ Set.Icc δ r, ∀ θ : ℝ,
      z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
    intro ρ hρ θ
    have hρ_pos : 0 < ρ := lt_of_lt_of_le hδ hρ.1
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact lt_of_le_of_lt hρ.2 hrR
  have hmap_cont : Continuous (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by
    fun_prop
  have hmaps_rect : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
      (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) :=
    fun p hp => hmap_ball p.1 hp.1 p.2
  -- Define `v_θ_unit(ρ, θ) := -sin θ * vx + cos θ * vy` (`= u_θ / ρ`).
  let wθ : ℝ → ℝ → ℝ := fun ρ θ =>
    -Real.sin θ * partialX v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
    Real.cos θ * partialY v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  let A : ℝ → ℝ → ℝ := fun ρ θ =>
    let z := z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    uρ ρ θ + ρ * (Real.cos θ * (Real.cos θ * partialX (partialX v) z + Real.sin θ * partialY (partialX v) z) +
                  Real.sin θ * (Real.cos θ * partialX (partialY v) z + Real.sin θ * partialY (partialY v) z))
  let B : ℝ → ℝ → ℝ := fun ρ θ =>
    let z := z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I);
    -uρ ρ θ + ρ * (-Real.sin θ * (-Real.sin θ * partialX (partialX v) z + Real.cos θ * partialY (partialX v) z) +
                   Real.cos θ * (-Real.sin θ * partialX (partialY v) z + Real.cos θ * partialY (partialY v) z))
  -- Exact algebraic cancellation `A + B = ρ * Δv` (mixed partials cancel without Schwarz symmetry!).
  have hAB : ∀ ρ θ : ℝ,
      A ρ θ + B ρ θ = ρ * laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro ρ θ
    dsimp [A, B, uρ, laplacianReal]
    have hcs := Real.cos_sq_add_sin_sq θ
    linear_combination
      ρ * partialX (partialX v) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * hcs +
      ρ * partialY (partialY v) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * hcs
  -- Derivatives `∂_ρ (ρ u_ρ) = A` and `∂_θ w_θ = B`.
  have hA_deriv : ∀ ρ ∈ Set.Icc δ r, ∀ θ : ℝ,
      HasDerivAt (fun s : ℝ => s * uρ s θ) (A ρ θ) ρ := by
    intro ρ hρ θ
    have hz := hmap_ball ρ hρ θ
    have hdx := hasDerivAt_polar_radial (hvx_diff _ hz)
    have hdy := hasDerivAt_polar_radial (hvy_diff _ hz)
    have huρ_d : HasDerivAt (fun s : ℝ => uρ s θ)
        (Real.cos θ * (Real.cos θ * partialX (partialX v) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
                       Real.sin θ * partialY (partialX v) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) +
         Real.sin θ * (Real.cos θ * partialX (partialY v) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
                       Real.sin θ * partialY (partialY v) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) ρ :=
      (hdx.const_mul (Real.cos θ)).add (hdy.const_mul (Real.sin θ))
    have hmul := (hasDerivAt_id ρ).mul huρ_d
    refine hmul.congr_deriv ?_
    dsimp [A]; ring
  have hB_deriv : ∀ ρ ∈ Set.Icc δ r, ∀ θ : ℝ,
      HasDerivAt (fun φ : ℝ => wθ ρ φ) (B ρ θ) θ := by
    intro ρ hρ θ
    have hz := hmap_ball ρ hρ θ
    have hdx := hasDerivAt_polar_angular (hvx_diff _ hz)
    have hdy := hasDerivAt_polar_angular (hvy_diff _ hz)
    have h1 := ((Real.hasDerivAt_sin θ).neg).mul hdx
    have h2 := (Real.hasDerivAt_cos θ).mul hdy
    refine (h1.add h2).congr_deriv ?_
    dsimp [B, uρ]; ring
  -- Continuity of `A`, `B`, `u`, `uρ`, `wθ` on `[δ, r] × [0, 2π]`.
  have hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    hv.continuousOn.comp hmap_cont.continuousOn hmaps_rect
  have hvx_c := hvx_cd.continuousOn.comp hmap_cont.continuousOn hmaps_rect
  have hvy_c := hvy_cd.continuousOn.comp hmap_cont.continuousOn hmaps_rect
  have hvxx_c := hvxx_cont.comp hmap_cont.continuousOn hmaps_rect
  have hvxy_c := hvxy_cont.comp hmap_cont.continuousOn hmaps_rect
  have hvyx_c := hvyx_cont.comp hmap_cont.continuousOn hmaps_rect
  have hvyy_c := hvyy_cont.comp hmap_cont.continuousOn hmaps_rect
  have hcos_c : ContinuousOn (fun p : ℝ × ℝ => Real.cos p.2) (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    (Real.continuous_cos.comp continuous_snd).continuousOn
  have hsin_c : ContinuousOn (fun p : ℝ × ℝ => Real.sin p.2) (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    (Real.continuous_sin.comp continuous_snd).continuousOn
  have huρ_cont : ContinuousOn (Function.uncurry uρ) (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    (hcos_c.mul hvx_c).add (hsin_c.mul hvy_c)
  have hwθ_cont : ContinuousOn (Function.uncurry wθ) (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    (hsin_c.neg.mul hvx_c).add (hcos_c.mul hvy_c)
  have hA_cont : ContinuousOn (Function.uncurry A) (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    huρ_cont.add (continuous_fst.continuousOn.mul
      ((hcos_c.mul ((hcos_c.mul hvxx_c).add (hsin_c.mul hvxy_c))).add
       (hsin_c.mul ((hcos_c.mul hvyx_c).add (hsin_c.mul hvyy_c)))))
  have hB_cont : ContinuousOn (Function.uncurry B) (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    huρ_cont.neg.add (continuous_fst.continuousOn.mul
      ((hsin_c.neg.mul ((hsin_c.neg.mul hvxx_c).add (hcos_c.mul hvxy_c))).add
       (hcos_c.mul ((hsin_c.neg.mul hvyx_c).add (hcos_c.mul hvyy_c)))))
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have h2pi_exp : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
  -- Part 1: Laplacian identity!
  have hpart1 :
      (∫ ρ in δ..r, ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
        r * (∫ θ in (0 : ℝ)..(2 * Real.pi), uρ r θ) -
        δ * (∫ θ in (0 : ℝ)..(2 * Real.pi), uρ δ θ) := by
    have hinner : ∀ ρ ∈ Set.Icc δ r,
        ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), A ρ θ := by
      intro ρ hρ
      rw [← intervalIntegral.integral_const_mul]
      have hB0 : (∫ θ in (0 : ℝ)..(2 * Real.pi), B ρ θ) = 0 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun θ _ => hB_deriv ρ hρ θ)
          ((hB_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun θ hθ => ⟨hρ, hθ⟩)).intervalIntegrable_of_Icc h2pi_nn)
        rw [hftc]
        simp [wθ, h2pi_exp, Real.sin_two_pi, Real.cos_two_pi]
      have hiA : IntervalIntegrable (fun θ => A ρ θ) volume 0 (2 * Real.pi) :=
        (hA_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun θ hθ => ⟨hρ, hθ⟩)).intervalIntegrable_of_Icc h2pi_nn
      have hiB : IntervalIntegrable (fun θ => B ρ θ) volume 0 (2 * Real.pi) :=
        (hB_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun θ hθ => ⟨hρ, hθ⟩)).intervalIntegrable_of_Icc h2pi_nn
      have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ρ * laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (A ρ θ + B ρ θ) :=
        intervalIntegral.integral_congr (fun θ _ => (hAB ρ θ).symm)
      rw [hcongr, intervalIntegral.integral_add hiA hiB, hB0, add_zero]
    rw [intervalIntegral.integral_congr (fun ρ hρ => hinner ρ (by rwa [Set.uIcc_of_le hδr.le] at hρ))]
    rw [intervalIntegral_swap_continuous hδr.le h2pi_nn hA_cont]
    have hftc_ρ : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        (∫ ρ in δ..r, A ρ θ) = r * uρ r θ - δ * uρ δ θ := fun θ hθ =>
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun ρ hρ => hA_deriv ρ (by rwa [Set.uIcc_of_le hδr.le] at hρ) θ)
        ((hA_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun ρ hρ => ⟨hρ, hθ⟩)).intervalIntegrable_of_Icc hδr.le)
    rw [intervalIntegral.integral_congr (fun θ hθ => hftc_ρ θ (by rwa [Set.uIcc_of_le h2pi_nn] at hθ))]
    have hir : IntervalIntegrable (fun θ => r * uρ r θ) volume 0 (2 * Real.pi) :=
      ((huρ_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun θ hθ => ⟨⟨hδr.le, le_rfl⟩, hθ⟩)).const_mul r).intervalIntegrable_of_Icc h2pi_nn
    have hiδ : IntervalIntegrable (fun θ => δ * uρ δ θ) volume 0 (2 * Real.pi) :=
      ((huρ_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun θ hθ => ⟨⟨le_rfl, hδr.le⟩, hθ⟩)).const_mul δ).intervalIntegrable_of_Icc h2pi_nn
    rw [intervalIntegral.integral_sub hir hiδ,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- Part 2: Energy-flux identity `ρ (|∇v|² + v Δv) = ∂_ρ (ρ u u_ρ) + ∂_θ (u w_θ)`!
  let P : ℝ → ℝ → ℝ := fun ρ θ => ρ * (uρ ρ θ) ^ 2 + u ρ θ * A ρ θ
  let Q : ℝ → ℝ → ℝ := fun ρ θ => ρ * (wθ ρ θ) ^ 2 + u ρ θ * B ρ θ
  have hPQ : ∀ ρ θ : ℝ,
      P ρ θ + Q ρ θ = ρ * (gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
        v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
    intro ρ θ
    dsimp [P, Q]
    have hgrad_id := polar_grad_sq_eq θ
      (partialX v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (partialY v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    have hab := hAB ρ θ
    dsimp [u, uρ, wθ, gradSqReal] at hgrad_id ⊢
    linear_combination ρ * hgrad_id + u ρ θ * hab
  have hP_deriv : ∀ ρ ∈ Set.Icc δ r, ∀ θ : ℝ,
      HasDerivAt (fun s : ℝ => u s θ * (s * uρ s θ)) (P ρ θ) ρ := by
    intro ρ hρ θ
    have hu_d : HasDerivAt (fun s : ℝ => u s θ) (uρ ρ θ) ρ :=
      hasDerivAt_polar_radial (hv_diff _ (hmap_ball ρ hρ θ))
    have hmul := hu_d.mul (hA_deriv ρ hρ θ)
    refine hmul.congr_deriv ?_
    dsimp [P]; ring
  have hQ_deriv : ∀ ρ ∈ Set.Icc δ r, ∀ θ : ℝ,
      HasDerivAt (fun φ : ℝ => u ρ φ * wθ ρ φ) (Q ρ θ) θ := by
    intro ρ hρ θ
    have hu_d : HasDerivAt (fun φ : ℝ => u ρ φ) (ρ * wθ ρ θ) θ :=
      hasDerivAt_polar_angular (hv_diff _ (hmap_ball ρ hρ θ))
    have hmul := hu_d.mul (hB_deriv ρ hρ θ)
    refine hmul.congr_deriv ?_
    dsimp [Q]; ring
  have hP_cont : ContinuousOn (Function.uncurry P) (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) := by
    change ContinuousOn (fun p : ℝ × ℝ => p.1 * (uρ p.1 p.2) ^ 2 + u p.1 p.2 * A p.1 p.2) _
    exact (continuous_fst.continuousOn.mul (huρ_cont.pow 2)).add (hu_cont.mul hA_cont)
  have hQ_cont : ContinuousOn (Function.uncurry Q) (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) := by
    change ContinuousOn (fun p : ℝ × ℝ => p.1 * (wθ p.1 p.2) ^ 2 + u p.1 p.2 * B p.1 p.2) _
    exact (continuous_fst.continuousOn.mul (hwθ_cont.pow 2)).add (hu_cont.mul hB_cont)
  have hpart2 :
      (∫ ρ in δ..r, ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
           v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
             laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) =
        r * (∫ θ in (0 : ℝ)..(2 * Real.pi), u r θ * uρ r θ) -
        δ * (∫ θ in (0 : ℝ)..(2 * Real.pi), u δ θ * uρ δ θ) := by
    have hinner : ∀ ρ ∈ Set.Icc δ r,
        ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
           v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
             laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), P ρ θ := by
      intro ρ hρ
      rw [← intervalIntegral.integral_const_mul]
      have hQ0 : (∫ θ in (0 : ℝ)..(2 * Real.pi), Q ρ θ) = 0 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun θ _ => hQ_deriv ρ hρ θ)
          ((hQ_cont.comp (continuousOn_const.prodMk continuousOn_id)
            (fun θ hθ => ⟨hρ, hθ⟩)).intervalIntegrable_of_Icc h2pi_nn)
        rw [hftc]
        simp [u, wθ, h2pi_exp, Real.sin_two_pi, Real.cos_two_pi]
      have hiP : IntervalIntegrable (fun θ => P ρ θ) volume 0 (2 * Real.pi) :=
        (hP_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun θ hθ => ⟨hρ, hθ⟩)).intervalIntegrable_of_Icc h2pi_nn
      have hiQ : IntervalIntegrable (fun θ => Q ρ θ) volume 0 (2 * Real.pi) :=
        (hQ_cont.comp (continuousOn_const.prodMk continuousOn_id)
          (fun θ hθ => ⟨hρ, hθ⟩)).intervalIntegrable_of_Icc h2pi_nn
      have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ρ * (gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (P ρ θ + Q ρ θ) :=
        intervalIntegral.integral_congr (fun θ _ => (hPQ ρ θ).symm)
      rw [hcongr, intervalIntegral.integral_add hiP hiQ, hQ0, add_zero]
    rw [intervalIntegral.integral_congr (fun ρ hρ => hinner ρ (by rwa [Set.uIcc_of_le hδr.le] at hρ))]
    rw [intervalIntegral_swap_continuous hδr.le h2pi_nn hP_cont]
    have hftc_ρ : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        (∫ ρ in δ..r, P ρ θ) = r * (u r θ * uρ r θ) - δ * (u δ θ * uρ δ θ) := fun θ hθ => by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun ρ hρ => hP_deriv ρ (by rwa [Set.uIcc_of_le hδr.le] at hρ) θ)
        ((hP_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun ρ hρ => ⟨hρ, hθ⟩)).intervalIntegrable_of_Icc hδr.le)
      linarith
    rw [intervalIntegral.integral_congr (fun θ hθ => hftc_ρ θ (by rwa [Set.uIcc_of_le h2pi_nn] at hθ))]
    have hir : IntervalIntegrable (fun θ => r * (u r θ * uρ r θ)) volume 0 (2 * Real.pi) :=
      (((hu_cont.mul huρ_cont).comp (continuousOn_const.prodMk continuousOn_id)
        (fun θ hθ => ⟨⟨hδr.le, le_rfl⟩, hθ⟩)).const_mul r).intervalIntegrable_of_Icc h2pi_nn
    have hiδ : IntervalIntegrable (fun θ => δ * (u δ θ * uρ δ θ)) volume 0 (2 * Real.pi) :=
      (((hu_cont.mul huρ_cont).comp (continuousOn_const.prodMk continuousOn_id)
        (fun θ hθ => ⟨⟨le_rfl, hδr.le⟩, hθ⟩)).const_mul δ).intervalIntegrable_of_Icc h2pi_nn
    rw [intervalIntegral.integral_sub hir hiδ,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  exact ⟨hpart1, hpart2⟩


end DualSmale.Proofs
end
end
