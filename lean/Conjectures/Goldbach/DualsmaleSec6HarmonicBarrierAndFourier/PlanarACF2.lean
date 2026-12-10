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
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.PlanarACF1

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
/-- For any nonnegative `C²` subharmonic `v` on `B(z₀, R)`:
    (1) `circleMean v z₀ r ≥ v z₀` for all `r ∈ (0, R)`;
    (2) `dirichletEnergy v z₀ r ≤ r * ∫₀^{2π} (v * ∂_r v)(z₀ + r e^{iθ}) dθ`;
    (3) `circleMeanSq v z₀ r₂ - circleMeanSq v z₀ r₁ = ∫_{r₁}^{r₂} 2 (∫₀^{2π} v ∂_r v dθ) dρ`;
    (4) `HasDerivAt (dirichletEnergy v z₀) (circleEnergyDensity v z₀ r) r` for all `r ∈ (0, R)`. -/
theorem c2_subharmonic_core_bounds {v : ℂ → ℝ} {z₀ : ℂ} {R : ℝ}
    (hv : ContDiffOn ℝ 2 v (Metric.ball z₀ R))
    (hnn : ∀ z ∈ Metric.ball z₀ R, 0 ≤ v z)
    (hlap : ∀ z ∈ Metric.ball z₀ R, 0 ≤ laplacianReal v z) :
    let uρ : ℝ → ℝ → ℝ := fun ρ θ =>
      Real.cos θ * partialX v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
      Real.sin θ * partialY v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    (∀ r, 0 < r → r < R → v z₀ ≤ circleMean v z₀ r) ∧
    (∀ r, 0 < r → r < R →
      dirichletEnergy v z₀ r ≤ r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        v (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ r θ) ∧
    (∀ r₁ r₂, 0 < r₁ → r₁ ≤ r₂ → r₂ < R →
      circleMeanSq v z₀ r₂ - circleMeanSq v z₀ r₁ =
        ∫ ρ in r₁..r₂, 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ ρ θ) ∧
    (∀ r, 0 < r → r < R →
      HasDerivAt (fun s => dirichletEnergy v z₀ s) (circleEnergyDensity v z₀ r) r) := by
  intro uρ
  have hv_diff : ∀ z ∈ Metric.ball z₀ R, DifferentiableAt ℝ v z := fun z hz =>
    (hv.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ v) (Metric.ball z₀ R) := fun z hz =>
    ((hv.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
  have hvx_cont : ContinuousOn (partialX v) (Metric.ball z₀ R) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn
  have hvy_cont : ContinuousOn (partialY v) (Metric.ball z₀ R) :=
    ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn
  have hgrad_cont : ContinuousOn (gradSqReal v) (Metric.ball z₀ R) :=
    (hvx_cont.pow 2).add (hvy_cont.pow 2)
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  -- Key observation: for `v ≥ 0` and `C²`, `phaseGradSq v z = gradSqReal v z` everywhere on `B(z₀, R)`!
  -- Because at any `z ∈ B(z₀, R)` with `v z = 0`, `z` is a local minimum so `fderiv ℝ v z = 0`!
  have hphase_eq : ∀ z ∈ Metric.ball z₀ R, phaseGradSq v z = gradSqReal v z := by
    intro z hz
    unfold phaseGradSq
    split_ifs with hpos
    · rfl
    · have hvz0 : v z = 0 := le_antisymm (not_lt.mp hpos) (hnn z hz)
      have hmin : IsLocalMin v z := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
        rw [hvz0]; exact hnn w hw
      have hfd0 : fderiv ℝ v z = 0 := hmin.fderiv_eq_zero
      simp [gradSqReal, partialX, partialY, hfd0]
  -- Helper: `circleEnergyDensity v z₀` is continuous on `[0, r]` for any `0 < r < R`.
  have he_cont : ∀ r, 0 < r → r < R → ContinuousOn (circleEnergyDensity v z₀) (Set.Icc 0 r) := by
    intro r hr0 hrR
    have hmap : Continuous (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by
      fun_prop
    have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Set.Icc 0 r ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
      rintro ⟨ρ, θ⟩ ⟨⟨hρ0, hρr⟩, _⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ0, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact lt_of_le_of_lt hρr hrR
    have hg_c : ContinuousOn (fun p : ℝ × ℝ => gradSqReal v (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
        (Set.Icc 0 r ×ˢ Set.Icc 0 (2 * Real.pi)) :=
      hgrad_cont.comp hmap.continuousOn hmaps
    have hparam_cont : ContinuousOn
        (fun ρ : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
          gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (Set.Icc 0 r) := by
      intro ρ hρ
      rw [Metric.continuousWithinAt_iff]
      intro η hη
      -- Uniform continuity on compact `[0, r] × [0, 2π]`!
      have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg_c
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δu, hδu, hbound⟩ := huc (η / (4 * Real.pi)) (by positivity)
      refine ⟨δu, hδu, fun ρ' hρ' hdist => ?_⟩
      rw [Real.dist_eq]
      have hi1 : IntervalIntegrable
          (fun θ => gradSqReal v (z₀ + (ρ' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          volume 0 (2 * Real.pi) :=
        (hg_c.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ => ⟨hρ', hθ⟩)).intervalIntegrable_of_Icc h2pi_nn
      have hi2 : IntervalIntegrable
          (fun θ => gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          volume 0 (2 * Real.pi) :=
        (hg_c.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ => ⟨hρ, hθ⟩)).intervalIntegrable_of_Icc h2pi_nn
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi_nn (f := fun θ =>
        gradSqReal v (z₀ + (ρ' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
        gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          |gradSqReal v (z₀ + (ρ' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
           gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))| ≤ η / (4 * Real.pi) := by
        intro θ hθ
        have hd_pair : dist (ρ', θ) (ρ, θ) < δu := by
          simpa [Prod.dist_eq] using hdist
        exact (hbound (ρ', θ) ⟨hρ', hθ⟩ (ρ, θ) ⟨hρ, hθ⟩ hd_pair).le
      have hmono := intervalIntegral.integral_mono_on h2pi_nn (hi1.sub hi2).abs
        (intervalIntegrable_const (μ := volume)) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      have hmul : 2 * Real.pi * (η / (4 * Real.pi)) = η / 2 := by
        field_simp [Real.pi_pos.ne']; ring
      linarith
    have hprod := continuousOn_id.mul hparam_cont
    refine hprod.congr (fun ρ hρ => ?_)
    unfold circleEnergyDensity
    congr 1
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    exact hphase_eq _ (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hρ.1, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact lt_of_le_of_lt hρ.2 hrR)
  -- Helper: `∫₀^{2π} u_ρ(ρ, θ) dθ ≥ 0` for all `ρ ∈ (0, R)`!
  have hrad_int_nonneg : ∀ ρ, 0 < ρ → ρ < R →
      0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), uρ ρ θ := by
    intro ρ hρ0 hρR
    -- By `c2_polar_green_identities` on `[δ, ρ]`, `ρ ∫ u_ρ(ρ) - δ ∫ u_ρ(δ) = ∫_δ^ρ s ∫ Δv ≥ 0`!
    -- Bound `|∫ u_ρ(δ)| ≤ M` on `closedBall z₀ ρ` and let `δ ↓ 0`!
    have hcomp : IsCompact (Metric.closedBall z₀ ρ) := isCompact_closedBall z₀ ρ
    have hcsub : Metric.closedBall z₀ ρ ⊆ Metric.ball z₀ R := Metric.closedBall_subset_ball hρR
    obtain ⟨Mx, hMx⟩ := hcomp.exists_bound_of_continuousOn (hvx_cont.mono hcsub)
    obtain ⟨My, hMy⟩ := hcomp.exists_bound_of_continuousOn (hvy_cont.mono hcsub)
    set M : ℝ := max Mx 0 + max My 0
    have hM_nn : 0 ≤ M := by positivity
    have hbound_δ : ∀ δ, 0 < δ → δ < ρ →
        -(2 * Real.pi * M * δ) ≤ ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), uρ ρ θ := by
      intro δ hδ0 hδρ
      have hgreen := (c2_polar_green_identities hv hδ0 hδρ hρR).1
      have hlap_nn : 0 ≤ ∫ s in δ..ρ, s * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          laplacianReal v (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        refine intervalIntegral.integral_nonneg hδρ.le (fun s hs => ?_)
        refine mul_nonneg (le_trans hδ0.le hs.1) ?_
        refine intervalIntegral.integral_nonneg h2pi_nn (fun θ _ => hlap _ ?_)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_trans hδ0.le hs.1), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact lt_of_le_of_lt hs.2 hρR
      have huρ_δ_le : |∫ θ in (0 : ℝ)..(2 * Real.pi), uρ δ θ| ≤ 2 * Real.pi * M := by
        have hcont_δ : ContinuousOn (fun θ => uρ δ θ) (Set.Icc 0 (2 * Real.pi)) := by
          have hmaps : MapsTo (fun θ : ℝ => z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
              (Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := fun θ _ => by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hδ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact lt_trans hδρ hρR
          have hcurve : Continuous (fun θ : ℝ => z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
            fun_prop
          exact (Real.continuous_cos.continuousOn.mul (hvx_cont.comp hcurve.continuousOn hmaps)).add
            (Real.continuous_sin.continuousOn.mul (hvy_cont.comp hcurve.continuousOn hmaps))
        have hle1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi_nn (f := fun θ => uρ δ θ)
        have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |uρ δ θ| ≤ M := by
          intro θ _
          set z : ℂ := z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          have hz_cb : z ∈ Metric.closedBall z₀ ρ := by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hδ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hδρ.le
          have h1 := (Real.norm_eq_abs _).symm ▸ hMx z hz_cb
          have h2 := (Real.norm_eq_abs _).symm ▸ hMy z hz_cb
          have h3 : |uρ δ θ| ≤ |Real.cos θ| * |partialX v z| + |Real.sin θ| * |partialY v z| := by
            dsimp [uρ, z]
            exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
          have hcos1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
          have hsin1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
          have h4 : |Real.cos θ| * |partialX v z| ≤ max Mx 0 :=
            (mul_le_mul hcos1 (h1.trans (le_max_left _ _)) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
          have h5 : |Real.sin θ| * |partialY v z| ≤ max My 0 :=
            (mul_le_mul hsin1 (h2.trans (le_max_left _ _)) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
          linarith
        have hmono := intervalIntegral.integral_mono_on h2pi_nn
          (hcont_δ.intervalIntegrable_of_Icc h2pi_nn).abs (continuous_const.intervalIntegrable (μ := volume) _ _) hpt
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
        linarith
      have hδ_le := (abs_le.mp huρ_δ_le).1
      nlinarith
    have hρ_mul_nn : 0 ≤ ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), uρ ρ θ := by
      by_contra hlt
      push_neg at hlt
      set val : ℝ := -(ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), uρ ρ θ)
      have hval : 0 < val := by linarith
      set δ : ℝ := min (ρ / 2) (val / (4 * Real.pi * M + 1))
      have hδ0 : 0 < δ := lt_min (half_pos hρ0) (by positivity)
      have hδρ : δ < ρ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ0)
      have h1 := hbound_δ δ hδ0 hδρ
      have h2 : δ ≤ val / (4 * Real.pi * M + 1) := min_le_right _ _
      have h3 : 2 * Real.pi * M * δ < val := by
        have hmul : δ * (4 * Real.pi * M + 1) ≤ val :=
          (le_div_iff₀ (by positivity)).mp h2
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * M) hδ0.le]
      linarith
    exact nonneg_of_mul_nonneg_right hρ_mul_nn hρ0
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) `v z₀ ≤ circleMean v z₀ r`:
    intro r hr0 hrR
    -- For any `0 < δ < r`, `circleMean v z₀ r - circleMean v z₀ δ = (2π)⁻¹ ∫_δ^r (∫ u_ρ) ≥ 0`,
    -- and `circleMean v z₀ δ → v z₀` as `δ ↓ 0`!
    have hdiff_nn : ∀ δ, 0 < δ → δ < r → circleMean v z₀ δ ≤ circleMean v z₀ r := by
      intro δ hδ0 hδr
      have hmap : Continuous (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by
        fun_prop
      have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
          (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
        rintro ⟨ρ, θ⟩ ⟨⟨hρ1, hρ2⟩, _⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_trans hδ0.le hρ1), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact lt_of_le_of_lt hρ2 hrR
      have huρ_cont : ContinuousOn (Function.uncurry uρ) (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) :=
        ((Real.continuous_cos.comp continuous_snd).continuousOn.mul
          (hvx_cont.comp hmap.continuousOn hmaps)).add
        ((Real.continuous_sin.comp continuous_snd).continuousOn.mul
          (hvy_cont.comp hmap.continuousOn hmaps))
      have hv_cont_r : ContinuousOn (fun θ : ℝ => v (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (Set.Icc 0 (2 * Real.pi)) :=
        hv.continuousOn.comp (by fun_prop) (fun θ _ => by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrR)
      have hv_cont_δ : ContinuousOn (fun θ : ℝ => v (z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (Set.Icc 0 (2 * Real.pi)) :=
        hv.continuousOn.comp (by fun_prop) (fun θ _ => by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hδ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact lt_trans hδr hrR)
      have hsub : (∫ θ in (0 : ℝ)..(2 * Real.pi), v (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) -
          (∫ θ in (0 : ℝ)..(2 * Real.pi), v (z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
          ∫ ρ in δ..r, ∫ θ in (0 : ℝ)..(2 * Real.pi), uρ ρ θ := by
        rw [← intervalIntegral.integral_sub
          (hv_cont_r.intervalIntegrable_of_Icc h2pi_nn)
          (hv_cont_δ.intervalIntegrable_of_Icc h2pi_nn)]
        rw [intervalIntegral_swap_continuous hδr.le h2pi_nn huρ_cont]
        refine intervalIntegral.integral_congr (fun θ hθ => ?_)
        rw [Set.uIcc_of_le h2pi_nn] at hθ
        symm
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun ρ hρ => hasDerivAt_polar_radial (hv_diff _ (hmaps (x := (ρ, θ)) ⟨Set.uIcc_of_le hδr.le ▸ hρ, hθ⟩)))
          ((huρ_cont.comp (continuousOn_id.prodMk continuousOn_const)
            (fun ρ hρ => ⟨hρ, hθ⟩)).intervalIntegrable_of_Icc hδr.le)
      have hnn_int : 0 ≤ ∫ ρ in δ..r, ∫ θ in (0 : ℝ)..(2 * Real.pi), uρ ρ θ :=
        intervalIntegral.integral_nonneg hδr.le (fun ρ hρ =>
          hrad_int_nonneg ρ (lt_of_lt_of_le hδ0 hρ.1) (lt_of_le_of_lt hρ.2 hrR))
      unfold circleMean
      have hinv : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
      nlinarith
    -- Pass `δ ↓ 0` using continuity of `v` at `z₀`:
    have hv_c0 : ContinuousAt v z₀ := hv.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (lt_trans hr0 hrR)))
    by_contra hlt
    push_neg at hlt
    set η : ℝ := (v z₀ - circleMean v z₀ r) / 2
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨δ0, hδ0_pos, hδ0⟩ := Metric.continuousAt_iff.mp hv_c0 η hη
    set δ : ℝ := min (r / 2) (δ0 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hr0) (half_pos hδ0_pos)
    have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr0)
    have hδ_lt_δ0 : δ < δ0 := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ0_pos)
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        v z₀ - η ≤ v (z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      intro θ _
      have hd : dist (z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) z₀ < δ0 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hδ_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hδ_lt_δ0
      have h1 := hδ0 hd
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).1]
    have hv_cont_δ : ContinuousOn (fun θ : ℝ => v (z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        (Set.Icc 0 (2 * Real.pi)) :=
      hv.continuousOn.comp (by fun_prop) (fun θ _ => by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hδ_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact lt_trans hδ_lt_r hrR)
    have hmono := intervalIntegral.integral_mono_on h2pi_nn (intervalIntegrable_const (μ := volume))
      (hv_cont_δ.intervalIntegrable_of_Icc h2pi_nn) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hcm_ge : v z₀ - η ≤ circleMean v z₀ δ := by
      unfold circleMean
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < 2 * Real.pi)]
      linarith
    dsimp [η] at hcm_ge
    linarith [hdiff_nn δ hδ_pos hδ_lt_r]
  · -- (2) `dirichletEnergy v z₀ r ≤ r * ∫₀^{2π} (v * u_ρ)(r, θ) dθ`!
    intro r hr0 hrR
    have hcomp : IsCompact (Metric.closedBall z₀ r) := isCompact_closedBall z₀ r
    have hcsub : Metric.closedBall z₀ r ⊆ Metric.ball z₀ R := Metric.closedBall_subset_ball hrR
    obtain ⟨Mv, hMv⟩ := hcomp.exists_bound_of_continuousOn (hv.continuousOn.mono hcsub)
    obtain ⟨Mx, hMx⟩ := hcomp.exists_bound_of_continuousOn (hvx_cont.mono hcsub)
    obtain ⟨My, hMy⟩ := hcomp.exists_bound_of_continuousOn (hvy_cont.mono hcsub)
    set M : ℝ := (max Mv 0) * (max Mx 0 + max My 0)
    have hM_nn : 0 ≤ M := by positivity
    have he_c := he_cont r hr0 hrR
    -- For every `0 < δ < r`, `∫_δ^r circleEnergyDensity v z₀ ρ dρ ≤ r ∫ v u_ρ - δ ∫ v u_ρ`.
    have hδ_bound : ∀ δ, 0 < δ → δ < r →
        (∫ ρ in δ..r, circleEnergyDensity v z₀ ρ) ≤
          r * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            v (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ r θ) +
          2 * Real.pi * M * δ := by
      intro δ hδ0 hδr
      have hgreen := (c2_polar_green_identities hv hδ0 hδr hrR).2
      have hle_lap : (∫ ρ in δ..r, circleEnergyDensity v z₀ ρ) ≤
          ∫ ρ in δ..r, ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
             v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
               laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
        have hint1 : IntervalIntegrable (circleEnergyDensity v z₀) volume δ r :=
          (he_c.mono (show Set.Icc δ r ⊆ Set.Icc 0 r from fun ρ hρ => ⟨le_trans hδ0.le hρ.1, hρ.2⟩)).intervalIntegrable_of_Icc hδr.le
        -- Continuity of RHS integrand in `ρ`:
        have hint2 : IntervalIntegrable (fun ρ => ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
             v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
               laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) volume δ r := by
          -- It's a continuous function on `[δ, r]` since `v` is `C²` on `B(z₀, R)`!
          -- Even simpler: by `hgreen` wait — we just need `IntervalIntegrable`, prove continuity of inner integral or use `ContinuousOn`!
          have hfd_cd' := hfd_cd
          have hvx_cd' : ContDiffOn ℝ 1 (partialX v) (Metric.ball z₀ R) :=
            (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd'
          have hvy_cd' : ContDiffOn ℝ 1 (partialY v) (Metric.ball z₀ R) :=
            (ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd'
          have hlap_cont : ContinuousOn (laplacianReal v) (Metric.ball z₀ R) := by
            have hxx : ContinuousOn (partialX (partialX v)) (Metric.ball z₀ R) := fun z hz => by
              have h1 := (hvx_cd'.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (m := 0) (by simp)
              exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.contDiffAt.comp z h1).continuousAt.continuousWithinAt
            have hyy : ContinuousOn (partialY (partialY v)) (Metric.ball z₀ R) := fun z hz => by
              have h1 := (hvy_cd'.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (m := 0) (by simp)
              exact ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.contDiffAt.comp z h1).continuousAt.continuousWithinAt
            exact hxx.add hyy
          have hF_cont : ContinuousOn (fun p : ℝ × ℝ =>
              gradSqReal v (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) +
              v (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) *
                laplacianReal v (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
              (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) := by
            have hmap : Continuous (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by
              fun_prop
            have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
                (Set.Icc δ r ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
              rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (le_trans hδ0.le h1), Complex.norm_exp_ofReal_mul_I, mul_one]
              exact lt_of_le_of_lt h2 hrR
            exact (hgrad_cont.comp hmap.continuousOn hmaps).add
              ((hv.continuousOn.comp hmap.continuousOn hmaps).mul (hlap_cont.comp hmap.continuousOn hmaps))
          have hint_prod : Integrable (fun p : ℝ × ℝ =>
              p.1 * (gradSqReal v (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) +
                v (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) *
                  laplacianReal v (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))))
              ((volume.restrict (Set.Ioc δ r)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
            rw [Measure.prod_restrict]
            exact ((continuous_fst.continuousOn.mul hF_cont).integrableOn_compact
              (isCompact_Icc.prod isCompact_Icc)).mono_set
              (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
          have hint_outer := hint_prod.integral_prod_left
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδr.le]
          refine IntegrableOn.congr_fun hint_outer (fun ρ _ => ?_) measurableSet_Ioc
          rw [intervalIntegral.integral_of_le h2pi_nn, ← MeasureTheory.integral_const_mul]
        refine intervalIntegral.integral_mono_on hδr.le hint1 hint2 (fun ρ hρ => ?_)
        unfold circleEnergyDensity
        refine mul_le_mul_of_nonneg_left ?_ (le_trans hδ0.le hρ.1)
        have hmap_ρ : MapsTo (fun θ : ℝ => z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            (Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := fun θ _ => by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (le_trans hδ0.le hρ.1), Complex.norm_exp_ofReal_mul_I, mul_one]
          exact lt_of_le_of_lt hρ.2 hrR
        have hcurve : Continuous (fun θ : ℝ => z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
        have hi_lhs : IntervalIntegrable (fun θ => phaseGradSq v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            volume 0 (2 * Real.pi) := by
          have hc : ContinuousOn (fun θ : ℝ => gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
              (Set.Icc 0 (2 * Real.pi)) := hgrad_cont.comp hcurve.continuousOn hmap_ρ
          exact (hc.congr (fun θ hθ => hphase_eq _ (hmap_ρ hθ))).intervalIntegrable_of_Icc h2pi_nn
        have hi_rhs : IntervalIntegrable (fun θ =>
            gradSqReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              laplacianReal v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            volume 0 (2 * Real.pi) := by
          have hxx : ContinuousOn (partialX (partialX v)) (Metric.ball z₀ R) := fun z hz => by
            have h1 := (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).contDiffAt
              (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (m := 0) (by simp)
            exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.contDiffAt.comp z h1).continuousAt.continuousWithinAt
          have hyy : ContinuousOn (partialY (partialY v)) (Metric.ball z₀ R) := fun z hz => by
            have h1 := (((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).contDiffAt
              (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (m := 0) (by simp)
            exact ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.contDiffAt.comp z h1).continuousAt.continuousWithinAt
          exact ((hgrad_cont.comp hcurve.continuousOn hmap_ρ).add
            ((hv.continuousOn.comp hcurve.continuousOn hmap_ρ).mul
              ((hxx.add hyy).comp hcurve.continuousOn hmap_ρ))).intervalIntegrable_of_Icc h2pi_nn
        refine intervalIntegral.integral_mono_on h2pi_nn hi_lhs hi_rhs (fun θ hθ => ?_)
        rw [hphase_eq _ (hmap_ρ hθ)]
        linarith [mul_nonneg (hnn _ (hmap_ρ hθ)) (hlap _ (hmap_ρ hθ))]
      -- Bound `|∫ v(δ) u_ρ(δ)| ≤ 2π M`:
      have hvu_δ : |∫ θ in (0 : ℝ)..(2 * Real.pi),
          v (z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ δ θ| ≤ 2 * Real.pi * M := by
        have hmap_δ : MapsTo (fun θ : ℝ => z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
            (Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := fun θ _ => by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hδ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact lt_trans hδr hrR
        have hcurve : Continuous (fun θ : ℝ => z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
        have hc : ContinuousOn (fun θ : ℝ => v (z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ δ θ)
            (Set.Icc 0 (2 * Real.pi)) :=
          (hv.continuousOn.comp hcurve.continuousOn hmap_δ).mul
            ((Real.continuous_cos.continuousOn.mul (hvx_cont.comp hcurve.continuousOn hmap_δ)).add
             (Real.continuous_sin.continuousOn.mul (hvy_cont.comp hcurve.continuousOn hmap_δ)))
        have hle1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi_nn
          (f := fun θ => v (z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ δ θ)
        have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            |v (z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ δ θ| ≤ M := by
          intro θ _
          have hz_cb : z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall z₀ r := by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hδ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hδr.le
          have h1 : |v _| ≤ max Mv 0 := ((Real.norm_eq_abs _).symm ▸ hMv _ hz_cb).trans (le_max_left _ _)
          have h2 : |partialX v _| ≤ max Mx 0 := ((Real.norm_eq_abs _).symm ▸ hMx _ hz_cb).trans (le_max_left _ _)
          have h3 : |partialY v _| ≤ max My 0 := ((Real.norm_eq_abs _).symm ▸ hMy _ hz_cb).trans (le_max_left _ _)
          have h4 : |uρ δ θ| ≤ max Mx 0 + max My 0 := by
            dsimp [uρ]
            calc |Real.cos θ * partialX v _ + Real.sin θ * partialY v _|
                ≤ |Real.cos θ| * |partialX v _| + |Real.sin θ| * |partialY v _| :=
                  (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
              _ ≤ 1 * max Mx 0 + 1 * max My 0 := add_le_add
                  (mul_le_mul (Real.abs_cos_le_one θ) h2 (abs_nonneg _) zero_le_one)
                  (mul_le_mul (Real.abs_sin_le_one θ) h3 (abs_nonneg _) zero_le_one)
              _ = max Mx 0 + max My 0 := by ring
          rw [abs_mul]
          exact mul_le_mul h1 h4 (abs_nonneg _) (le_max_right _ _)
        have hmono := intervalIntegral.integral_mono_on h2pi_nn
          (hc.intervalIntegrable_of_Icc h2pi_nn).abs (intervalIntegrable_const (μ := volume)) hpt
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
        linarith
      have hδ_neg : -(2 * Real.pi * M) ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
          v (z₀ + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ δ θ := (abs_le.mp hvu_δ).1
      nlinarith
    -- Pass `δ ↓ 0` in `∫_δ^r circleEnergyDensity v z₀ ρ dρ → dirichletEnergy v z₀ r`:
    have hint_0r : IntervalIntegrable (circleEnergyDensity v z₀) volume 0 r :=
      he_c.intervalIntegrable_of_Icc hr0.le
    have hprim_cont : ContinuousOn (fun x => ∫ ρ in (0 : ℝ)..x, circleEnergyDensity v z₀ ρ)
        (Set.uIcc 0 r) :=
      intervalIntegral.continuousOn_primitive_interval' hint_0r left_mem_uIcc
    have hlim_lhs : Tendsto (fun δ : ℝ => ∫ ρ in δ..r, circleEnergyDensity v z₀ ρ)
        (𝓝[>] 0) (𝓝 (dirichletEnergy v z₀ r)) := by
      have ht : Tendsto (fun δ : ℝ => (∫ ρ in (0 : ℝ)..r, circleEnergyDensity v z₀ ρ) -
          (∫ ρ in (0 : ℝ)..δ, circleEnergyDensity v z₀ ρ)) (𝓝[>] 0)
          (𝓝 ((∫ ρ in (0 : ℝ)..r, circleEnergyDensity v z₀ ρ) -
            (∫ ρ in (0 : ℝ)..0, circleEnergyDensity v z₀ ρ))) := by
        refine tendsto_const_nhds.sub ((hprim_cont 0 left_mem_uIcc).tendsto.comp ?_)
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT hr0] with δ hδ
        rw [Set.uIcc_of_le hr0.le]
        exact ⟨hδ.1.le, hδ.2.le⟩
      simp only [intervalIntegral.integral_same, sub_zero] at ht
      refine ht.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hr0] with δ hδ
      have h1 : IntervalIntegrable (circleEnergyDensity v z₀) volume 0 δ :=
        (he_c.mono (show Set.Icc 0 δ ⊆ Set.Icc 0 r from fun ρ hρ => ⟨hρ.1, hρ.2.trans hδ.2.le⟩)).intervalIntegrable_of_Icc hδ.1.le
      have h2 : IntervalIntegrable (circleEnergyDensity v z₀) volume δ r :=
        (he_c.mono (show Set.Icc δ r ⊆ Set.Icc 0 r from fun ρ hρ => ⟨hδ.1.le.trans hρ.1, hρ.2⟩)).intervalIntegrable_of_Icc hδ.2.le
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hlim_rhs : Tendsto (fun δ : ℝ =>
        r * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          v (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ r θ) +
        2 * Real.pi * M * δ) (𝓝[>] 0)
        (𝓝 (r * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          v (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ r θ))) := by
      have h1 : Tendsto (fun δ : ℝ =>
          r * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            v (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ r θ) +
          2 * Real.pi * M * δ) (𝓝 (0 : ℝ))
          (𝓝 (r * (∫ θ in (0 : ℝ)..(2 * Real.pi),
            v (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ r θ) +
          2 * Real.pi * M * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
      simpa using h1.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hr0) (fun δ hδ => hδ_bound δ hδ.1 hδ.2))
  · -- (3) Exact `circleMeanSq` difference formula via Fubini + 1D FTC:
    intro r₁ r₂ hr₁ hr₁₂ hr₂R
    have hmap : Continuous (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by
      fun_prop
    have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Set.Icc r₁ r₂ ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
      rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_trans hr₁.le h1), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact lt_of_le_of_lt h2 hr₂R
    have hF_cont : ContinuousOn (Function.uncurry fun (ρ : ℝ) (θ : ℝ) =>
        2 * (v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ ρ θ))
        (Set.Icc r₁ r₂ ×ˢ Set.Icc 0 (2 * Real.pi)) :=
      continuousOn_const.mul ((hv.continuousOn.comp hmap.continuousOn hmaps).mul
        (((Real.continuous_cos.comp continuous_snd).continuousOn.mul
          (hvx_cont.comp hmap.continuousOn hmaps)).add
         ((Real.continuous_sin.comp continuous_snd).continuousOn.mul
          (hvy_cont.comp hmap.continuousOn hmaps))))
    have hr₂_c : ContinuousOn (fun θ : ℝ => v (z₀ + (r₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
        (Set.Icc 0 (2 * Real.pi)) :=
      ((hv.continuousOn.comp (by fun_prop) (fun θ _ => by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_trans hr₁.le hr₁₂), Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr₂R)).pow 2)
    have hr₁_c : ContinuousOn (fun θ : ℝ => v (z₀ + (r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
        (Set.Icc 0 (2 * Real.pi)) :=
      ((hv.continuousOn.comp (by fun_prop) (fun θ _ => by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr₁.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact lt_of_le_of_lt hr₁₂ hr₂R)).pow 2)
    unfold circleMeanSq
    rw [← intervalIntegral.integral_sub (hr₂_c.intervalIntegrable_of_Icc h2pi_nn)
      (hr₁_c.intervalIntegrable_of_Icc h2pi_nn)]
    have hswap := intervalIntegral_swap_continuous hr₁₂ h2pi_nn hF_cont
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [hswap]
    refine intervalIntegral.integral_congr (fun θ hθ => ?_)
    rw [Set.uIcc_of_le h2pi_nn] at hθ
    symm
    have hF_slice : ContinuousOn (fun ρ : ℝ => 2 * (v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ ρ θ)) (Set.Icc r₁ r₂) := by
      have hcomp := hF_cont.comp ((continuousOn_id : ContinuousOn id (Set.Icc r₁ r₂)).prodMk (continuousOn_const : ContinuousOn (fun _ : ℝ => θ) (Set.Icc r₁ r₂))) (fun ρ hρ => ⟨hρ, hθ⟩)
      exact hcomp
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun ρ : ℝ => v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
      (f' := fun ρ : ℝ => 2 * (v (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * uρ ρ θ))
      (fun ρ hρ => by
        have h1 := (hasDerivAt_polar_radial (hv_diff _ (hmaps (x := (ρ, θ)) ⟨Set.uIcc_of_le hr₁₂ ▸ hρ, hθ⟩))).pow 2
        exact h1.congr_deriv (by ring))
      (hF_slice.intervalIntegrable_of_Icc hr₁₂)
  · -- (4) `HasDerivAt (dirichletEnergy v z₀) (circleEnergyDensity v z₀ r) r`:
    intro r hr0 hrR
    set r' : ℝ := (r + R) / 2
    have hr'0 : 0 < r' := by dsimp [r']; linarith
    have hrr' : r < r' := by dsimp [r']; linarith
    have hr'R : r' < R := by dsimp [r']; linarith
    have he_c := he_cont r' hr'0 hr'R
    have hcont_at : ContinuousAt (circleEnergyDensity v z₀) r :=
      he_c.continuousAt (Icc_mem_nhds hr0 hrr')
    have hmeas : StronglyMeasurableAtFilter (circleEnergyDensity v z₀) (𝓝 r) volume :=
      (he_c.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r ⟨hr0, hrr'⟩
    have hint : IntervalIntegrable (circleEnergyDensity v z₀) volume 0 r :=
      (he_c.mono (show Set.Icc 0 r ⊆ Set.Icc 0 r' from fun ρ hρ => ⟨hρ.1, hρ.2.trans hrr'.le⟩)).intervalIntegrable_of_Icc hr0.le
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at

/-! ### Part 4: Regularization Limit `ε ↓ 0`, Submean Property, Maximum Principle & Lemma 4.1(a) -/

/-- Dominated convergence helper for `intervalIntegral` along `𝓝[>] (0 : ℝ)`. -/
lemma intervalIntegral_tendsto_of_dominated {a b : ℝ} (hab : a ≤ b)
    {F : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hmeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) (volume.restrict (Set.Ioc a b)))
    (hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Set.Ioc a b, ‖F ε x‖ ≤ B)
    (hlim : ∀ᵐ x ∂(volume.restrict (Set.Ioc a b)), Tendsto (fun ε => F ε x) (𝓝[>] (0 : ℝ)) (𝓝 (f x))) :
    Tendsto (fun ε => ∫ x in a..b, F ε x) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in a..b, f x)) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => B) hmeas ?_
    (integrableOn_const (by simp)) hlim
  filter_upwards [hbound] with ε hε
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hε x hx

lemma IsSubharmonicPhase.reg_tendsto_all {w : ℂ → ℝ} {z₀ : ℂ} {R r : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hr0 : 0 < r) (hrR : r < R) :
    Tendsto (fun ε => circleMean (regPhase ε w) z₀ r) (𝓝[>] (0 : ℝ)) (𝓝 (circleMean w z₀ r)) ∧
    Tendsto (fun ε => circleMeanSq (regPhase ε w) z₀ r) (𝓝[>] (0 : ℝ)) (𝓝 (circleMeanSq w z₀ r)) ∧
    Tendsto (fun ε => circleEnergyDensity (regPhase ε w) z₀ r) (𝓝[>] (0 : ℝ))
      (𝓝 (circleEnergyDensity w z₀ r)) ∧
    Tendsto (fun ε => dirichletEnergy (regPhase ε w) z₀ r) (𝓝[>] (0 : ℝ))
      (𝓝 (dirichletEnergy w z₀ r)) ∧
    IntervalIntegrable (circleEnergyDensity w z₀) volume 0 r := by
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hcomp : IsCompact (Metric.closedBall z₀ r) := isCompact_closedBall z₀ r
  have hcsub : Metric.closedBall z₀ r ⊆ Metric.ball z₀ R := Metric.closedBall_subset_ball hrR
  obtain ⟨Mw, hMw⟩ := hcomp.exists_bound_of_continuousOn (hw.continuousOn.mono hcsub)
  set M : ℝ := max Mw 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  obtain ⟨L, hL0, hL⟩ := hw.grad_bounded r hr0 hrR
  have hz_cb : ∀ ρ ∈ Set.Icc (0 : ℝ) r, ∀ θ : ℝ,
      z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall z₀ r := by
    intro ρ hρ θ
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.1, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hρ.2
  have hz_ball : ∀ ρ ∈ Set.Icc (0 : ℝ) r, ∀ θ : ℝ,
      z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ R :=
    fun ρ hρ θ => hcsub (hz_cb ρ hρ θ)
  have hcm : Tendsto (fun ε => circleMean (regPhase ε w) z₀ r) (𝓝[>] (0 : ℝ)) (𝓝 (circleMean w z₀ r)) := by
    unfold circleMean
    refine tendsto_const_nhds.mul ?_
    refine intervalIntegral_tendsto_of_dominated h2pi_nn hM_nn ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hcd := (hw.reg_properties hε).1
      have hc : ContinuousOn (fun θ : ℝ => regPhase ε w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (Set.Ioc 0 (2 * Real.pi)) :=
        hcd.continuousOn.comp (by fun_prop) (fun θ _ => hz_ball r ⟨hr0.le, le_rfl⟩ θ)
      exact hc.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with ε hε θ _
      have hb := (hw.reg_properties hε).2.1 _ (hz_ball r ⟨hr0.le, le_rfl⟩ θ)
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      have h1 := hMw _ (hz_cb r ⟨hr0.le, le_rfl⟩ θ)
      rw [Real.norm_eq_abs, abs_of_nonneg (hw.nonneg _ (hz_ball r ⟨hr0.le, le_rfl⟩ θ))] at h1
      exact hb.2.trans (h1.trans (le_max_left _ _))
    · refine Filter.Eventually.of_forall (fun θ => ?_)
      have hnn := hw.nonneg _ (hz_ball r ⟨hr0.le, le_rfl⟩ θ)
      simpa [regPhase, max_eq_left hnn] using
        smoothPosApprox_tendsto (w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
  have hcmsq : Tendsto (fun ε => circleMeanSq (regPhase ε w) z₀ r) (𝓝[>] (0 : ℝ))
      (𝓝 (circleMeanSq w z₀ r)) := by
    unfold circleMeanSq
    refine intervalIntegral_tendsto_of_dominated h2pi_nn (sq_nonneg M) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hcd := (hw.reg_properties hε).1
      have hc : ContinuousOn (fun θ : ℝ => regPhase ε w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
          (Set.Ioc 0 (2 * Real.pi)) :=
        (hcd.continuousOn.comp (by fun_prop) (fun θ _ => hz_ball r ⟨hr0.le, le_rfl⟩ θ)).pow 2
      exact hc.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with ε hε θ _
      have hb := (hw.reg_properties hε).2.1 _ (hz_ball r ⟨hr0.le, le_rfl⟩ θ)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := hMw _ (hz_cb r ⟨hr0.le, le_rfl⟩ θ)
      rw [Real.norm_eq_abs, abs_of_nonneg (hw.nonneg _ (hz_ball r ⟨hr0.le, le_rfl⟩ θ))] at h1
      exact pow_le_pow_left₀ hb.1 (hb.2.trans (h1.trans (le_max_left _ _))) 2
    · refine Filter.Eventually.of_forall (fun θ => ?_)
      have hnn := hw.nonneg _ (hz_ball r ⟨hr0.le, le_rfl⟩ θ)
      have h1 : Tendsto (fun ε => regPhase ε w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (𝓝[>] (0 : ℝ)) (𝓝 (w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) := by
        simpa [regPhase, max_eq_left hnn] using
          smoothPosApprox_tendsto (w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      exact h1.pow 2
  have hced_ρ : ∀ ρ ∈ Set.Icc (0 : ℝ) r,
      Tendsto (fun ε => circleEnergyDensity (regPhase ε w) z₀ ρ) (𝓝[>] (0 : ℝ))
        (𝓝 (circleEnergyDensity w z₀ ρ)) := by
    intro ρ hρ
    unfold circleEnergyDensity
    refine tendsto_const_nhds.mul ?_
    refine intervalIntegral_tendsto_of_dominated h2pi_nn (sq_nonneg L) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      obtain ⟨hcd, hbounds, hgrad, _⟩ := hw.reg_properties hε
      have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w)) (Metric.ball z₀ R) := fun z hz =>
        ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
      have hgs_c : ContinuousOn (gradSqReal (regPhase ε w)) (Metric.ball z₀ R) :=
        (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2).add
        (((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2)
      have hphase_eq : ∀ z ∈ Metric.ball z₀ R, phaseGradSq (regPhase ε w) z = gradSqReal (regPhase ε w) z := by
        intro z hz
        unfold phaseGradSq
        split_ifs with hpos
        · rfl
        · have hv0 : regPhase ε w z = 0 := le_antisymm (not_lt.mp hpos) (hbounds z hz).1
          have hmin : IsLocalMin (regPhase ε w) z := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
            rw [hv0]; exact (hbounds u hu).1
          simp [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]
      have hc : ContinuousOn (fun θ : ℝ => phaseGradSq (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (Set.Ioc 0 (2 * Real.pi)) :=
        (hgs_c.congr (fun z hz => hphase_eq z hz)).comp (by fun_prop) (fun θ _ => hz_ball ρ hρ θ)
      exact hc.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with ε hε θ _
      obtain ⟨_, hbounds, hgrad, _⟩ := hw.reg_properties hε
      have hz := hz_ball ρ hρ θ
      have hz_c := hz_cb ρ hρ θ
      rw [Real.norm_eq_abs, abs_of_nonneg (phaseGradSq_nonneg _ _)]
      have hle_gs : phaseGradSq (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤
          gradSqReal (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        unfold phaseGradSq; split_ifs
        · exact le_rfl
        · exact gradSqReal_nonneg _ _
      rw [hgrad _ hz] at hle_gs
      have hψ' := smoothPosApproxDeriv_bounds hε (w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      have hpg_le : phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤ L ^ 2 := by
        unfold phaseGradSq
        split_ifs with hpos
        · exact hL _ hz_c hpos
        · exact sq_nonneg L
      have hsq1 : smoothPosApproxDeriv ε (w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ 2 ≤ 1 := by
        nlinarith [hψ'.1, hψ'.2]
      exact hle_gs.trans ((mul_le_of_le_one_left (phaseGradSq_nonneg _ _) hsq1).trans hpg_le)
    · refine Filter.Eventually.of_forall (fun θ => ?_)
      have hz := hz_ball ρ hρ θ
      have hlim_ψ' := smoothPosApproxDeriv_tendsto (w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      have hlim_prod : Tendsto (fun ε : ℝ =>
          smoothPosApproxDeriv ε (w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ 2 *
          phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (𝓝[>] (0 : ℝ))
          (𝓝 ((if 0 < w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) then (1 : ℝ) else 0) ^ 2 *
            phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) :=
        (hlim_ψ'.pow 2).mul_const _
      have htarget :
          (if 0 < w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) then (1 : ℝ) else 0) ^ 2 *
            phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
          phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        unfold phaseGradSq; split_ifs <;> simp
      rw [htarget] at hlim_prod
      refine hlim_prod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      obtain ⟨_, hbounds, hgrad, _⟩ := hw.reg_properties hε
      have hphase_eq : phaseGradSq (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
          gradSqReal (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        unfold phaseGradSq
        split_ifs with hpos
        · rfl
        · have hv0 : regPhase ε w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 :=
            le_antisymm (not_lt.mp hpos) (hbounds _ hz).1
          have hmin : IsLocalMin (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
            rw [hv0]; exact (hbounds u hu).1
          simp [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]
      rw [hphase_eq, hgrad _ hz]
  -- Continuity of `circleEnergyDensity (regPhase ε w) z₀` on `[0, r]` and bound `≤ 2π r L²`:
  have hced_reg_meas : ∀ ε, 0 < ε →
      AEStronglyMeasurable (circleEnergyDensity (regPhase ε w) z₀) (volume.restrict (Set.Ioc 0 r)) := by
    intro ε hε
    obtain ⟨hcd, hbounds, _, hlap⟩ := hw.reg_properties hε
    -- Use `HasDerivAt` from `c2_subharmonic_core_bounds` or `ContinuousOn` on `(0, r)`!
    have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w)) (Metric.ball z₀ R) := fun z hz =>
      ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
    have hgs_c : ContinuousOn (gradSqReal (regPhase ε w)) (Metric.ball z₀ R) :=
      (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2).add
      (((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2)
    have hmap : Continuous (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by fun_prop
    have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Set.Icc 0 r ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := fun p hp => hz_ball p.1 hp.1 p.2
    have hF_c : ContinuousOn (fun p : ℝ × ℝ =>
        p.1 * gradSqReal (regPhase ε w) (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
        (Set.Icc 0 r ×ˢ Set.Icc 0 (2 * Real.pi)) :=
      continuous_fst.continuousOn.mul (hgs_c.comp hmap.continuousOn hmaps)
    have hint_prod : Integrable (fun p : ℝ × ℝ =>
        p.1 * gradSqReal (regPhase ε w) (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
        ((volume.restrict (Set.Ioc 0 r)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
      rw [Measure.prod_restrict]
      exact (hF_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hm1 := hint_prod.integral_prod_left.aestronglyMeasurable
    refine hm1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    unfold circleEnergyDensity
    rw [intervalIntegral.integral_of_le h2pi_nn, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun θ _ => ?_)
    congr 1
    have hz := hz_ball ρ ⟨hρ.1.le, hρ.2⟩ θ
    unfold phaseGradSq
    split_ifs with hpos
    · rfl
    · set z : ℂ := z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hv0 : regPhase ε w z = 0 := le_antisymm (not_lt.mp hpos) (hbounds z hz).1
      have hmin : IsLocalMin (regPhase ε w) z := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
        rw [hv0]; exact (hbounds u hu).1
      symm; simp [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]
  have hced_reg_bound : ∀ ε, 0 < ε → ∀ ρ ∈ Set.Ioc (0 : ℝ) r,
      ‖circleEnergyDensity (regPhase ε w) z₀ ρ‖ ≤ 2 * Real.pi * r * L ^ 2 := by
    intro ε hε ρ hρ
    obtain ⟨_, _, hgrad, _⟩ := hw.reg_properties hε
    unfold circleEnergyDensity
    have hnn_int : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        phaseGradSq (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
      intervalIntegral.integral_nonneg h2pi_nn (fun θ _ => phaseGradSq_nonneg _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hρ.1.le hnn_int)]
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        phaseGradSq (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤ L ^ 2 := by
      intro θ _
      have hz := hz_ball ρ ⟨hρ.1.le, hρ.2⟩ θ
      have hz_c := hz_cb ρ ⟨hρ.1.le, hρ.2⟩ θ
      have hle_gs : phaseGradSq (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤
          gradSqReal (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        unfold phaseGradSq; split_ifs
        · exact le_rfl
        · exact gradSqReal_nonneg _ _
      rw [hgrad _ hz] at hle_gs
      have hψ' := smoothPosApproxDeriv_bounds hε (w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      have hpg_le : phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤ L ^ 2 := by
        unfold phaseGradSq; split_ifs with hpos
        · exact hL _ hz_c hpos
        · exact sq_nonneg L
      have hsq1 : smoothPosApproxDeriv ε (w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ 2 ≤ 1 := by
        nlinarith [hψ'.1, hψ'.2]
      exact hle_gs.trans ((mul_le_of_le_one_left (phaseGradSq_nonneg _ _) hsq1).trans hpg_le)
    have hint_θ : IntervalIntegrable (fun θ =>
        phaseGradSq (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) volume 0 (2 * Real.pi) := by
      -- Bounded measurable on `[0, 2π]`:
      obtain ⟨hcd, hbounds, _, _⟩ := hw.reg_properties hε
      have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w)) (Metric.ball z₀ R) := fun z hz =>
        ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
      have hgs_c : ContinuousOn (gradSqReal (regPhase ε w)) (Metric.ball z₀ R) :=
        (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2).add
        (((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2)
      have hc : ContinuousOn (fun θ : ℝ => phaseGradSq (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
          (Set.Icc 0 (2 * Real.pi)) := by
        refine (hgs_c.comp (by fun_prop) (fun θ _ => hz_ball ρ ⟨hρ.1.le, hρ.2⟩ θ)).congr (fun θ _ => ?_)
        have hz := hz_ball ρ ⟨hρ.1.le, hρ.2⟩ θ
        unfold phaseGradSq; split_ifs with hpos
        · rfl
        · set z : ℂ := z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          have hv0 : regPhase ε w z = 0 := le_antisymm (not_lt.mp hpos) (hbounds z hz).1
          have hmin : IsLocalMin (regPhase ε w) z := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
            rw [hv0]; exact (hbounds u hu).1
          change (0 : ℝ) = gradSqReal (regPhase ε w) z
          simp [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]
      exact hc.intervalIntegrable_of_Icc h2pi_nn
    have hmono := intervalIntegral.integral_mono_on h2pi_nn hint_θ (intervalIntegrable_const (μ := volume)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hmul := mul_le_mul hρ.2 hmono hnn_int hr0.le
    linarith
  have hde : Tendsto (fun ε => dirichletEnergy (regPhase ε w) z₀ r) (𝓝[>] (0 : ℝ))
      (𝓝 (dirichletEnergy w z₀ r)) := by
    unfold dirichletEnergy
    refine intervalIntegral_tendsto_of_dominated hr0.le (by positivity)
      (Filter.eventually_of_mem self_mem_nhdsWithin hced_reg_meas)
      (Filter.eventually_of_mem self_mem_nhdsWithin hced_reg_bound) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    exact hced_ρ ρ ⟨hρ.1.le, hρ.2⟩
  have hint_ced : IntervalIntegrable (circleEnergyDensity w z₀) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr0.le]
    have hseq : ∀ n : ℕ, 0 < (1 : ℝ) / ((n : ℝ) + 1) := fun n => by positivity
    have hlim_seq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Filter.Eventually.of_forall hseq⟩
    have hm : AEStronglyMeasurable (circleEnergyDensity w z₀) (volume.restrict (Set.Ioc 0 r)) :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun n => hced_reg_meas _ (hseq n))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
            exact (hced_ρ ρ ⟨hρ.1.le, hρ.2⟩).comp hlim_seq)
    refine Integrable.mono' (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => 2 * Real.pi * r * L ^ 2) (Set.Ioc 0 r) volume) hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    have hlim_norm := ((hced_ρ ρ ⟨hρ.1.le, hρ.2⟩).comp hlim_seq).norm
    exact le_of_tendsto hlim_norm (Filter.Eventually.of_forall fun n => hced_reg_bound _ (hseq n) ρ hρ)
  exact ⟨hcm, hcmsq, hced_ρ r ⟨hr0.le, le_rfl⟩, hde, hint_ced⟩

lemma IsSubharmonicPhase.dirichletEnergy_nonneg {w : ℂ → ℝ} {z₀ : ℂ} {R r : ℝ}
    (_hw : IsSubharmonicPhase w z₀ R) (hr0 : 0 ≤ r) :
    0 ≤ dirichletEnergy w z₀ r := by
  unfold dirichletEnergy circleEnergyDensity
  refine intervalIntegral.integral_nonneg hr0 (fun ρ hρ => ?_)
  exact mul_nonneg hρ.1 (intervalIntegral.integral_nonneg (by positivity) (fun _ _ => phaseGradSq_nonneg _ _))

lemma IsSubharmonicPhase.dirichletEnergy_mono {w : ℂ → ℝ} {z₀ : ℂ} {R r₁ r₂ : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂R : r₂ < R) :
    dirichletEnergy w z₀ r₁ ≤ dirichletEnergy w z₀ r₂ := by
  have hint2 := (hw.reg_tendsto_all (lt_of_lt_of_le hr₁ hr₁₂) hr₂R).2.2.2.2
  have hint1 : IntervalIntegrable (circleEnergyDensity w z₀) volume 0 r₁ :=
    hint2.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le (lt_of_lt_of_le hr₁ hr₁₂).le]; exact ⟨hr₁.le, hr₁₂⟩))
  have hint12 : IntervalIntegrable (circleEnergyDensity w z₀) volume r₁ r₂ :=
    hint2.mono_set (by
      rw [Set.uIcc_of_le hr₁₂, Set.uIcc_of_le (lt_of_lt_of_le hr₁ hr₁₂).le]
      exact fun x hx => ⟨hr₁.le.trans hx.1, hx.2⟩)
  unfold dirichletEnergy
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint12]
  have hnn : 0 ≤ ∫ ρ in r₁..r₂, circleEnergyDensity w z₀ ρ := by
    refine intervalIntegral.integral_nonneg hr₁₂ (fun ρ hρ => ?_)
    unfold circleEnergyDensity
    exact mul_nonneg (hr₁.le.trans hρ.1) (intervalIntegral.integral_nonneg (by positivity) (fun _ _ => phaseGradSq_nonneg _ _))
  linarith

/-- Circle submean inequality `w(z₀) ≤ (2π)⁻¹ ∫₀^{2π} w(z₀ + r e^{iθ}) dθ` for any
    `IsSubharmonicPhase`. -/
theorem IsSubharmonicPhase.circleMean_ge {w : ℂ → ℝ} {z₀ : ℂ} {R r : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hr0 : 0 < r) (hrR : r < R) :
    w z₀ ≤ circleMean w z₀ r := by
  have hlim_lhs : Tendsto (fun ε => regPhase ε w z₀) (𝓝[>] (0 : ℝ)) (𝓝 (w z₀)) := by
    have hnn := hw.nonneg z₀ (Metric.mem_ball_self (lt_trans hr0 hrR))
    simpa [regPhase, max_eq_left hnn] using smoothPosApprox_tendsto (w z₀)
  have hlim_rhs := (hw.reg_tendsto_all hr0 hrR).1
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨hcd, hbounds, _, hlap⟩ := hw.reg_properties hε
  exact (c2_subharmonic_core_bounds hcd (fun z hz => (hbounds z hz).1) hlap).1 r hr0 hrR

/-- Circle submean-square inequality `w(z₀)² ≤ (2π)⁻¹ m_w(z₀, r)` for any `IsSubharmonicPhase`. -/
theorem IsSubharmonicPhase.circleMeanSq_ge {w : ℂ → ℝ} {z₀ : ℂ} {R r : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hr0 : 0 < r) (hrR : r < R) :
    w z₀ ^ 2 ≤ (2 * Real.pi)⁻¹ * circleMeanSq w z₀ r := by
  have hcm := hw.circleMean_ge hr0 hrR
  have hnn0 := hw.nonneg z₀ (Metric.mem_ball_self (lt_trans hr0 hrR))
  -- By Cauchy–Schwarz on `[0, 2π]`: `(∫ w dθ)² ≤ 2π ∫ w² dθ`!
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hc_w : ContinuousOn (fun θ : ℝ => w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      (Set.Icc 0 (2 * Real.pi)) :=
    hw.continuousOn.comp (by fun_prop) (fun θ _ => by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hrR)
  set c : ℝ := circleMean w z₀ r
  have hnn_sq : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - c) ^ 2 :=
    intervalIntegral.integral_nonneg h2pi_pos.le (fun _ _ => sq_nonneg _)
  have hi2 : IntervalIntegrable (fun θ => w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
      volume 0 (2 * Real.pi) := (hc_w.pow 2).intervalIntegrable_of_Icc h2pi_pos.le
  have hi1 : IntervalIntegrable (fun θ => 2 * c * w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
      volume 0 (2 * Real.pi) := (hc_w.const_mul _).intervalIntegrable_of_Icc h2pi_pos.le
  have hexp : ∀ θ, (w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - c) ^ 2 =
      w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 -
      2 * c * w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) + c ^ 2 := fun _ => by ring
  simp_rw [hexp] at hnn_sq
  rw [intervalIntegral.integral_add (hi2.sub hi1) (intervalIntegrable_const (μ := volume)),
    intervalIntegral.integral_sub hi2 hi1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hnn_sq
  have hc_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
      2 * Real.pi * c := by
    dsimp [c, circleMean]
    rw [← mul_assoc, mul_inv_cancel₀ h2pi_pos.ne', one_mul]
  rw [hc_int] at hnn_sq
  have hcs : c ^ 2 ≤ (2 * Real.pi)⁻¹ * circleMeanSq w z₀ r := by
    unfold circleMeanSq
    rw [← div_eq_inv_mul, le_div_iff₀ h2pi_pos]
    nlinarith
  exact (pow_le_pow_left₀ hnn0 hcm 2).trans hcs

/-- Maximum principle on `B(z₀, r)` for an `IsSubharmonicPhase`: if `w` is positive somewhere in
    `B(z₀, r)` (`0 < r < R`), then `w` is positive somewhere on `∂B(z₀, r)`. -/
theorem IsSubharmonicPhase.max_principle_pos {w : ℂ → ℝ} {z₀ : ℂ} {R r : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hr0 : 0 < r) (hrR : r < R)
    (hpos : ∃ y ∈ Metric.ball z₀ r, 0 < w y) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      0 < w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  -- Maximize `w` on compact `closedBall z₀ r`, then maximize `‖z - z₀‖` on the compact maximizer set!
  have hcb_comp : IsCompact (Metric.closedBall z₀ r) := isCompact_closedBall z₀ r
  have hcb_sub : Metric.closedBall z₀ r ⊆ Metric.ball z₀ R := Metric.closedBall_subset_ball hrR
  have hcb_ne : (Metric.closedBall z₀ r).Nonempty := ⟨z₀, Metric.mem_closedBall_self hr0.le⟩
  obtain ⟨zM, hzM_mem, hzM_max⟩ := hcb_comp.exists_isMaxOn hcb_ne (hw.continuousOn.mono hcb_sub)
  set M : ℝ := w zM
  rcases hpos with ⟨y, hy_ball, hy_pos⟩
  have hM_pos : 0 < M := lt_of_lt_of_le hy_pos (hzM_max (Metric.ball_subset_closedBall hy_ball))
  -- Compact nonempty maximizer set `K = {z ∈ closedBall z₀ r | w z = M}`:
  let K : Set ℂ := {z ∈ Metric.closedBall z₀ r | w z = M}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed (Metric.closedBall z₀ r ∩ w ⁻¹' {M}) :=
      (hw.continuousOn.mono hcb_sub).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
    convert h1 using 1; ext z; simp [K]
  have hK_comp : IsCompact K := hcb_comp.of_isClosed_subset hK_closed (fun _ hz => hz.1)
  have hK_ne : K.Nonempty := ⟨zM, hzM_mem, rfl⟩
  obtain ⟨zstar, hzstar_K, hzstar_max⟩ :=
    hK_comp.exists_isMaxOn hK_ne (continuous_id.dist (continuous_const (y := z₀))).continuousOn
  -- Show `dist zstar z₀ = r`: if `dist zstar z₀ < r`, pick a tiny circle around `zstar` inside `B(z₀, r)`
  -- whose outermost point has `dist > dist zstar z₀`, hence `w < M`, contradicting `circleMean_ge`!
  have hdist_eq : dist zstar z₀ = r := by
    have hle : dist zstar z₀ ≤ r := Metric.mem_closedBall.mp hzstar_K.1
    by_contra hne
    have hlt : dist zstar z₀ < r := lt_of_le_of_ne hle hne
    set δ : ℝ := (r - dist zstar z₀) / 2
    have hδ0 : 0 < δ := by dsimp [δ]; linarith
    have hsub : Metric.ball zstar (2 * δ) ⊆ Metric.ball z₀ R := by
      intro z hz
      rw [Metric.mem_ball] at hz ⊢
      have h1 : dist z z₀ < r := (dist_triangle z zstar z₀).trans_lt (by dsimp [δ] at hz; linarith)
      exact h1.trans hrR
    have hw_shift : IsSubharmonicPhase w zstar (2 * δ) := hw.shift_ball hsub
    -- Outermost point on `∂B(zstar, δ)` has `dist > dist zstar z₀`, so `w < M` there!
    set θ0 : ℝ := if zstar = z₀ then 0 else Complex.arg (zstar - z₀)
    have hz_out_dist : dist zstar z₀ < dist (zstar + (δ : ℂ) * Complex.exp ((θ0 : ℂ) * Complex.I)) z₀ := by
      by_cases hzz : zstar = z₀
      · subst hzz
        simp [dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg hδ0.le,
          Complex.norm_exp_ofReal_mul_I, hδ0]
      · have hne0 : zstar - z₀ ≠ 0 := sub_ne_zero.mpr hzz
        have hθ0 : θ0 = Complex.arg (zstar - z₀) := if_neg hzz
        rw [hθ0, dist_eq_norm, dist_eq_norm]
        have hpolar : zstar - z₀ = (‖zstar - z₀‖ : ℂ) * Complex.exp ((Complex.arg (zstar - z₀) : ℂ) * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I (zstar - z₀)).symm
        have hadd : zstar + (δ : ℂ) * Complex.exp ((Complex.arg (zstar - z₀) : ℂ) * Complex.I) - z₀ =
            ((‖zstar - z₀‖ + δ : ℝ) : ℂ) * Complex.exp ((Complex.arg (zstar - z₀) : ℂ) * Complex.I) := by
          calc zstar + (δ : ℂ) * Complex.exp ((Complex.arg (zstar - z₀) : ℂ) * Complex.I) - z₀
              = (zstar - z₀) + (δ : ℂ) * Complex.exp ((Complex.arg (zstar - z₀) : ℂ) * Complex.I) := by ring
            _ = (‖zstar - z₀‖ : ℂ) * Complex.exp ((Complex.arg (zstar - z₀) : ℂ) * Complex.I) +
                  (δ : ℂ) * Complex.exp ((Complex.arg (zstar - z₀) : ℂ) * Complex.I) := by rw [← hpolar]
            _ = _ := by push_cast; ring
        rw [hadd, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Complex.norm_exp_ofReal_mul_I, mul_one]
        linarith
    have hz_out_cb : zstar + (δ : ℂ) * Complex.exp ((θ0 : ℂ) * Complex.I) ∈ Metric.closedBall z₀ r := by
      rw [Metric.mem_closedBall]
      have h1 : dist (zstar + (δ : ℂ) * Complex.exp ((θ0 : ℂ) * Complex.I)) zstar = δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hδ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (dist_triangle _ zstar z₀).trans (by dsimp [δ] at h1 ⊢; linarith)
    have hw_out_lt : w (zstar + (δ : ℂ) * Complex.exp ((θ0 : ℂ) * Complex.I)) < M := by
      have hleM := hzM_max hz_out_cb
      refine lt_of_le_of_ne hleM (fun heq => ?_)
      have hmemK : zstar + (δ : ℂ) * Complex.exp ((θ0 : ℂ) * Complex.I) ∈ K := ⟨hz_out_cb, heq⟩
      have hmax := hzstar_max hmemK
      exact not_lt_of_ge hmax hz_out_dist
    -- Shift angle `θ1 ∈ [0, 2π)` representing `θ0` mod `2π`!
    set θ1 : ℝ := if 0 ≤ θ0 then θ0 else θ0 + 2 * Real.pi
    have hθ0_bounds : -Real.pi ≤ θ0 ∧ θ0 ≤ Real.pi := by
      dsimp [θ0]; split_ifs
      · exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
      · exact ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    have hθ1_mem : θ1 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      dsimp [θ1]; split_ifs with h0
      · exact ⟨h0, by linarith [hθ0_bounds.2, Real.pi_pos]⟩
      · exact ⟨by linarith [hθ0_bounds.1, Real.pi_pos], by linarith [not_le.mp h0]⟩
    have hexp_eq : Complex.exp ((θ1 : ℂ) * Complex.I) = Complex.exp ((θ0 : ℂ) * Complex.I) := by
      dsimp [θ1]
      split_ifs
      · rfl
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          simp [Complex.ofReal_mul, Complex.ofReal_ofNat]
        rw [h2pi, mul_one]
    -- Since `g(θ) := M - w(zstar + δ e^{iθ}) ≥ 0` is continuous on `[0, 2π]` and `> 0` at `θ1`,
    -- its integral is strictly positive, contradicting `M = w zstar ≤ circleMean w zstar δ`!
    let g : ℝ → ℝ := fun θ => M - w (zstar + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    have hg_cont : ContinuousOn g (Set.Icc 0 (2 * Real.pi)) := by
      refine continuousOn_const.sub (hw.continuousOn.comp (by fun_prop) (fun θ _ => ?_))
      have h1 : dist (zstar + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) zstar = δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hδ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hsub (by rw [Metric.mem_ball, h1]; linarith)
    have hg_nn : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ g θ := by
      intro θ _
      have hcb : zstar + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.closedBall z₀ r := by
        rw [Metric.mem_closedBall]
        have h1 : dist (zstar + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) zstar = δ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hδ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (dist_triangle _ zstar z₀).trans (by dsimp [δ] at h1 ⊢; linarith)
      exact sub_nonneg.mpr (hzM_max hcb)
    have hg_pos : 0 < g θ1 := by
      dsimp [g]; rw [hexp_eq]; linarith
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hg_int_pos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
      obtain ⟨η, hη0, hη⟩ := Metric.continuousWithinAt_iff.mp (hg_cont θ1 hθ1_mem) (g θ1 / 2) (half_pos hg_pos)
      set a : ℝ := max 0 (θ1 - η / 2)
      set b : ℝ := min (2 * Real.pi) (θ1 + η / 2)
      have hab : a < b := by
        dsimp [a, b]
        rcases eq_or_lt_of_le hθ1_mem.1 with h0 | h0
        · rw [← h0]; simp only [zero_sub, zero_add]
          rw [max_eq_left (by linarith), lt_min_iff]
          exact ⟨h2pi_pos, half_pos hη0⟩
        · rcases eq_or_lt_of_le hθ1_mem.2 with h2p | h2p
          · rw [h2p]; rw [min_eq_left (by linarith), max_lt_iff]
            exact ⟨h2pi_pos, by linarith⟩
          · exact max_lt (lt_min h2pi_pos (by linarith)) (lt_min (by linarith) (by linarith))
      have ha0 : 0 ≤ a := le_max_left _ _
      have hb2pi : b ≤ 2 * Real.pi := min_le_left _ _
      have hsub_ab : Set.Icc a b ⊆ Set.Icc 0 (2 * Real.pi) := fun x hx => ⟨ha0.trans hx.1, hx.2.trans hb2pi⟩
      have hge_half : ∀ θ ∈ Set.Icc a b, g θ1 / 2 ≤ g θ := by
        intro θ hθ
        have hdist : dist θ θ1 < η := by
          rw [Real.dist_eq, abs_lt]
          have h1 : θ1 - η / 2 ≤ a := le_max_right _ _
          have h2 : b ≤ θ1 + η / 2 := min_le_right _ _
          exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        have h3 := hη (hsub_ab hθ) hdist
        rw [Real.dist_eq] at h3
        linarith [(abs_lt.mp h3).1]
      have hi_0a : IntervalIntegrable g volume 0 a := (hg_cont.mono (show Set.Icc 0 a ⊆ Set.Icc 0 (2 * Real.pi) from fun x hx => ⟨hx.1, hx.2.trans (hab.le.trans hb2pi)⟩)).intervalIntegrable_of_Icc ha0
      have hi_ab : IntervalIntegrable g volume a b := (hg_cont.mono hsub_ab).intervalIntegrable_of_Icc hab.le
      have hi_b2 : IntervalIntegrable g volume b (2 * Real.pi) := (hg_cont.mono (show Set.Icc b (2 * Real.pi) ⊆ Set.Icc 0 (2 * Real.pi) from fun x hx => ⟨(ha0.trans hab.le).trans hx.1, hx.2⟩)).intervalIntegrable_of_Icc hb2pi
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hi_0a hi_ab
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hi_0a.trans hi_ab) hi_b2
      have hnn1 : 0 ≤ ∫ θ in (0 : ℝ)..a, g θ :=
        intervalIntegral.integral_nonneg ha0 (fun x hx => hg_nn x ⟨hx.1, hx.2.trans (hab.le.trans hb2pi)⟩)
      have hnn2 : 0 ≤ ∫ θ in b..(2 * Real.pi), g θ :=
        intervalIntegral.integral_nonneg hb2pi (fun x hx => hg_nn x ⟨(ha0.trans hab.le).trans hx.1, hx.2⟩)
      have hpos_ab : (b - a) * (g θ1 / 2) ≤ ∫ θ in a..b, g θ := by
        have hm := intervalIntegral.integral_mono_on hab.le (intervalIntegrable_const (μ := volume)) hi_ab hge_half
        rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        exact hm
      have hpos_prod : 0 < (b - a) * (g θ1 / 2) := mul_pos (sub_pos.mpr hab) (half_pos hg_pos)
      linarith
    have hcm_ge := hw_shift.circleMean_ge hδ0 (by linarith : δ < 2 * δ)
    rw [hzstar_K.2] at hcm_ge
    have hw_int : IntervalIntegrable (fun θ => w (zstar + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        volume 0 (2 * Real.pi) :=
      (hw.continuousOn.comp (by fun_prop) (fun θ _ => by
        have h1 : dist (zstar + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) zstar = δ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hδ0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hsub (by rw [Metric.mem_ball, h1]; linarith))).intervalIntegrable_of_Icc h2pi_pos.le
    have hg_eval : (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) =
        2 * Real.pi * M - ∫ θ in (0 : ℝ)..(2 * Real.pi),
          w (zstar + (δ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      dsimp [g]
      rw [intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume)) hw_int,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    unfold circleMean at hcm_ge
    rw [← div_eq_inv_mul, le_div_iff₀ h2pi_pos] at hcm_ge
    linarith
  -- Write `zstar = z₀ + r e^{i θ}` with `θ ∈ [0, 2π]`!
  set θ : ℝ := if 0 ≤ Complex.arg (zstar - z₀) then Complex.arg (zstar - z₀)
               else Complex.arg (zstar - z₀) + 2 * Real.pi
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    dsimp [θ]
    split_ifs with h1
    · exact ⟨h1, (Complex.arg_le_pi _).trans (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [Complex.neg_pi_lt_arg (zstar - z₀)], by linarith [not_le.mp h1]⟩
  have hzstar_eq : z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = zstar := by
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((Complex.arg (zstar - z₀) : ℂ) * Complex.I) := by
      dsimp [θ]
      split_ifs
      · rfl
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
        rw [h2pi, mul_one]
    rw [hexp, ← hdist_eq, dist_eq_norm, Complex.norm_mul_exp_arg_mul_I]
    ring
  exact ⟨θ, hθ_mem, by rw [hzstar_eq, hzstar_K.2]; exact hM_pos⟩

/-- **Lemma 4.1(a) — Integrated Flux Inequality:**
    For any `IsSubharmonicPhase w z₀ R` and `0 < r₁ ≤ r₂ < R`,
    `∫_{r₁}^{r₂} (2 / ρ) * I_w(z₀, ρ) dρ ≤ m_w(z₀, r₂) - m_w(z₀, r₁)`. -/
theorem lemma_4_1_a_integrated_flux {w : ℂ → ℝ} {z₀ : ℂ} {R r₁ r₂ : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂R : r₂ < R) :
    (∫ ρ in r₁..r₂, (2 / ρ) * dirichletEnergy w z₀ ρ) ≤
      circleMeanSq w z₀ r₂ - circleMeanSq w z₀ r₁ := by
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  -- Prove for `regPhase ε w` first, then pass `ε ↓ 0` by DCT!
  have hreg : ∀ ε, 0 < ε →
      (∫ ρ in r₁..r₂, (2 / ρ) * dirichletEnergy (regPhase ε w) z₀ ρ) ≤
        circleMeanSq (regPhase ε w) z₀ r₂ - circleMeanSq (regPhase ε w) z₀ r₁ := by
    intro ε hε
    obtain ⟨hcd, hbounds, _, hlap⟩ := hw.reg_properties hε
    have hcore := c2_subharmonic_core_bounds hcd (fun z hz => (hbounds z hz).1) hlap
    rw [hcore.2.2.1 r₁ r₂ hr₁ hr₁₂ hr₂R]
    -- Compare integrands pointwise on `[r₁, r₂]` using `hcore.2.1`!
    have hint_lhs : IntervalIntegrable (fun ρ => (2 / ρ) * dirichletEnergy (regPhase ε w) z₀ ρ)
        volume r₁ r₂ := by
      have hc1 : ContinuousOn (fun ρ : ℝ => 2 / ρ) (Set.Icc r₁ r₂) :=
        continuousOn_const.div continuousOn_id (fun ρ hρ => (lt_of_lt_of_le hr₁ hρ.1).ne')
      have hc2 : ContinuousOn (fun ρ => dirichletEnergy (regPhase ε w) z₀ ρ) (Set.Icc r₁ r₂) :=
        fun ρ hρ => (hcore.2.2.2 ρ (lt_of_lt_of_le hr₁ hρ.1) (lt_of_le_of_lt hρ.2 hr₂R)).continuousAt.continuousWithinAt
      exact (hc1.mul hc2).intervalIntegrable_of_Icc hr₁₂
    have hint_rhs : IntervalIntegrable (fun ρ => 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        regPhase ε w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (Real.cos θ * partialX (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
           Real.sin θ * partialY (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))
        volume r₁ r₂ := by
      have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w)) (Metric.ball z₀ R) := fun z hz =>
        ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
      have hvx_c : ContinuousOn (partialX (regPhase ε w)) (Metric.ball z₀ R) :=
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn
      have hvy_c : ContinuousOn (partialY (regPhase ε w)) (Metric.ball z₀ R) :=
        ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn
      have hmap : Continuous (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by fun_prop
      have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
          (Set.Icc r₁ r₂ ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
        rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hr₁.le.trans h1), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact lt_of_le_of_lt h2 hr₂R
      have hF_c : ContinuousOn (fun p : ℝ × ℝ =>
          2 * (regPhase ε w (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) *
            (Real.cos p.2 * partialX (regPhase ε w) (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) +
             Real.sin p.2 * partialY (regPhase ε w) (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))))
          (Set.Icc r₁ r₂ ×ˢ Set.Icc 0 (2 * Real.pi)) :=
        continuousOn_const.mul ((hcd.continuousOn.comp hmap.continuousOn hmaps).mul
          (((Real.continuous_cos.comp continuous_snd).continuousOn.mul (hvx_c.comp hmap.continuousOn hmaps)).add
           ((Real.continuous_sin.comp continuous_snd).continuousOn.mul (hvy_c.comp hmap.continuousOn hmaps))))
      have hint_prod : Integrable (fun p : ℝ × ℝ =>
          2 * (regPhase ε w (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) *
            (Real.cos p.2 * partialX (regPhase ε w) (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) +
             Real.sin p.2 * partialY (regPhase ε w) (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))))
          ((volume.restrict (Set.Ioc r₁ r₂)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
        rw [Measure.prod_restrict]
        exact (hF_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr₁₂]
      refine IntegrableOn.congr_fun hint_prod.integral_prod_left (fun ρ _ => ?_) measurableSet_Ioc
      rw [intervalIntegral.integral_of_le h2pi_nn, ← MeasureTheory.integral_const_mul]
    refine intervalIntegral.integral_mono_on hr₁₂ hint_lhs hint_rhs (fun ρ hρ => ?_)
    have hρ_pos : 0 < ρ := lt_of_lt_of_le hr₁ hρ.1
    have hρ_R : ρ < R := lt_of_le_of_lt hρ.2 hr₂R
    have hflux := hcore.2.1 ρ hρ_pos hρ_R
    have hmul : (2 / ρ) * dirichletEnergy (regPhase ε w) z₀ ρ ≤
        (2 / ρ) * (ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          regPhase ε w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Real.cos θ * partialX (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
             Real.sin θ * partialY (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) :=
      mul_le_mul_of_nonneg_left hflux (by positivity)
    have hsimp : (2 / ρ) * (ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          regPhase ε w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Real.cos θ * partialX (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
             Real.sin θ * partialY (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) =
        2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          regPhase ε w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (Real.cos θ * partialX (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
             Real.sin θ * partialY (regPhase ε w) (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hρ_pos.ne']
    linarith
  -- Pass `ε ↓ 0` by DCT on `[r₁, r₂]`!
  obtain ⟨L, hL0, hL⟩ := hw.grad_bounded r₂ (lt_of_lt_of_le hr₁ hr₁₂) hr₂R
  set B : ℝ := (2 / r₁) * (2 * Real.pi * r₂ ^ 2 * L ^ 2)
  have hlim_lhs : Tendsto (fun ε => ∫ ρ in r₁..r₂, (2 / ρ) * dirichletEnergy (regPhase ε w) z₀ ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ ρ in r₁..r₂, (2 / ρ) * dirichletEnergy w z₀ ρ)) := by
    refine intervalIntegral_tendsto_of_dominated hr₁₂ (B := B) (by positivity) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      obtain ⟨hcd, hbounds, _, hlap⟩ := hw.reg_properties hε
      have hcore := c2_subharmonic_core_bounds hcd (fun z hz => (hbounds z hz).1) hlap
      have hc : ContinuousOn (fun ρ => (2 / ρ) * dirichletEnergy (regPhase ε w) z₀ ρ) (Set.Ioc r₁ r₂) :=
        ((continuousOn_const : ContinuousOn (fun _ : ℝ => (2 : ℝ)) (Set.Ioc r₁ r₂)).div continuousOn_id (fun ρ hρ => (lt_trans hr₁ hρ.1).ne')).mul
          (fun ρ hρ => (hcore.2.2.2 ρ (lt_trans hr₁ hρ.1) (lt_of_le_of_lt hρ.2 hr₂R)).continuousAt.continuousWithinAt)
      exact hc.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with ε hε ρ hρ
      have hρ_pos : 0 < ρ := lt_trans hr₁ hρ.1
      have hde_nn : 0 ≤ dirichletEnergy (regPhase ε w) z₀ ρ := by
        unfold dirichletEnergy circleEnergyDensity
        exact intervalIntegral.integral_nonneg hρ_pos.le (fun s hs =>
          mul_nonneg hs.1 (intervalIntegral.integral_nonneg h2pi_nn (fun _ _ => phaseGradSq_nonneg _ _)))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hde_nn)]
      have h2div : 2 / ρ ≤ 2 / r₁ := div_le_div_of_nonneg_left (by norm_num) hr₁ hρ.1.le
      -- Bound `dirichletEnergy (regPhase ε w) z₀ ρ ≤ 2π r₂² L²`:
      have hde_le : dirichletEnergy (regPhase ε w) z₀ ρ ≤ 2 * Real.pi * r₂ ^ 2 * L ^ 2 := by
        obtain ⟨hcd, hbounds, hgrad, hlap⟩ := hw.reg_properties hε
        have hcore := c2_subharmonic_core_bounds hcd (fun z hz => (hbounds z hz).1) hlap
        have hde_mono : dirichletEnergy (regPhase ε w) z₀ ρ ≤ dirichletEnergy (regPhase ε w) z₀ r₂ := by
          have hint_r₂ : IntervalIntegrable (circleEnergyDensity (regPhase ε w) z₀) volume 0 r₂ := by
            have h1 := (hw.reg_tendsto_all (lt_of_lt_of_le hr₁ hr₁₂) hr₂R).2.2.2.2
            -- Directly: `circleEnergyDensity (regPhase ε w) z₀` is integrable on `[0, r₂]` via `reg_properties`!
            have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w)) (Metric.ball z₀ R) := fun z hz =>
              ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
            have hgs_c : ContinuousOn (gradSqReal (regPhase ε w)) (Metric.ball z₀ R) :=
              (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2).add
              (((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2)
            have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
                (Set.Icc 0 r₂ ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
              rintro ⟨s, θ⟩ ⟨⟨hs1, hs2⟩, _⟩
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hs1, Complex.norm_exp_ofReal_mul_I, mul_one]
              exact lt_of_le_of_lt hs2 hr₂R
            have hint_p : Integrable (fun p : ℝ × ℝ =>
                p.1 * gradSqReal (regPhase ε w) (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
                ((volume.restrict (Set.Ioc 0 r₂)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
              rw [Measure.prod_restrict]
              exact ((continuous_fst.continuousOn.mul (hgs_c.comp (by fun_prop) hmaps)).integrableOn_compact
                (isCompact_Icc.prod isCompact_Icc)).mono_set
                (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (lt_of_lt_of_le hr₁ hr₁₂).le]
            refine IntegrableOn.congr_fun hint_p.integral_prod_left (fun s hs => ?_) measurableSet_Ioc
            unfold circleEnergyDensity
            rw [intervalIntegral.integral_of_le h2pi_nn, ← MeasureTheory.integral_const_mul]
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun θ _ => ?_)
            congr 1
            have hz : z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hs.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
              exact lt_of_le_of_lt hs.2 hr₂R
            unfold phaseGradSq; split_ifs with hpos
            · rfl
            · have hv0 : regPhase ε w (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 :=
                le_antisymm (not_lt.mp hpos) (hbounds _ hz).1
              have hmin : IsLocalMin (regPhase ε w) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
                filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
                rw [hv0]; exact (hbounds u hu).1
              symm; simp [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]
          have h1 := hint_r₂.mono_set (by
            rw [Set.uIcc_of_le hρ_pos.le, Set.uIcc_of_le (lt_of_lt_of_le hr₁ hr₁₂).le]
            exact fun x hx => ⟨hx.1, hx.2.trans hρ.2⟩)
          have h2 := hint_r₂.mono_set (by
            rw [Set.uIcc_of_le hρ.2, Set.uIcc_of_le (lt_of_lt_of_le hr₁ hr₁₂).le]
            exact fun x hx => ⟨hρ_pos.le.trans hx.1, hx.2⟩)
          unfold dirichletEnergy
          rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
          have hnn : 0 ≤ ∫ s in ρ..r₂, circleEnergyDensity (regPhase ε w) z₀ s :=
            intervalIntegral.integral_nonneg hρ.2 (fun s hs =>
              mul_nonneg (hρ_pos.le.trans hs.1) (intervalIntegral.integral_nonneg h2pi_nn (fun _ _ => phaseGradSq_nonneg _ _)))
          linarith
        -- Bound `dirichletEnergy (regPhase ε w) z₀ r₂ ≤ 2π r₂² L²`:
        refine hde_mono.trans ?_
        have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (regPhase ε w)) (Metric.ball z₀ R) := fun z hz =>
          ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
        have hgs_c : ContinuousOn (gradSqReal (regPhase ε w)) (Metric.ball z₀ R) :=
          (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2).add
          (((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn.pow 2)
        have hint_r₂ : IntervalIntegrable (circleEnergyDensity (regPhase ε w) z₀) volume 0 r₂ := by
          have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
              (Set.Icc 0 r₂ ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
            rintro ⟨s, θ⟩ ⟨⟨hs1, hs2⟩, _⟩
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hs1, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact lt_of_le_of_lt hs2 hr₂R
          have hint_p : Integrable (fun p : ℝ × ℝ =>
              p.1 * gradSqReal (regPhase ε w) (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
              ((volume.restrict (Set.Ioc 0 r₂)).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
            rw [Measure.prod_restrict]
            exact ((continuous_fst.continuousOn.mul (hgs_c.comp (by fun_prop) hmaps)).integrableOn_compact
              (isCompact_Icc.prod isCompact_Icc)).mono_set
              (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (lt_of_lt_of_le hr₁ hr₁₂).le]
          refine IntegrableOn.congr_fun hint_p.integral_prod_left (fun s hs => ?_) measurableSet_Ioc
          unfold circleEnergyDensity
          rw [intervalIntegral.integral_of_le h2pi_nn, ← MeasureTheory.integral_const_mul]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun θ _ => ?_)
          congr 1
          have hz : z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hs.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact lt_of_le_of_lt hs.2 hr₂R
          unfold phaseGradSq; split_ifs with hpos
          · rfl
          · have hv0 : regPhase ε w (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 :=
              le_antisymm (not_lt.mp hpos) (hbounds _ hz).1
            have hmin : IsLocalMin (regPhase ε w) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
              rw [hv0]; exact (hbounds u hu).1
            symm; simp [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]
        have hpt_s : ∀ s ∈ Set.Icc (0 : ℝ) r₂, circleEnergyDensity (regPhase ε w) z₀ s ≤ 2 * Real.pi * r₂ * L ^ 2 := by
          intro s hs
          unfold circleEnergyDensity
          have hmaps_s : MapsTo (fun θ : ℝ => z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
              (Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := fun θ _ => by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hs.1, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact lt_of_le_of_lt hs.2 hr₂R
          have hc_s : ContinuousOn (fun θ : ℝ => phaseGradSq (regPhase ε w) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
              (Set.Icc 0 (2 * Real.pi)) := by
            refine (hgs_c.comp (by fun_prop) hmaps_s).congr (fun θ hθ => ?_)
            have hz := hmaps_s hθ
            set z : ℂ := z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
            unfold phaseGradSq; split_ifs with hpos
            · rfl
            · have hv0 : regPhase ε w z = 0 := le_antisymm (not_lt.mp hpos) (hbounds z hz).1
              have hmin : IsLocalMin (regPhase ε w) z := by
                filter_upwards [Metric.isOpen_ball.mem_nhds hz] with u hu
                rw [hv0]; exact (hbounds u hu).1
              dsimp only [Function.comp_def]
              change (0 : ℝ) = gradSqReal (regPhase ε w) z
              rw [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]; simp
          have hpt_θ : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
              phaseGradSq (regPhase ε w) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤ L ^ 2 := by
            intro θ hθ
            have hz := hmaps_s hθ
            set z : ℂ := z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
            have hz_c : z ∈ Metric.closedBall z₀ r₂ := by
              rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hs.1, Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hs.2
            have hle1 : phaseGradSq (regPhase ε w) z ≤ gradSqReal (regPhase ε w) z := by
              unfold phaseGradSq; split_ifs; exact le_rfl; exact gradSqReal_nonneg _ _
            rw [hgrad z hz] at hle1
            have hψ' := smoothPosApproxDeriv_bounds hε (w z)
            have hsq1 : smoothPosApproxDeriv ε (w z) ^ 2 ≤ 1 := by nlinarith [hψ'.1, hψ'.2]
            have hpg : phaseGradSq w z ≤ L ^ 2 := by
              unfold phaseGradSq; split_ifs with hpos; exact hL z hz_c hpos; exact sq_nonneg L
            exact hle1.trans ((mul_le_of_le_one_left (phaseGradSq_nonneg _ _) hsq1).trans hpg)
          have hm := intervalIntegral.integral_mono_on h2pi_nn (hc_s.intervalIntegrable_of_Icc h2pi_nn)
            (intervalIntegrable_const (μ := volume)) hpt_θ
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
          have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
              phaseGradSq (regPhase ε w) (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
            intervalIntegral.integral_nonneg h2pi_nn (fun _ _ => phaseGradSq_nonneg _ _)
          have hmul := mul_le_mul hs.2 hm hnn (lt_of_lt_of_le hr₁ hr₁₂).le
          linarith
        have hmono := intervalIntegral.integral_mono_on (lt_of_lt_of_le hr₁ hr₁₂).le hint_r₂
          (intervalIntegrable_const (μ := volume)) hpt_s
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
        unfold dirichletEnergy
        nlinarith
      exact mul_le_mul h2div hde_le hde_nn (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
      exact tendsto_const_nhds.mul
        (hw.reg_tendsto_all (lt_trans hr₁ hρ.1) (lt_of_le_of_lt hρ.2 hr₂R)).2.2.2.1
  have hlim_rhs : Tendsto (fun ε => circleMeanSq (regPhase ε w) z₀ r₂ - circleMeanSq (regPhase ε w) z₀ r₁)
      (𝓝[>] (0 : ℝ)) (𝓝 (circleMeanSq w z₀ r₂ - circleMeanSq w z₀ r₁)) :=
    (hw.reg_tendsto_all (lt_of_lt_of_le hr₁ hr₁₂) hr₂R).2.1.sub
      (hw.reg_tendsto_all hr₁ (lt_of_le_of_lt hr₁₂ hr₂R)).2.1
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (Filter.eventually_of_mem self_mem_nhdsWithin hreg)

lemma IsSubharmonicPhase.circleMeanSq_mono {w : ℂ → ℝ} {z₀ : ℂ} {R r₁ r₂ : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂R : r₂ < R) :
    circleMeanSq w z₀ r₁ ≤ circleMeanSq w z₀ r₂ := by
  have hflux := lemma_4_1_a_integrated_flux hw hr₁ hr₁₂ hr₂R
  have hnn : 0 ≤ ∫ ρ in r₁..r₂, (2 / ρ) * dirichletEnergy w z₀ ρ :=
    intervalIntegral.integral_nonneg hr₁₂ (fun ρ hρ => by
      have hρ0 : 0 < ρ := lt_of_lt_of_le hr₁ hρ.1
      exact mul_nonneg (by positivity) (hw.dirichletEnergy_nonneg hρ0.le))
  linarith

/-- **Lemma 4.1(a) — Smooth Cutoff Upper Bound:**
    For any `IsSubharmonicPhase w z₀ R` and `0 < r` with `2 * r < R`,
    `I_w(z₀, r) ≤ (48 π / 7) * avg_{B(z₀, 2r)} w²`. -/
theorem lemma_4_1_a_cutoff_upper {w : ℂ → ℝ} {z₀ : ℂ} {R r : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hr0 : 0 < r) (h2rR : 2 * r < R) :
    dirichletEnergy w z₀ r ≤ (48 * Real.pi / 7) * discAvgSq w z₀ (2 * r) := by
  -- For every `s ∈ [3r/2, 2r]`, `(2/3) I_w(r) ≤ ∫_r^{3r/2} (2/ρ) I_w(ρ) dρ ≤ m_w(s)`!
  have hstep1 : ∀ s ∈ Set.Icc (3 * r / 2) (2 * r),
      (2 / 3 : ℝ) * dirichletEnergy w z₀ r ≤ circleMeanSq w z₀ s := by
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have hsR : s < R := lt_of_le_of_lt hs.2 h2rR
    have hflux := lemma_4_1_a_integrated_flux hw hr0 (by linarith [hs.1] : r ≤ s) hsR
    have hm_nn : 0 ≤ circleMeanSq w z₀ r :=
      intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)
    -- Split `[r, s]` at `3r/2`:
    have hint_rs : IntervalIntegrable (fun ρ => (2 / ρ) * dirichletEnergy w z₀ ρ) volume r s := by
      have hint_s := (hw.reg_tendsto_all hs0 hsR).2.2.2.2
      have hcont_I : ContinuousOn (fun ρ => dirichletEnergy w z₀ ρ) (Set.Icc 0 s) := by
        simpa [dirichletEnergy, Set.uIcc_of_le hs0.le] using
          intervalIntegral.continuousOn_primitive_interval' hint_s left_mem_uIcc
      have hmeas_I : AEStronglyMeasurable (fun ρ => dirichletEnergy w z₀ ρ) (volume.restrict (Set.Ioc r s)) :=
        (hcont_I.mono (show Set.Ioc r s ⊆ Set.Icc 0 s from fun ρ hρ => ⟨hr0.le.trans hρ.1.le, hρ.2⟩)).aestronglyMeasurable measurableSet_Ioc
      have hmeas_div : AEStronglyMeasurable (fun ρ : ℝ => 2 / ρ) (volume.restrict (Set.Ioc r s)) :=
        ((continuousOn_const : ContinuousOn (fun _ : ℝ => (2 : ℝ)) (Set.Ioc r s)).div continuousOn_id (fun ρ hρ => (lt_trans hr0 hρ.1).ne')).aestronglyMeasurable measurableSet_Ioc
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hs.1])]
      refine Integrable.mono'
        (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => (2 / r) * dirichletEnergy w z₀ s) (Set.Ioc r s) volume)
        (hmeas_div.mul hmeas_I) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
      have hρ0 : 0 < ρ := lt_trans hr0 hρ.1
      have hnn := hw.dirichletEnergy_nonneg hρ0.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hnn)]
      exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hr0 hρ.1.le)
        (hw.dirichletEnergy_mono hρ0 hρ.2 hsR) hnn (by positivity)
    have h1 : IntervalIntegrable (fun ρ => (2 / ρ) * dirichletEnergy w z₀ ρ) volume r (3 * r / 2) :=
      hint_rs.mono_set (by
        rw [Set.uIcc_of_le (by linarith : r ≤ 3 * r / 2), Set.uIcc_of_le (by linarith [hs.1])]
        exact fun x hx => ⟨hx.1, hx.2.trans hs.1⟩)
    have h2 : IntervalIntegrable (fun ρ => (2 / ρ) * dirichletEnergy w z₀ ρ) volume (3 * r / 2) s :=
      hint_rs.mono_set (by
        rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le (by linarith [hs.1])]
        exact fun x hx => ⟨(by linarith : r ≤ 3 * r / 2).trans hx.1, hx.2⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2] at hflux
    have hnn2 : 0 ≤ ∫ ρ in (3 * r / 2)..s, (2 / ρ) * dirichletEnergy w z₀ ρ :=
      intervalIntegral.integral_nonneg hs.1 (fun ρ hρ => by
        have hρ0 : 0 < ρ := by linarith [hρ.1]
        exact mul_nonneg (by positivity) (hw.dirichletEnergy_nonneg hρ0.le))
    have hpt : ∀ ρ ∈ Set.Icc r (3 * r / 2),
        (4 / (3 * r)) * dirichletEnergy w z₀ r ≤ (2 / ρ) * dirichletEnergy w z₀ ρ := by
      intro ρ hρ
      have hρ0 : 0 < ρ := lt_of_lt_of_le hr0 hρ.1
      have hdiv : 4 / (3 * r) ≤ 2 / ρ := by
        rw [div_le_div_iff₀ (by positivity) hρ0]
        linarith [hρ.2]
      exact mul_le_mul hdiv
        (hw.dirichletEnergy_mono hr0 hρ.1 (by linarith [hρ.2]))
        (hw.dirichletEnergy_nonneg hr0.le) (by positivity)
    have hmono := intervalIntegral.integral_mono_on (by linarith : r ≤ 3 * r / 2)
      (intervalIntegrable_const (μ := volume)) h1 hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hcalc : (3 * r / 2 - r) * (4 / (3 * r) * dirichletEnergy w z₀ r) =
        (2 / 3 : ℝ) * dirichletEnergy w z₀ r := by
      field_simp [hr0.ne']; ring
    linarith
  -- Multiply by `s` and integrate over `[3r/2, 2r]`!
  have hcm_cont : ContinuousOn (fun s => circleMeanSq w z₀ s) (Set.Icc 0 (2 * r)) := by
    have hmap : Continuous (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by fun_prop
    have hmaps : MapsTo (fun p : ℝ × ℝ => z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Set.Icc 0 (2 * r) ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball z₀ R) := by
      rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg h1, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact lt_of_le_of_lt h2 h2rR
    have hF_c : ContinuousOn (fun p : ℝ × ℝ => w (z₀ + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ^ 2)
        (Set.Icc 0 (2 * r) ×ˢ Set.Icc 0 (2 * Real.pi)) :=
      (hw.continuousOn.comp hmap.continuousOn hmaps).pow 2
    have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    intro s hs
    rw [Metric.continuousWithinAt_iff]
    intro η hη
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF_c
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δu, hδu, hbound⟩ := huc (η / (4 * Real.pi)) (by positivity)
    refine ⟨δu, hδu, fun s' hs' hdist => ?_⟩
    rw [Real.dist_eq]
    have hi1 : IntervalIntegrable (fun θ => w (z₀ + (s' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
        volume 0 (2 * Real.pi) :=
      (hF_c.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ => ⟨hs', hθ⟩)).intervalIntegrable_of_Icc h2pi_nn
    have hi2 : IntervalIntegrable (fun θ => w (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
        volume 0 (2 * Real.pi) :=
      (hF_c.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ => ⟨hs, hθ⟩)).intervalIntegrable_of_Icc h2pi_nn
    unfold circleMeanSq
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have hle1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi_nn (f := fun θ =>
      w (z₀ + (s' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 -
      w (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        |w (z₀ + (s' : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 -
         w (z₀ + (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2| ≤ η / (4 * Real.pi) := fun θ hθ =>
      (hbound (s', θ) ⟨hs', hθ⟩ (s, θ) ⟨hs, hθ⟩ (by simpa [Prod.dist_eq] using hdist)).le
    have hmono := intervalIntegral.integral_mono_on h2pi_nn (hi1.sub hi2).abs (intervalIntegrable_const (μ := volume)) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hmul : 2 * Real.pi * (η / (4 * Real.pi)) = η / 2 := by field_simp [Real.pi_pos.ne']; ring
    linarith
  have hi_0_32 : IntervalIntegrable (fun s => s * circleMeanSq w z₀ s) volume 0 (3 * r / 2) :=
    ((continuousOn_id.mul hcm_cont).mono (show Set.Icc 0 (3 * r / 2) ⊆ Set.Icc 0 (2 * r) from fun s hs => ⟨hs.1, hs.2.trans (by linarith)⟩)).intervalIntegrable_of_Icc (by linarith)
  have hi_32_2 : IntervalIntegrable (fun s => s * circleMeanSq w z₀ s) volume (3 * r / 2) (2 * r) :=
    ((continuousOn_id.mul hcm_cont).mono (show Set.Icc (3 * r / 2) (2 * r) ⊆ Set.Icc 0 (2 * r) from fun s hs => ⟨(by linarith : (0 : ℝ) ≤ 3 * r / 2).trans hs.1, hs.2⟩)).intervalIntegrable_of_Icc (by linarith)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi_0_32 hi_32_2
  have hnn_0_32 : 0 ≤ ∫ s in (0 : ℝ)..(3 * r / 2), s * circleMeanSq w z₀ s :=
    intervalIntegral.integral_nonneg (by linarith) (fun s hs =>
      mul_nonneg hs.1 (intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)))
  have hmono_int := intervalIntegral.integral_mono_on (by linarith : 3 * r / 2 ≤ 2 * r)
    ((by fun_prop : Continuous (fun s : ℝ => s * ((2 / 3 : ℝ) * dirichletEnergy w z₀ r))).intervalIntegrable (3 * r / 2) (2 * r)) hi_32_2
    (fun s hs => mul_le_mul_of_nonneg_left (hstep1 s hs) (by linarith [hs.1]))
  rw [intervalIntegral.integral_mul_const] at hmono_int
  have hint_s : (∫ s in (3 * r / 2)..(2 * r), s) = 7 / 8 * r ^ 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => s ^ 2 / 2) (f' := fun s => s)
      (fun s _ => by have h := (hasDerivAt_pow 2 s).div_const 2; convert h using 1; ring)
      (continuous_id.intervalIntegrable (3 * r / 2) (2 * r))
    rw [hftc]; ring
  rw [hint_s] at hmono_int
  have htotal : (7 / 12 : ℝ) * r ^ 2 * dirichletEnergy w z₀ r ≤
      ∫ s in (0 : ℝ)..(2 * r), s * circleMeanSq w z₀ s := by
    linarith
  unfold discAvgSq
  have hdenom : 0 < Real.pi * (2 * r) ^ 2 := by positivity
  have hgoal : (7 / 12 : ℝ) * r ^ 2 * dirichletEnergy w z₀ r ≤
      (Real.pi * (2 * r) ^ 2) * ((Real.pi * (2 * r) ^ 2)⁻¹ * ∫ s in (0 : ℝ)..(2 * r), s * circleMeanSq w z₀ s) := by
    rw [mul_inv_cancel_left₀ hdenom.ne']; exact htotal
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hrew : (48 * Real.pi / 7) * ((Real.pi * (2 * r) ^ 2)⁻¹ * ∫ s in (0 : ℝ)..(2 * r), s * circleMeanSq w z₀ s) =
      ((7 / 12 : ℝ) * r ^ 2)⁻¹ * ((Real.pi * (2 * r) ^ 2) *
        ((Real.pi * (2 * r) ^ 2)⁻¹ * ∫ s in (0 : ℝ)..(2 * r), s * circleMeanSq w z₀ s)) := by
    field_simp [hr0.ne', Real.pi_pos.ne']
    ring
  rw [hrew, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  linarith


end DualSmale.Proofs
end
end
