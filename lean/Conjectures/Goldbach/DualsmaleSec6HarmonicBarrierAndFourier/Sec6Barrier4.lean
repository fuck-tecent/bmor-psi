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
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Barrier3c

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
/-- **Full Lemma 6.3 (`lem:blocking`) — Blocking Curve `𝒬` & Annulus Separation:**
    For `ρ > 0` with `2 ρ_in ≤ ρ` and `32 ρ < R₀`, `δ = 1 / 100`, `ε₁` small, combining
    Lemma 6.3(i), Lemma 6.3(ii) (on `F_s` and its Schwarz reflection `s ↦ star (F_s (star s))`),
    and `blocking_loop_wind_zero_eq_one` + `annulus_no_connected_crossing_of_wind_ne_zero` produces
    a closed piecewise-`C¹` blocking curve `𝒬` in `{ρ < ‖s‖ < 8 ρ}` winding once around `0` such that
    **NO connected set `K ⊆ {s ∈ B(0, R₀) | 0 < -log ‖F_s s‖ ∧ s ∉ posPhaseBasin F_s ρ_in R₀ δ}`
    meets both `{‖s‖ ≤ ρ}` and `{8 ρ ≤ ‖s‖}`!** -/
theorem lemma_6_3_blocking_curve
    {ρ ρ_in R₀ δ ε₁ C_b : ℝ}
    (hρ_in : 0 < ρ_in) (hρ_lo : 2 * ρ_in ≤ ρ) (h32ρ : 32 * ρ < R₀)
    (hδ : δ = 1 / 100) (hε₁0 : 0 < ε₁) (hε₁_le : ε₁ ≤ δ / 100) (hCb : 0 < C_b)
    (hε_small : ((1 + 5 * (C_b + 1)) + 3 * (C_b + 1) * Real.log (7200 * Real.exp 1 / δ)) * ε₁ <
      Real.sin δ / 2)
    {zMap : ℂ → ℂ} (F_poly : ℂ[X]) (hF_ne : F_poly ≠ 0)
    (hzMap_diff : DifferentiableOn ℂ zMap (Metric.ball 0 R₀))
    (hzMap_inj : InjOn zMap (Metric.ball 0 R₀))
    (hzMap_dne : ∀ s ∈ Metric.ball (0 : ℂ) R₀, deriv zMap s ≠ 0)
    (hL_upper : ∀ s ∈ Metric.ball (0 : ℂ) (32 * ρ), F_poly.eval (zMap s) ≠ 0 →
      Real.log ‖F_poly.eval (zMap s)‖ + s.re ≤ ε₁ * ρ)
    (hF_p_ne : F_poly.eval (zMap ((4 * ρ : ℝ) : ℂ)) ≠ 0)
    (hL_p : -(C_b * ε₁ * ρ) ≤ Real.log ‖F_poly.eval (zMap ((4 * ρ : ℝ) : ℂ))‖ + ((4 * ρ : ℝ) : ℂ).re)
    (hSig_Fne : ∀ s ∈ rightSector ρ_in R₀ δ, F_poly.eval (zMap s) ≠ 0)
    (hSig_gpos : ∀ s ∈ rightSector ρ_in R₀ δ, ‖F_poly.eval (zMap s)‖ < 1)
    (hray_Fne : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 → ∀ t ∈ Set.Icc ρ (8 * ρ),
      F_poly.eval (zMap ((t : ℂ) * Complex.exp (((sgn * (Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I))) ≠ 0)
    (hray_w' : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 → ∀ t ∈ Set.Icc ρ (8 * ρ),
      let s := (t : ℂ) * Complex.exp (((sgn * (Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I);
      ‖(-deriv (fun w => F_poly.eval (zMap w)) s / F_poly.eval (zMap s)) - 1‖ ≤ δ / 100)
    (hstart_g : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 → ∀ t ∈ Set.Icc (3 * ρ) (5 * ρ),
      let s := (t : ℂ) * Complex.exp (((sgn * (Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I);
      -Real.log ‖F_poly.eval (zMap s)‖ ≤ 51 / 10 * δ * ρ) :
    let F_s : ℂ → ℂ := fun s => F_poly.eval (zMap s)
    (∀ (K : Set ℂ), IsPreconnected K →
      K ⊆ {s ∈ Metric.ball (0 : ℂ) R₀ | F_s s ≠ 0 ∧ ‖F_s s‖ < 1 ∧ s ∉ posPhaseBasin F_s ρ_in R₀ δ} →
      ∀ z_in ∈ K, ∀ z_out ∈ K, ‖z_in‖ ≤ ρ → 8 * ρ ≤ ‖z_out‖ → False) ∧
    (∃ (p₀ : ℂ) (Q : List SmoothSeg),
      IsSmoothChain p₀ p₀ Q ∧ chainWind Q 0 = 1 ∧
      (∀ z ∈ chainTrace Q, ρ < ‖z‖ ∧ ‖z‖ < 8 * ρ) ∧
      (∀ z ∈ chainTrace Q, F_s z ≠ 0 → ‖F_s z‖ < 1 → z ∉ rightSector ρ_in R₀ δ →
        ∃ (t_e T' : ℝ) (γ' : ℝ → ℂ), 0 < t_e ∧ t_e < T' ∧ IsAscLift F_s R₀ z T' γ' ∧
          γ' t_e ∈ rightSector ρ_in R₀ δ ∧ 2 * ρ ≤ |(γ' t_e).im| ∧ ‖γ' t_e‖ ≤ 6 * ρ)) := by
  intro F_s
  have hρ : 0 < ρ := by linarith
  have hδ0 : 0 < δ := by rw [hδ]; norm_num
  have hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀) := fun s hs =>
    ((F_poly.differentiableAt).comp s (hzMap_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hs))).differentiableWithinAt
  have hcrits_fin : {z ∈ Metric.ball (0 : ℂ) R₀ | deriv F_s z = 0}.Finite := by
    have hsub : {z ∈ Metric.ball (0 : ℂ) R₀ | deriv F_s z = 0} ⊆
        Metric.ball (0 : ℂ) R₀ ∩ zMap ⁻¹' (F_poly.derivative.roots.toFinset : Set ℂ) := by
      intro z ⟨hz, hd0⟩
      refine ⟨hz, ?_⟩
      have hch : deriv F_s z = F_poly.derivative.eval (zMap z) * deriv zMap z :=
        ((F_poly.hasDerivAt (zMap z)).comp z (hzMap_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt).deriv
      rw [hch] at hd0
      have hP'0 : F_poly.derivative.eval (zMap z) = 0 := (mul_eq_zero.mp hd0).resolve_right (hzMap_dne z hz)
      have hP'_ne : F_poly.derivative ≠ 0 := by
        intro h0
        have h1 := hray_w' 1 (Or.inl rfl) (4 * ρ) ⟨by linarith, by linarith⟩
        set s4 := ((4 * ρ : ℝ) : ℂ) * Complex.exp (((1 * (Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I)
        have hs4 : s4 ∈ Metric.ball (0 : ℂ) R₀ := by
          rw [Metric.mem_ball, dist_zero_right]; dsimp [s4]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp_ofReal_mul_I, mul_one]; linarith
        have hds4 : deriv F_s s4 = 0 := by
          have hch4 : deriv F_s s4 = F_poly.derivative.eval (zMap s4) * deriv zMap s4 :=
            ((F_poly.hasDerivAt (zMap s4)).comp s4 (hzMap_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hs4)).hasDerivAt).deriv
          rw [hch4, h0, Polynomial.eval_zero, zero_mul]
        dsimp only at h1; dsimp [F_s] at hds4; rw [hds4, neg_zero, zero_div, zero_sub, norm_neg, norm_one, hδ] at h1; norm_num at h1
      simpa [Polynomial.mem_roots hP'_ne] using hP'0
    exact bar_finite_subset_of_injOn F_poly.derivative.roots.toFinset.finite_toSet hzMap_inj
      (fun z hz => (hsub hz).1) (fun z hz => (hsub hz).2)
  -- (i) Good circle `r ∈ (ρ, 8 ρ)` and rays `δ_p, δ_m ∈ (δ, 2 δ)`!
  obtain ⟨r, δ_p, δ_m, hr_Ioo, hδp_Ioo, hδm_Ioo, harc_gt1, hrayp_gt1, hraym_gt1⟩ :=
    lemma_6_3_i_cartan_good_circle_and_rays hρ hδ0 (by rw [hδ]; norm_num) hε₁0 hCb hε_small F_poly hF_ne
      (hzMap_diff.mono (Metric.ball_subset_ball h32ρ.le))
      (hzMap_inj.mono (Metric.ball_subset_ball h32ρ.le))
      (fun s hs => hzMap_dne s (Metric.ball_subset_ball h32ρ.le hs))
      hL_upper hF_p_ne hL_p
  -- (ii+) Upper descending trajectory `segP` via `lemma_6_3_ii_descending_trajectory_exists`:
  obtain ⟨t_p, r_p, segP, htp_Ioo, hrp_Ioo, hsegP_a, hsegP_b, hsegP_start, hsegP_stop, hsegP_W, hsegP_all⟩ :=
    lemma_6_3_ii_descending_trajectory_exists hρ (by linarith) hδ hδp_Ioo.1 hδp_Ioo.2 hε₁0 hε₁_le
      hF_diff hcrits_fin
      (fun s hs hne => hL_upper s (by rw [Metric.mem_ball, dist_zero_right]; linarith [hs.2.1]) hne)
      (fun t ht => by simpa [one_mul] using hray_Fne 1 (Or.inl rfl) t ht)
      (fun t ht => by simpa [one_mul] using hray_w' 1 (Or.inl rfl) t ht)
      (fun t ht => by simpa [one_mul] using hstart_g 1 (Or.inl rfl) t ht)
  -- (ii-) Lower descending trajectory via Schwarz reflection `F_conj(s) := star (F_s (star s))`!
  let F_conj : ℂ → ℂ := fun s => star (F_s (star s))
  have hF_conj_hasDeriv : ∀ s ∈ Metric.ball (0 : ℂ) R₀, HasDerivAt F_conj (star (deriv F_s (star s))) s := by
    intro s hs
    have hss : star s ∈ Metric.ball (0 : ℂ) R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hs
    have hd := (hF_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hss)).hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope]
    have h1 := hasDerivAt_iff_tendsto_slope.mp hd
    have hst : Tendsto (star : ℂ → ℂ) (𝓝[≠] s) (𝓝[≠] (star s)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨(Complex.continuous_conj.continuousAt.tendsto).mono_left nhdsWithin_le_nhds,
        Filter.eventually_of_mem self_mem_nhdsWithin (fun z hz h => hz (by simpa [star_star] using congrArg star h))⟩
    refine ((Complex.continuous_conj.continuousAt.tendsto).comp (h1.comp hst)).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin (fun z _ => by
        simp only [Function.comp_apply, slope_def_field, F_conj, Complex.star_def, map_div₀, map_sub]
        simp only [← Complex.star_def, star_star]))
  have hF_conj_diff : DifferentiableOn ℂ F_conj (Metric.ball 0 R₀) := fun s hs =>
    (hF_conj_hasDeriv s hs).differentiableAt.differentiableWithinAt
  have hF_conj_deriv : ∀ s ∈ Metric.ball (0 : ℂ) R₀, deriv F_conj s = star (deriv F_s (star s)) := fun s hs =>
    (hF_conj_hasDeriv s hs).deriv
  have hstar_ray : ∀ (r α : ℝ), (starRingEnd ℂ) ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) =
      (r : ℂ) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) := fun r α => by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 2; push_cast; ring
  have hcrits_conj : {z ∈ Metric.ball (0 : ℂ) R₀ | deriv F_conj z = 0}.Finite := by
    have hsub : {z ∈ Metric.ball (0 : ℂ) R₀ | deriv F_conj z = 0} ⊆
        (star : ℂ → ℂ) '' {z ∈ Metric.ball (0 : ℂ) R₀ | deriv F_s z = 0} := by
      intro z ⟨hz, hd0⟩
      rw [hF_conj_deriv z hz, star_eq_zero] at hd0
      exact ⟨star z, ⟨by simpa [Metric.mem_ball, dist_zero_right] using hz, hd0⟩, star_star z⟩
    exact (hcrits_fin.image _).subset hsub
  obtain ⟨t_m, r_m, segM_conj, htm_Ioo, hrm_Ioo, hsegM_a, hsegM_b, hsegM_start, hsegM_stop, hsegM_W, hsegM_all⟩ :=
    lemma_6_3_ii_descending_trajectory_exists hρ (by linarith) hδ hδm_Ioo.1 hδm_Ioo.2 hε₁0 hε₁_le
      hF_conj_diff hcrits_conj
      (fun s hs hne => by
        have hne' : F_s (star s) ≠ 0 := fun h0 => hne (by show star (F_s (star s)) = 0; rw [h0, star_zero])
        have hn' : ‖F_conj s‖ = ‖F_s (star s)‖ := norm_star _
        have hre' : s.re = (star s).re := by rw [Complex.star_def, Complex.conj_re]
        rw [hn', hre']
        exact hL_upper (star s) (by rw [Metric.mem_ball, dist_zero_right, norm_star]; linarith [hs.2.1]) hne')
      (fun t ht => by
        have hstar : star ((t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)) =
            (t : ℂ) * Complex.exp ((((-1 : ℝ) * (Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.star_def, hstar_ray]; congr 3; ring
        show star (F_s (star _)) ≠ 0
        rw [star_ne_zero, hstar]; exact hray_Fne (-1) (Or.inr rfl) t ht)
      (fun t ht => by
        set s_p := (t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)
        have hsp_ball : s_p ∈ Metric.ball (0 : ℂ) R₀ := by
          rw [Metric.mem_ball, dist_zero_right]; dsimp [s_p]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]), Complex.norm_exp_ofReal_mul_I, mul_one]; linarith [ht.2]
        have hstar : star s_p = (t : ℂ) * Complex.exp ((((-1 : ℝ) * (Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.star_def]; dsimp [s_p]; rw [hstar_ray]; congr 3; ring
        rw [hF_conj_deriv s_p hsp_ball]
        have hrew : -star (deriv F_s (star s_p)) / F_conj s_p - 1 = star (-deriv F_s (star s_p) / F_s (star s_p) - 1) := by
          dsimp [F_conj]; simp only [Complex.star_def, map_sub, map_div₀, map_neg, map_one]
        rw [hrew, norm_star, hstar]; exact hray_w' (-1) (Or.inr rfl) t ht)
      (fun t ht => by
        have hstar : star ((t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)) =
            (t : ℂ) * Complex.exp ((((-1 : ℝ) * (Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.star_def, hstar_ray]; congr 3; ring
        show -Real.log ‖star (F_s (star _))‖ ≤ _
        rw [norm_star, hstar]; exact hstart_g (-1) (Or.inr rfl) t ht)
  -- Reverse and conjugate `segM_conj` into `segM : SmoothSeg` from `r_m e^{-i(π/2 + δ_m)}` to `t_m e^{-i(π/2 - δ)}` in `{Im < 0}`!
  let segM : SmoothSeg := {
    a := 0, b := segM_conj.b, hab := hsegM_b.le,
    γ := fun τ => star (segM_conj.γ (segM_conj.b - τ)),
    γ' := fun τ => -star (segM_conj.γ' (segM_conj.b - τ)),
    hcont := Complex.continuous_conj.continuousOn.comp
      (segM_conj.hcont.comp (continuous_const.sub continuous_id).continuousOn (fun τ hτ => by rw [hsegM_a]; exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩))
      (fun _ _ => Set.mem_univ _),
    hderiv := fun τ hτ => by
      have h1 := segM_conj.hderiv (segM_conj.b - τ) (by rw [hsegM_a]; exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
      have h2 : HasDerivAt (fun u : ℝ => segM_conj.γ (segM_conj.b - u)) (-segM_conj.γ' (segM_conj.b - τ)) τ := by
        have hsub : HasDerivAt (fun u : ℝ => segM_conj.b - u) (-1) τ := by simpa using (hasDerivAt_id τ).const_sub segM_conj.b
        simpa [Function.comp_def] using h1.scomp τ hsub
      have h3 := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt τ h2
      exact (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))).congr_deriv
        (by simp [Complex.conjCLE_apply, Complex.star_def]),
    hcont' := by
      refine ContinuousOn.neg (Complex.continuous_conj.continuousOn.comp
        (segM_conj.hcont'.comp (continuous_const.sub continuous_id).continuousOn (fun τ hτ => ?_))
        (fun _ _ => Set.mem_univ _))
      rw [hsegM_a]; exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ }
  -- Build right-sector connecting segment `segR` in `Σ ∩ {ρ < ‖s‖ < 8 ρ}` from `t_m e^{-i(π/2 - δ)}` to `t_p e^{i(π/2 - δ)}`!
  -- Parametrize `θ ∈ [-(π/2 - δ), π/2 - δ]` with linear radius `r(θ) = t_m + (θ + (π/2 - δ)) / (π - 2 δ) * (t_p - t_m) ∈ (3 ρ, 5 ρ)`!
  let α_R : ℝ := Real.pi / 2 - δ
  have hαR_pos : 0 < α_R := by dsimp [α_R]; rw [hδ]; linarith [Real.pi_gt_three]
  let r_lin : ℝ → ℝ := fun θ => t_m + (θ + α_R) / (2 * α_R) * (t_p - t_m)
  let segR : SmoothSeg := {
    a := -α_R, b := α_R, hab := by linarith,
    γ := fun θ => (r_lin θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I),
    γ' := fun θ => (((t_p - t_m) / (2 * α_R) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
      (r_lin θ : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I),
    hcont := ((Complex.continuous_ofReal.comp (by fun_prop)).mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).continuousOn,
    hderiv := fun θ _ => by
      have hr_d : HasDerivAt r_lin ((t_p - t_m) / (2 * α_R)) θ := by
        dsimp [r_lin]
        have h1 : HasDerivAt (fun x : ℝ => (x + α_R) / (2 * α_R)) (1 / (2 * α_R)) θ :=
          ((hasDerivAt_id θ).add_const α_R).div_const (2 * α_R)
        simpa [one_div_mul_eq_div] using (h1.mul_const (t_p - t_m)).const_add t_m |>.congr_deriv (by ring)
      have he_d : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
          (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) θ := by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I θ := by
          simpa using (hasDerivAt_id θ).ofReal_comp.mul_const Complex.I
        have h2 := (Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).comp θ h1
        exact (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))).congr_deriv (by ring)
      convert (hr_d.ofReal_comp).mul he_d using 1; ring,
    hcont' := (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).add
      (((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const).mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))) |>.continuousOn }
  -- Apply `blocking_loop_wind_zero_eq_one`!
  have hsegR_re : ∀ θ ∈ Set.Icc (-α_R) α_R, 0 < (segR.γ θ).re := fun θ hθ => by
    dsimp [segR]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero]
    have hfrac : (θ + α_R) / (2 * α_R) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hθ.1]) (by positivity), (div_le_one (by positivity)).mpr (by linarith [hθ.2])⟩
    have hr_pos : 0 < r_lin θ := by
      dsimp [r_lin]; nlinarith [hfrac.1, hfrac.2, htm_Ioo.1, htp_Ioo.1]
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by dsimp [α_R] at hθ; linarith [hθ.1], by dsimp [α_R] at hθ; linarith [hθ.2]⟩
    exact mul_pos hr_pos hcos_pos
  have hsegM_st : segM.start = (r_m : ℂ) * Complex.exp (((-(Real.pi / 2 + δ_m) : ℝ) : ℂ) * Complex.I) := by
    dsimp [segM, SmoothSeg.start]; rw [sub_zero, ← SmoothSeg.stop, hsegM_stop, hstar_ray]
  have hsegM_sp : segM.stop = (t_m : ℂ) * Complex.exp (((-(Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I) := by
    dsimp [segM, SmoothSeg.stop]; rw [sub_self, ← hsegM_a, ← SmoothSeg.start, hsegM_start, hstar_ray]
  have hsegM_im : ∀ τ ∈ Set.Icc segM.a segM.b, (segM.γ τ).im < 0 := fun τ hτ => by
    dsimp [segM] at hτ ⊢
    have h1 := (hsegM_all (segM_conj.b - τ) (by rw [hsegM_a]; exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)).1
    linarith
  have hconv_Ioo : ∀ {a b x y t : ℝ}, a < x → x < b → a < y → y < b → 0 ≤ t → t ≤ 1 →
      a < (1 - t) * x + t * y ∧ (1 - t) * x + t * y < b := by
    intro a b x y t hax hxb hay hyb ht0 ht1
    constructor
    · rcases eq_or_lt_of_le ht0 with rfl | h
      · linarith
      · nlinarith
    · rcases eq_or_lt_of_le ht0 with rfl | h
      · linarith
      · nlinarith
  have hfrac1 : (α_R + α_R) / (2 * α_R) = 1 := by
    rw [← two_mul, div_self (mul_ne_zero two_ne_zero hαR_pos.ne')]
  have hwind := blocking_loop_wind_zero_eq_one
    (lt_trans hρ hr_Ioo.1) (by linarith [htp_Ioo.1]) (by linarith [htm_Ioo.1]) (lt_trans hρ hrp_Ioo.1) (lt_trans hρ hrm_Ioo.1)
    hδ0 (by rw [hδ]; linarith [Real.pi_gt_three]) hδp_Ioo.1 hδp_Ioo.2 hδm_Ioo.1 hδm_Ioo.2
    segR (by simp [segR, SmoothSeg.start, r_lin, α_R])
      (by dsimp [segR, SmoothSeg.stop, r_lin]; rw [hfrac1]; simp [α_R])
      hsegR_re segP hsegP_start hsegP_stop (fun τ hτ => (hsegP_all τ hτ).1)
      segM hsegM_st hsegM_sp hsegM_im
  set Q := [segR, segP, radialSeg r_p r (Real.pi / 2 + δ_p),
    arcSeg r (Real.pi / 2 + δ_p) (3 * Real.pi / 2 - δ_m) (by rw [hδ] at hδp_Ioo hδm_Ioo; linarith [hδp_Ioo.2, hδm_Ioo.2, Real.pi_gt_three]),
    radialSeg r r_m (3 * Real.pi / 2 - δ_m), segM]
  -- Verify `chainTrace Q ⊆ {ρ < ‖s‖ < 8 ρ}` AND `K ⊆ (chainTrace Q)ᶜ`!
  have hQ_ann : ∀ z ∈ chainTrace Q, ρ < ‖z‖ ∧ ‖z‖ < 8 * ρ := by
    intro z hz
    simp only [Q, chainTrace, Set.mem_union, Set.mem_empty_iff_false, or_false] at hz
    rcases hz with ⟨θ, hθ, rfl⟩ | ⟨τ, hτ, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨θ, hθ, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨τ, hτ, rfl⟩
    · dsimp [segR]; rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hfrac : (θ + α_R) / (2 * α_R) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hθ.1]) (by positivity), (div_le_one (by positivity)).mpr (by linarith [hθ.2])⟩
      have hr_eq : r_lin θ = (1 - (θ + α_R) / (2 * α_R)) * t_m + ((θ + α_R) / (2 * α_R)) * t_p := by dsimp [r_lin]; ring
      obtain ⟨hlo, hhi⟩ := hconv_Ioo htm_Ioo.1 htm_Ioo.2 htp_Ioo.1 htp_Ioo.2 hfrac.1 hfrac.2
      rw [← hr_eq] at hlo hhi
      rw [Real.norm_of_nonneg (by linarith)]; exact ⟨by linarith, by linarith⟩
    · have h1 := hsegP_all τ hτ; exact ⟨h1.2.1, h1.2.2.1⟩
    · dsimp [radialSeg]; rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
      obtain ⟨hlo, hhi⟩ := hconv_Ioo hrp_Ioo.1 hrp_Ioo.2 hr_Ioo.1 hr_Ioo.2 ht.1 ht.2
      rw [Real.norm_of_nonneg (by linarith)]; exact ⟨hlo, hhi⟩
    · dsimp [arcSeg]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (lt_trans hρ hr_Ioo.1).le,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr_Ioo
    · dsimp [radialSeg]; rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
      obtain ⟨hlo, hhi⟩ := hconv_Ioo hr_Ioo.1 hr_Ioo.2 hrm_Ioo.1 hrm_Ioo.2 ht.1 ht.2
      rw [Real.norm_of_nonneg (by linarith)]; exact ⟨hlo, hhi⟩
    · dsimp [segM] at hτ ⊢; rw [Complex.norm_conj]
      have h1 := hsegM_all (segM_conj.b - τ) (by rw [hsegM_a]; exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
      exact ⟨h1.2.1, h1.2.2.1⟩
  -- Every `z ∈ chainTrace Q` with `F_s z ≠ 0`, `‖F_s z‖ < 1`, and `z ∉ rightSector ρ_in R₀ δ` ascends into `Σ`
  -- at a point `s_e` with `2 * ρ ≤ |s_e.im|` and `‖s_e‖ ≤ 6 * ρ` (in particular `z ∈ posPhaseBasin`)!
  have hQ_entry : ∀ z ∈ chainTrace Q, F_s z ≠ 0 → ‖F_s z‖ < 1 → z ∉ rightSector ρ_in R₀ δ →
      ∃ (t_e T' : ℝ) (γ' : ℝ → ℂ), 0 < t_e ∧ t_e < T' ∧ IsAscLift F_s R₀ z T' γ' ∧
        γ' t_e ∈ rightSector ρ_in R₀ δ ∧ 2 * ρ ≤ |(γ' t_e).im| ∧ ‖γ' t_e‖ ≤ 6 * ρ := by
    intro z hzQ hz_Fne hz_lt1 hz_notSig
    have hz_ball : z ∈ Metric.ball (0 : ℂ) R₀ := by rw [Metric.mem_ball, dist_zero_right]; linarith [(hQ_ann z hzQ).2]
    simp only [Q, chainTrace, Set.mem_union, Set.mem_empty_iff_false, or_false] at hzQ
    rcases hzQ with ⟨θ, hθ, rfl⟩ | ⟨τ, hτ, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨θ, hθ, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨τ, hτ, rfl⟩
    · -- On `segR`: interior points lie in `Σ` (contradicting `hz_notΣ`), so `θ = ±α_R` (`‖z‖ = t_p` or `t_m ∈ (3 ρ, 5 ρ)`, `|z.im| ≥ 2.9 ρ`)!
      have hfrac : (θ + α_R) / (2 * α_R) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hθ.1]) (by positivity), (div_le_one (by positivity)).mpr (by linarith [hθ.2])⟩
      have hr_eq : r_lin θ = (1 - (θ + α_R) / (2 * α_R)) * t_m + ((θ + α_R) / (2 * α_R)) * t_p := by dsimp [r_lin]; ring
      obtain ⟨hlo, hhi⟩ := hconv_Ioo htm_Ioo.1 htm_Ioo.2 htp_Ioo.1 htp_Ioo.2 hfrac.1 hfrac.2
      rw [← hr_eq] at hlo hhi
      have hbd : θ = -α_R ∨ θ = α_R := by
        by_contra hnot; push_neg at hnot
        have hθ_Ioo : θ ∈ Set.Ioo (-α_R) α_R := ⟨lt_of_le_of_ne hθ.1 (Ne.symm hnot.1), lt_of_le_of_ne hθ.2 hnot.2⟩
        have hcos_gt : Real.sin δ < Real.cos θ := by
          by_cases h0 : 0 ≤ θ
          · have h1 := Real.strictAntiOn_cos ⟨h0, by dsimp [α_R] at hθ_Ioo; linarith [hθ_Ioo.2, hδ0, Real.pi_pos]⟩
              ⟨hαR_pos.le, by dsimp [α_R]; linarith [hδ0, Real.pi_pos]⟩ hθ_Ioo.2
            rwa [Real.cos_pi_div_two_sub] at h1
          · rw [← Real.cos_neg]
            have h1 := Real.strictAntiOn_cos (a := -θ) (b := α_R)
              ⟨by linarith, by dsimp [α_R] at hθ_Ioo; linarith [hθ_Ioo.1, hδ0, Real.pi_pos]⟩
              ⟨hαR_pos.le, by dsimp [α_R]; linarith [hδ0, Real.pi_pos]⟩ (by linarith [hθ_Ioo.1])
            rwa [Real.cos_pi_div_two_sub] at h1
        have hn : ‖segR.γ θ‖ = r_lin θ := by
          dsimp [segR]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I, mul_one]
        refine hz_notSig ⟨by rw [hn]; linarith, by rw [hn]; linarith, ?_⟩
        rw [hn]; dsimp [segR]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact mul_lt_mul_of_pos_left hcos_gt (by linarith)
      have hsgn : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ segR.γ θ = (r_lin θ : ℂ) * Complex.exp (((sgn * α_R : ℝ) : ℂ) * Complex.I) := by
        rcases hbd with rfl | rfl
        · exact ⟨-1, Or.inr rfl, by simp [segR]⟩
        · exact ⟨1, Or.inl rfl, by simp [segR]⟩
      rcases hsgn with ⟨sgn, hsgn_or, hγ_eq⟩
      have hw' := hray_w' sgn hsgn_or (r_lin θ) ⟨by linarith, by linarith⟩
      dsimp only at hw'
      rw [← hγ_eq] at hw'
      have hd_ne : deriv F_s (segR.γ θ) ≠ 0 := by
        intro hd0; dsimp [F_s] at hd0; rw [hd0, neg_zero, zero_div, zero_sub, norm_neg, norm_one, hδ] at hw'; norm_num at hw'
      obtain ⟨ε, Φ, hε, hΦ_d, hΦ_0, hΦ_prop, _⟩ := ascLift_local_holomorphic hF_diff hz_ball hz_Fne hd_ne
      have hΦ'_close : ‖(-F_s (segR.γ θ) / deriv F_s (segR.γ θ)) - 1‖ ≤ δ / 50 := by
        have hw'_ge : (1 / 2 : ℝ) ≤ ‖-deriv F_s (segR.γ θ) / F_s (segR.γ θ)‖ := by
          have h1 := norm_sub_norm_le (1 : ℂ) (-deriv F_s (segR.γ θ) / F_s (segR.γ θ))
          rw [norm_sub_rev, norm_one] at h1; rw [hδ] at hw'; linarith
        have heq : (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)) - 1 = (1 - (-deriv F_s (segR.γ θ) / F_s (segR.γ θ))) / (-deriv F_s (segR.γ θ) / F_s (segR.γ θ)) := by
          field_simp [hz_Fne, hd_ne]; ring
        rw [heq, norm_div, norm_sub_rev]
        exact (div_le_div_of_nonneg_right hw' (by positivity)).trans (by rw [div_le_iff₀ (by positivity)]; nlinarith [hδ0, hw'_ge])
      have hz_norm : ‖segR.γ θ‖ = r_lin θ := by
        rw [hγ_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I, mul_one]
      have hz_re : (segR.γ θ).re = r_lin θ * Real.sin δ := by
        rw [hγ_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_re, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, sub_zero, add_zero]
        rcases hsgn_or with rfl | rfl
        · rw [one_mul]; dsimp [α_R]; rw [Real.cos_pi_div_two_sub]
        · rw [show (-1 : ℝ) * α_R = -(Real.pi / 2 - δ) by dsimp [α_R]; ring, Real.cos_neg, Real.cos_pi_div_two_sub]
      have hz_im : |(segR.γ θ).im| = r_lin θ * Real.cos δ := by
        rw [hγ_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_im, Complex.mul_re, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, add_zero, zero_add, mul_one]
        have hcos_nn : 0 ≤ Real.cos δ := by have := Real.one_sub_sq_div_two_le_cos (x := δ); rw [hδ] at this ⊢; norm_num at this; linarith
        rcases hsgn_or with rfl | rfl
        · rw [one_mul]; dsimp [α_R]; rw [Real.sin_pi_div_two_sub, abs_of_nonneg (mul_nonneg (by linarith) hcos_nn)]
        · rw [show (-1 : ℝ) * α_R = -(Real.pi / 2 - δ) by dsimp [α_R]; ring, Real.sin_neg, Real.sin_pi_div_two_sub,
            mul_neg, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) hcos_nn)]
      have hcos_ge : (99 / 100 : ℝ) ≤ Real.cos δ := by have := Real.one_sub_sq_div_two_le_cos (x := δ); rw [hδ] at this ⊢; norm_num at this; linarith
      have hpos_t : ∃ t ∈ Set.Ioo 0 ε, Φ (t : ℂ) ∈ rightSector ρ_in R₀ δ ∧ 2 * ρ ≤ |(Φ (t : ℂ)).im| ∧ ‖Φ (t : ℂ)‖ ≤ 6 * ρ := by
        have hΦ_d0 : HasDerivAt (fun τ : ℝ => Φ (τ : ℂ)) (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)) 0 := by
          have h1 := (hΦ_prop 0 (Metric.mem_ball_self hε)).2.2.2; rw [hΦ_0] at h1
          have h1' : HasDerivAt Φ (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)) (((0 : ℝ) : ℂ)) := by rw [Complex.ofReal_zero]; exact h1
          have hof : HasDerivAt (fun τ : ℝ => (τ : ℂ)) 1 (0 : ℝ) := by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
          simpa [Function.comp_def] using (h1'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hof
        have hφ_d0 : HasDerivAt (fun τ : ℝ => (Φ (τ : ℂ)).re - ‖Φ (τ : ℂ)‖ * Real.sin δ)
            ((-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re -
              (((segR.γ θ).re / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re +
               ((segR.γ θ).im / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).im) * Real.sin δ) 0 := by
          have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hΦ_d0
          have him_d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hΦ_d0
          have hsq_d : HasDerivAt (fun τ : ℝ => (Φ (τ : ℂ)).re ^ 2 + (Φ (τ : ℂ)).im ^ 2)
              (2 * (segR.γ θ).re * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re +
               2 * (segR.γ θ).im * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).im) 0 :=
            ((hre_d.fun_pow 2).fun_add (him_d.fun_pow 2)).congr_deriv (by
              simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofReal_zero, hΦ_0]; ring)
          have hpos0 : (segR.γ θ).re ^ 2 + (segR.γ θ).im ^ 2 ≠ 0 := by
            rw [show (segR.γ θ).re ^ 2 + (segR.γ θ).im ^ 2 = ‖segR.γ θ‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring, hz_norm]
            exact pow_ne_zero 2 (by linarith)
          have hnorm_d : HasDerivAt (fun τ : ℝ => ‖Φ (τ : ℂ)‖)
              (((segR.γ θ).re / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re +
               ((segR.γ θ).im / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).im) 0 := by
            have hrew : (fun τ : ℝ => ‖Φ (τ : ℂ)‖) = fun τ : ℝ => Real.sqrt ((Φ (τ : ℂ)).re ^ 2 + (Φ (τ : ℂ)).im ^ 2) := by
              ext τ; rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
            have hpos0' : (Φ ((0 : ℝ) : ℂ)).re ^ 2 + (Φ ((0 : ℝ) : ℂ)).im ^ 2 ≠ 0 := by rw [Complex.ofReal_zero, hΦ_0]; exact hpos0
            have hsqrt_d := HasDerivAt.comp (0 : ℝ) (Real.hasDerivAt_sqrt hpos0') hsq_d
            rw [hrew]; refine hsqrt_d.congr_deriv ?_
            simp only [Complex.ofReal_zero, hΦ_0]
            rw [show (segR.γ θ).re ^ 2 + (segR.γ θ).im ^ 2 = ‖segR.γ θ‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring,
              Real.sqrt_sq (norm_nonneg _)]
            have hn_ne : ‖segR.γ θ‖ ≠ 0 := by rw [hz_norm]; linarith
            field_simp [hn_ne]; all_goals ring
          exact hre_d.fun_sub (hnorm_d.mul_const (Real.sin δ))
        have hderiv_pos : 0 < (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re -
            (((segR.γ θ).re / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re +
             ((segR.γ θ).im / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).im) * Real.sin δ := by
          have hre_ge : 1 - δ / 50 ≤ (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re := by
            have h1 := (Complex.abs_re_le_norm _).trans hΦ'_close; simp only [Complex.sub_re, Complex.one_re] at h1; linarith [(abs_le.mp h1).1]
          have him_le : |(-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).im| ≤ δ / 50 := by
            simpa using (Complex.abs_im_le_norm _).trans hΦ'_close
          have hre_div : |(segR.γ θ).re / ‖segR.γ θ‖| ≤ 1 := by
            rw [abs_div, abs_of_nonneg (norm_nonneg _)]; exact (div_le_one (by rw [hz_norm]; linarith)).mpr (Complex.abs_re_le_norm _)
          have him_div : |(segR.γ θ).im / ‖segR.γ θ‖| ≤ 1 := by
            rw [abs_div, abs_of_nonneg (norm_nonneg _)]; exact (div_le_one (by rw [hz_norm]; linarith)).mpr (Complex.abs_im_le_norm _)
          have hsin_le : |Real.sin δ| ≤ δ := (Real.abs_sin_le_abs).trans (by rw [abs_of_pos hδ0])
          have hre_abs : |(-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re| ≤ 2 := by
            have h1 := (Complex.abs_re_le_norm _).trans hΦ'_close; simp only [Complex.sub_re, Complex.one_re] at h1
            rw [hδ] at h1; rw [abs_le]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
          have hbound2 : |(((segR.γ θ).re / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re +
              ((segR.γ θ).im / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).im) * Real.sin δ| ≤ 3 * δ := by
            rw [abs_mul]
            have hsum_le : |((segR.γ θ).re / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re +
                ((segR.γ θ).im / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).im| ≤ 3 := by
              calc _ ≤ |((segR.γ θ).re / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re| +
                      |((segR.γ θ).im / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).im| := abs_add_le _ _
                _ = |(segR.γ θ).re / ‖segR.γ θ‖| * |(-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re| +
                    |(segR.γ θ).im / ‖segR.γ θ‖| * |(-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).im| := by rw [abs_mul, abs_mul]
                _ ≤ 1 * 2 + 1 * (δ / 50) := add_le_add (mul_le_mul hre_div hre_abs (abs_nonneg _) zero_le_one)
                      (mul_le_mul him_div him_le (abs_nonneg _) zero_le_one)
                _ ≤ 3 := by rw [hδ]; norm_num
            exact (mul_le_mul hsum_le hsin_le (abs_nonneg _) (by norm_num)).trans_eq (by ring)
          rw [hδ] at hre_ge hbound2 ⊢; linarith [(abs_le.mp hbound2).2]
        have hφ0 : (Φ ((0 : ℝ) : ℂ)).re - ‖Φ ((0 : ℝ) : ℂ)‖ * Real.sin δ = 0 := by simp [hΦ_0, hz_norm, hz_re]
        have hev_pos : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ), ‖Φ (τ : ℂ)‖ * Real.sin δ < (Φ (τ : ℂ)).re := by
          filter_upwards [hφ_d0.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hderiv_pos), self_mem_nhdsWithin] with τ hτ hτ0
          simp only [smul_eq_mul, zero_add, hφ0, sub_zero] at hτ
          have h1 := (mul_pos_iff_of_pos_left (inv_pos.mpr (Set.mem_Ioi.mp hτ0))).mp hτ; linarith
        have hΦ_c : ContinuousAt Φ ((0 : ℝ) : ℂ) := by
          simpa using hΦ_d.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε)
        have hc : ContinuousAt (fun τ : ℝ => Φ (τ : ℂ)) 0 := hΦ_c.comp Complex.continuous_ofReal.continuousAt
        have hev_rad : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ), ρ_in < ‖Φ (τ : ℂ)‖ ∧ ‖Φ (τ : ℂ)‖ < 6 * ρ := by
          have hlo : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ), ρ_in < ‖Φ (τ : ℂ)‖ :=
            (hc.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually
              (by rw [Complex.ofReal_zero, hΦ_0, hz_norm]; exact Ioi_mem_nhds (by linarith))
          have hhi : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ), ‖Φ (τ : ℂ)‖ < 6 * ρ := by
            have hmem : Set.Iio (6 * ρ) ∈ 𝓝 ‖Φ ((0 : ℝ) : ℂ)‖ := by
              rw [Complex.ofReal_zero, hΦ_0, hz_norm]; exact Iio_mem_nhds (by linarith)
            exact (hc.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually hmem
          exact hlo.and hhi
        have hev_im : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ), 2 * ρ < |(Φ (τ : ℂ)).im| :=
          ((Complex.continuous_im.continuousAt.comp hc).abs.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (by dsimp only [Function.comp_apply]; rw [Complex.ofReal_zero, hΦ_0, hz_im]; exact Ioi_mem_nhds (by nlinarith))
        obtain ⟨t, ht_Ioo, ht_pos, ht_rad, ht_im⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hε) (hev_pos.and (hev_rad.and hev_im))).exists
        exact ⟨t, ht_Ioo, ⟨ht_rad.1, by linarith [ht_rad.2], ht_pos⟩, ht_im.le, ht_rad.2.le⟩
      obtain ⟨t_end, ht_Ioo, ht_Sig, ht_im, ht_norm⟩ := hpos_t
      have hlift : IsAscLift F_s R₀ (segR.γ θ) ε (fun τ => Φ (τ : ℂ)) := by
        refine ⟨hε, by simp [hΦ_0], hΦ_d.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun τ hτ => by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hτ.1]; exact hτ.2),
          fun τ hτ => let h := hΦ_prop (τ : ℂ) (by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hτ.1]; exact hτ.2); ⟨h.1, h.2.1, h.2.2.1⟩⟩
      exact ⟨t_end, ε, fun τ => Φ (τ : ℂ), ht_Ioo.1, ht_Ioo.2, hlift, ht_Sig, ht_im, ht_norm⟩
    · -- On `segP`: reversing `segP` reaches `segP.start = t_p e^{i(π/2 - δ)}` (`t_p ∈ (3 ρ, 5 ρ)`), then enters `Σ` with `|Im| ≥ 2 ρ` and `‖·‖ ≤ 6 ρ`!
      have hst_Fne : F_s segP.start ≠ 0 := by
        rw [hsegP_start]; simpa [one_mul] using hray_Fne 1 (Or.inl rfl) t_p ⟨by linarith [htp_Ioo.1], by linarith [htp_Ioo.2]⟩
      have hst_dne : deriv F_s segP.start ≠ 0 := (hsegP_all segP.a ⟨le_rfl, segP.hab⟩).2.2.2.2
      have hst_ball : segP.start ∈ Metric.ball (0 : ℂ) R₀ := by
        rw [Metric.mem_ball, dist_zero_right]; change ‖segP.γ segP.a‖ < R₀; linarith [(hsegP_all segP.a ⟨le_rfl, segP.hab⟩).2.2.1]
      obtain ⟨ε, Φ, hε, hΦ_d, hΦ_0, hΦ_prop, _⟩ := ascLift_local_holomorphic hF_diff hst_ball hst_Fne hst_dne
      have hpos_t : ∃ t ∈ Set.Ioo 0 ε, Φ (t : ℂ) ∈ rightSector ρ_in R₀ δ ∧ 2 * ρ ≤ |(Φ (t : ℂ)).im| ∧ ‖Φ (t : ℂ)‖ ≤ 6 * ρ := by
        have hw' := hray_w' 1 (Or.inl rfl) t_p ⟨by linarith [htp_Ioo.1], by linarith [htp_Ioo.2]⟩
        dsimp only at hw'; simp only [one_mul] at hw'; rw [← hsegP_start] at hw'
        have hΦ'_close : ‖(-F_s segP.start / deriv F_s segP.start) - 1‖ ≤ δ / 50 := by
          have hw'_ge : (1 / 2 : ℝ) ≤ ‖-deriv F_s segP.start / F_s segP.start‖ := by
            have h1 := norm_sub_norm_le (1 : ℂ) (-deriv F_s segP.start / F_s segP.start)
            rw [norm_sub_rev, norm_one] at h1; rw [hδ] at hw'; linarith
          have heq : (-F_s segP.start / deriv F_s segP.start) - 1 =
              (1 - (-deriv F_s segP.start / F_s segP.start)) / (-deriv F_s segP.start / F_s segP.start) := by
            field_simp [hst_Fne, hst_dne]; ring
          rw [heq, norm_div, norm_sub_rev]
          exact (div_le_div_of_nonneg_right hw' (by positivity)).trans (by rw [div_le_iff₀ (by positivity)]; nlinarith [hδ0, hw'_ge])
        have hΦ_d0 : HasDerivAt (fun u : ℝ => Φ (u : ℂ)) (-F_s segP.start / deriv F_s segP.start) 0 := by
          have h1 := (hΦ_prop 0 (Metric.mem_ball_self hε)).2.2.2; rw [hΦ_0] at h1
          have h1' : HasDerivAt Φ (-F_s segP.start / deriv F_s segP.start) (((0 : ℝ) : ℂ)) := by rw [Complex.ofReal_zero]; exact h1
          have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 (0 : ℝ) := by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
          simpa [Function.comp_def] using (h1'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hof
        have hz_norm : ‖segP.start‖ = t_p := by
          rw [hsegP_start, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [htp_Ioo.1]), Complex.norm_exp_ofReal_mul_I, mul_one]
        have hz_re : segP.start.re = t_p * Real.sin δ := by
          rw [hsegP_start, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, Real.cos_pi_div_two_sub, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
        have hcos_ge : (99 / 100 : ℝ) ≤ Real.cos δ := by have := Real.one_sub_sq_div_two_le_cos (x := δ); rw [hδ] at this ⊢; norm_num at this; linarith
        have hz_im : |segP.start.im| = t_p * Real.cos δ := by
          rw [hsegP_start, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.mul_im, Complex.add_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, Real.sin_pi_div_two_sub, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
          exact abs_of_nonneg (by nlinarith [htp_Ioo.1])
        have hφ_d0 : HasDerivAt (fun u : ℝ => (Φ (u : ℂ)).re - ‖Φ (u : ℂ)‖ * Real.sin δ)
            ((-F_s segP.start / deriv F_s segP.start).re -
              ((segP.start.re / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).re +
               (segP.start.im / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).im) * Real.sin δ) 0 := by
          have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hΦ_d0
          have him_d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hΦ_d0
          have hsq_d : HasDerivAt (fun u : ℝ => (Φ (u : ℂ)).re ^ 2 + (Φ (u : ℂ)).im ^ 2)
              (2 * segP.start.re * (-F_s segP.start / deriv F_s segP.start).re +
               2 * segP.start.im * (-F_s segP.start / deriv F_s segP.start).im) 0 :=
            ((hre_d.fun_pow 2).fun_add (him_d.fun_pow 2)).congr_deriv (by
              simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofReal_zero, hΦ_0]; ring)
          have hpos0 : segP.start.re ^ 2 + segP.start.im ^ 2 ≠ 0 := by
            rw [show segP.start.re ^ 2 + segP.start.im ^ 2 = ‖segP.start‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring, hz_norm]
            exact pow_ne_zero 2 (by linarith [htp_Ioo.1])
          have hnorm_d : HasDerivAt (fun u : ℝ => ‖Φ (u : ℂ)‖)
              ((segP.start.re / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).re +
               (segP.start.im / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).im) 0 := by
            have hrew : (fun u : ℝ => ‖Φ (u : ℂ)‖) = fun u : ℝ => Real.sqrt ((Φ (u : ℂ)).re ^ 2 + (Φ (u : ℂ)).im ^ 2) := by
              ext u; rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
            have hpos0' : (Φ ((0 : ℝ) : ℂ)).re ^ 2 + (Φ ((0 : ℝ) : ℂ)).im ^ 2 ≠ 0 := by rw [Complex.ofReal_zero, hΦ_0]; exact hpos0
            have hsqrt_d := HasDerivAt.comp (0 : ℝ) (Real.hasDerivAt_sqrt hpos0') hsq_d
            rw [hrew]; refine hsqrt_d.congr_deriv ?_
            simp only [Complex.ofReal_zero, hΦ_0]
            rw [show segP.start.re ^ 2 + segP.start.im ^ 2 = ‖segP.start‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring,
              Real.sqrt_sq (norm_nonneg _)]
            have hn_ne : ‖segP.start‖ ≠ 0 := by rw [hz_norm]; linarith [htp_Ioo.1]
            field_simp [hn_ne]; all_goals ring
          exact hre_d.fun_sub (hnorm_d.mul_const (Real.sin δ))
        have hderiv_pos : 0 < (-F_s segP.start / deriv F_s segP.start).re -
            ((segP.start.re / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).re +
             (segP.start.im / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).im) * Real.sin δ := by
          have hre_ge : 1 - δ / 50 ≤ (-F_s segP.start / deriv F_s segP.start).re := by
            have h1 := (Complex.abs_re_le_norm _).trans hΦ'_close; simp only [Complex.sub_re, Complex.one_re] at h1; linarith [(abs_le.mp h1).1]
          have him_le : |(-F_s segP.start / deriv F_s segP.start).im| ≤ δ / 50 := by
            simpa using (Complex.abs_im_le_norm _).trans hΦ'_close
          have hre_div : |segP.start.re / ‖segP.start‖| ≤ 1 := by
            rw [abs_div, abs_of_nonneg (norm_nonneg _)]; exact (div_le_one (by rw [hz_norm]; linarith [htp_Ioo.1])).mpr (Complex.abs_re_le_norm _)
          have him_div : |segP.start.im / ‖segP.start‖| ≤ 1 := by
            rw [abs_div, abs_of_nonneg (norm_nonneg _)]; exact (div_le_one (by rw [hz_norm]; linarith [htp_Ioo.1])).mpr (Complex.abs_im_le_norm _)
          have hsin_le : |Real.sin δ| ≤ δ := (Real.abs_sin_le_abs).trans (by rw [abs_of_pos hδ0])
          have hre_abs : |(-F_s segP.start / deriv F_s segP.start).re| ≤ 2 := by
            have h1 := (Complex.abs_re_le_norm _).trans hΦ'_close; simp only [Complex.sub_re, Complex.one_re] at h1
            rw [hδ] at h1; rw [abs_le]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
          have hbound2 : |((segP.start.re / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).re +
              (segP.start.im / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).im) * Real.sin δ| ≤ 3 * δ := by
            rw [abs_mul]
            have hsum_le : |(segP.start.re / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).re +
                (segP.start.im / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).im| ≤ 3 := by
              calc _ ≤ |(segP.start.re / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).re| +
                      |(segP.start.im / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).im| := abs_add_le _ _
                _ = |segP.start.re / ‖segP.start‖| * |(-F_s segP.start / deriv F_s segP.start).re| +
                    |segP.start.im / ‖segP.start‖| * |(-F_s segP.start / deriv F_s segP.start).im| := by rw [abs_mul, abs_mul]
                _ ≤ 1 * 2 + 1 * (δ / 50) := add_le_add (mul_le_mul hre_div hre_abs (abs_nonneg _) zero_le_one)
                      (mul_le_mul him_div him_le (abs_nonneg _) zero_le_one)
                _ ≤ 3 := by rw [hδ]; norm_num
            exact (mul_le_mul hsum_le hsin_le (abs_nonneg _) (by norm_num)).trans_eq (by ring)
          rw [hδ] at hre_ge hbound2 ⊢; linarith [(abs_le.mp hbound2).2]
        have hφ0 : (Φ ((0 : ℝ) : ℂ)).re - ‖Φ ((0 : ℝ) : ℂ)‖ * Real.sin δ = 0 := by simp [hΦ_0, hz_norm, hz_re]
        have hev_pos : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), ‖Φ (u : ℂ)‖ * Real.sin δ < (Φ (u : ℂ)).re := by
          filter_upwards [hφ_d0.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hderiv_pos), self_mem_nhdsWithin] with u hu hu0
          simp only [smul_eq_mul, zero_add, hφ0, sub_zero] at hu
          have h1 := (mul_pos_iff_of_pos_left (inv_pos.mpr (Set.mem_Ioi.mp hu0))).mp hu; linarith
        have hΦ_c : ContinuousAt Φ ((0 : ℝ) : ℂ) := by
          simpa using hΦ_d.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε)
        have hc : ContinuousAt (fun u : ℝ => Φ (u : ℂ)) 0 := hΦ_c.comp Complex.continuous_ofReal.continuousAt
        have hev_rad : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), ρ_in < ‖Φ (u : ℂ)‖ ∧ ‖Φ (u : ℂ)‖ < 6 * ρ := by
          have hlo : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), ρ_in < ‖Φ (u : ℂ)‖ :=
            (hc.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually
              (by rw [Complex.ofReal_zero, hΦ_0, hz_norm]; exact Ioi_mem_nhds (by linarith [htp_Ioo.1]))
          have hhi : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), ‖Φ (u : ℂ)‖ < 6 * ρ := by
            have hmem : Set.Iio (6 * ρ) ∈ 𝓝 ‖Φ ((0 : ℝ) : ℂ)‖ := by
              rw [Complex.ofReal_zero, hΦ_0, hz_norm]; exact Iio_mem_nhds (by linarith [htp_Ioo.2])
            exact (hc.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually hmem
          exact hlo.and hhi
        have hev_im : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), 2 * ρ < |(Φ (u : ℂ)).im| :=
          ((Complex.continuous_im.continuousAt.comp hc).abs.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (by dsimp only [Function.comp_apply]; rw [Complex.ofReal_zero, hΦ_0, hz_im]; exact Ioi_mem_nhds (by nlinarith [htp_Ioo.1]))
        obtain ⟨t, ht_Ioo, ht_pos, ht_rad, ht_im⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hε) (hev_pos.and (hev_rad.and hev_im))).exists
        exact ⟨t, ht_Ioo, ⟨ht_rad.1, by linarith [ht_rad.2], ht_pos⟩, ht_im.le, ht_rad.2.le⟩
      obtain ⟨t_end, ht_Ioo, ht_Sig, ht_im, ht_norm⟩ := hpos_t
      let γ_asc : ℝ → ℂ := fun u => if u ≤ τ then segP.γ (τ - u) else Φ ((u - τ : ℝ) : ℂ)
      have hτ_nn : 0 ≤ τ := by rw [← hsegP_a]; exact hτ.1
      have hlift : IsAscLift F_s R₀ (segP.γ τ) (τ + ε) γ_asc := by
        refine ⟨by linarith, by simp [γ_asc, hτ_nn], ?_, ?_⟩
        · have hc1 : ContinuousOn (fun u : ℝ => segP.γ (τ - u)) (Set.Icc 0 τ) :=
            segP.hcont.comp (continuous_const.sub continuous_id).continuousOn
              (fun u hu => ⟨by rw [hsegP_a]; linarith [hu.2], by linarith [hu.1, hτ.2]⟩)
          have hc2 : ContinuousOn (fun u : ℝ => Φ ((u - τ : ℝ) : ℂ)) (Set.Ico τ (τ + ε)) :=
            hΦ_d.continuousOn.comp (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
              (fun u hu => by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2])
          have hglue : segP.γ (τ - τ) = Φ 0 := by rw [sub_self, ← hsegP_a, hΦ_0]; rfl
          intro u hu
          by_cases hlt : u < τ
          · have hnh : Set.Icc 0 τ ∈ 𝓝[Set.Ico 0 (τ + ε)] u := by
              rw [mem_nhdsWithin]; exact ⟨Set.Iio τ, isOpen_Iio, hlt, fun v ⟨h1, h2⟩ => ⟨h2.1, h1.le⟩⟩
            exact ((hc1 u ⟨hu.1, hlt.le⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnh (fun v hv => by simp [γ_asc, hv.2])) (by simp [γ_asc, hlt.le])
          · by_cases heq : u = τ
            · subst u; rw [Metric.continuousWithinAt_iff]; intro η hη
              obtain ⟨δ₁, hδ₁, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 τ ⟨hτ_nn, le_rfl⟩) η hη
              obtain ⟨δ₂, hδ₂, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 τ ⟨le_rfl, by linarith⟩) η hη
              refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv hd => ?_⟩
              simp only [γ_asc, le_rfl, ite_true]
              by_cases hv_le : v ≤ τ
              · rw [if_pos hv_le]; exact hL ⟨hv.1, hv_le⟩ (lt_of_lt_of_le hd (min_le_left _ _))
              · rw [if_neg hv_le, hglue]; simpa [sub_self] using hR ⟨(not_le.mp hv_le).le, hv.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
            · have hgt : τ < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
              have hnh : Set.Ico τ (τ + ε) ∈ 𝓝[Set.Ico 0 (τ + ε)] u := by
                rw [mem_nhdsWithin]; exact ⟨Set.Ioi τ, isOpen_Ioi, hgt, fun v ⟨h1, h2⟩ => ⟨h1.le, h2.2⟩⟩
              exact ((hc2 u ⟨hgt.le, hu.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                (Filter.eventually_of_mem hnh (fun v hv => by
                  dsimp [γ_asc]; split_ifs with h1
                  · have : v = τ := le_antisymm h1 hv.1; subst v; simpa using hglue
                  · rfl)) (by simp [γ_asc, not_le.mpr hgt])
        · intro u hu
          dsimp [γ_asc]; split_ifs with hle
          · have hsp := hsegP_all (τ - u) ⟨by rw [hsegP_a]; linarith, by linarith [hu.1, hτ.2]⟩
            have hspτ := hsegP_all τ hτ
            refine ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith [hsp.2.2.1], ?_, hsp.2.2.2.2⟩
            rw [hsp.2.2.2.1, hspτ.2.2.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
          · have hgt : τ < u := not_le.mp hle
            have hw : ((u - τ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
              rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hgt.le)]; linarith [hu.2]
            rcases hΦ_prop _ hw with ⟨h1, h2, h3, _⟩
            refine ⟨h1, ?_, h3⟩
            rw [h2, (hsegP_all τ hτ).2.2.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      exact ⟨τ + t_end, τ + ε, γ_asc, by linarith [ht_Ioo.1], by linarith [ht_Ioo.2], hlift,
        by simp [γ_asc, not_le.mpr (show τ < τ + t_end by linarith [ht_Ioo.1]), ht_Sig],
        by simp [γ_asc, not_le.mpr (show τ < τ + t_end by linarith [ht_Ioo.1]), ht_im],
        by simp [γ_asc, not_le.mpr (show τ < τ + t_end by linarith [ht_Ioo.1]), ht_norm]⟩
    · have hrad : (1 - t) * r_p + t * r ∈ Set.Ioo ρ (8 * ρ) :=
        hconv_Ioo hrp_Ioo.1 hrp_Ioo.2 hr_Ioo.1 hr_Ioo.2 ht.1 ht.2
      dsimp [radialSeg, F_s] at hz_lt1; linarith [hrayp_gt1 _ hrad]
    · dsimp [arcSeg, F_s] at hθ hz_lt1
      linarith [harc_gt1 θ ⟨by linarith [hθ.1, hδp_Ioo.1], by linarith [hθ.2, hδm_Ioo.1]⟩]
    · have hrad : (1 - t) * r + t * r_m ∈ Set.Ioo ρ (8 * ρ) :=
        hconv_Ioo hr_Ioo.1 hr_Ioo.2 hrm_Ioo.1 hrm_Ioo.2 ht.1 ht.2
      have hexp_sh : Complex.exp (((3 * Real.pi / 2 - δ_m : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((-(Real.pi / 2 + δ_m) : ℝ) : ℂ) * Complex.I) := by
        rw [show ((3 * Real.pi / 2 - δ_m : ℝ) : ℂ) * Complex.I =
          ((-(Real.pi / 2 + δ_m) : ℝ) : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have h1 := hraym_gt1 _ hrad
      dsimp [radialSeg, F_s] at hz_lt1 ⊢; rw [hexp_sh] at hz_lt1; linarith
    · -- On `segM`: forward along `segM` reaches `segM.stop = t_m e^{-i(π/2 - δ)}`, then enters `Σ` with `|Im| ≥ 2 ρ` and `‖·‖ ≤ 6 ρ`!
      have hst_Fne : F_s segM.stop ≠ 0 := by
        rw [hsegM_sp]
        have hrew_sp : (t_m : ℂ) * Complex.exp (((-(Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I) =
            (t_m : ℂ) * Complex.exp ((((-1 : ℝ) * (Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I) := by congr 3; ring
        rw [hrew_sp]; exact hray_Fne (-1) (Or.inr rfl) t_m ⟨by linarith [htm_Ioo.1], by linarith [htm_Ioo.2]⟩
      have hst_dne : deriv F_s segM.stop ≠ 0 := by
        have h1 := (hsegM_all segM_conj.a ⟨le_rfl, segM_conj.hab⟩).2.2.2.2
        have hsp_eq : segM.stop = star segM_conj.start := by dsimp [segM, SmoothSeg.stop, SmoothSeg.start]; rw [sub_self, ← hsegM_a]
        rw [hF_conj_deriv _ (by rw [Metric.mem_ball, dist_zero_right]; linarith [(hsegM_all segM_conj.a ⟨le_rfl, segM_conj.hab⟩).2.2.1])] at h1
        rw [hsp_eq]; exact star_ne_zero.mp h1
      have hst_ball : segM.stop ∈ Metric.ball (0 : ℂ) R₀ := by
        rw [Metric.mem_ball, dist_zero_right, hsegM_sp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [htm_Ioo.1]),
          Complex.norm_exp_ofReal_mul_I, mul_one]; linarith [htm_Ioo.2]
      obtain ⟨ε, Φ, hε, hΦ_d, hΦ_0, hΦ_prop, _⟩ := ascLift_local_holomorphic hF_diff hst_ball hst_Fne hst_dne
      have hpos_t : ∃ t ∈ Set.Ioo 0 ε, Φ (t : ℂ) ∈ rightSector ρ_in R₀ δ ∧ 2 * ρ ≤ |(Φ (t : ℂ)).im| ∧ ‖Φ (t : ℂ)‖ ≤ 6 * ρ := by
        have hw' := hray_w' (-1) (Or.inr rfl) t_m ⟨by linarith [htm_Ioo.1], by linarith [htm_Ioo.2]⟩
        dsimp only at hw'
        have hrew_st : ((t_m : ℂ) * Complex.exp ((((-1 : ℝ) * (Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I)) = segM.stop := by
          rw [hsegM_sp]; congr 2; push_cast; ring
        rw [hrew_st] at hw'
        have hΦ'_close : ‖(-F_s segM.stop / deriv F_s segM.stop) - 1‖ ≤ δ / 50 := by
          have hw'_ge : (1 / 2 : ℝ) ≤ ‖-deriv F_s segM.stop / F_s segM.stop‖ := by
            have h1 := norm_sub_norm_le (1 : ℂ) (-deriv F_s segM.stop / F_s segM.stop)
            rw [norm_sub_rev, norm_one] at h1; rw [hδ] at hw'; linarith
          have heq : (-F_s segM.stop / deriv F_s segM.stop) - 1 =
              (1 - (-deriv F_s segM.stop / F_s segM.stop)) / (-deriv F_s segM.stop / F_s segM.stop) := by
            field_simp [hst_Fne, hst_dne]; ring
          rw [heq, norm_div, norm_sub_rev]
          exact (div_le_div_of_nonneg_right hw' (by positivity)).trans (by rw [div_le_iff₀ (by positivity)]; nlinarith [hδ0, hw'_ge])
        have hΦ_d0 : HasDerivAt (fun u : ℝ => Φ (u : ℂ)) (-F_s segM.stop / deriv F_s segM.stop) 0 := by
          have h1 := (hΦ_prop 0 (Metric.mem_ball_self hε)).2.2.2; rw [hΦ_0] at h1
          have h1' : HasDerivAt Φ (-F_s segM.stop / deriv F_s segM.stop) (((0 : ℝ) : ℂ)) := by rw [Complex.ofReal_zero]; exact h1
          have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 (0 : ℝ) := by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
          simpa [Function.comp_def] using (h1'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hof
        have hz_norm : ‖segM.stop‖ = t_m := by
          rw [hsegM_sp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [htm_Ioo.1]), Complex.norm_exp_ofReal_mul_I, mul_one]
        have hz_re : segM.stop.re = t_m * Real.sin δ := by
          rw [hsegM_sp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, Real.cos_neg, Real.cos_pi_div_two_sub, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
        have hcos_ge : (99 / 100 : ℝ) ≤ Real.cos δ := by have := Real.one_sub_sq_div_two_le_cos (x := δ); rw [hδ] at this ⊢; norm_num at this; linarith
        have hz_im : |segM.stop.im| = t_m * Real.cos δ := by
          rw [hsegM_sp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.mul_im, Complex.add_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, Real.sin_neg, Real.sin_pi_div_two_sub, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero,
            mul_neg]
          rw [abs_neg, abs_of_nonneg (by nlinarith [htm_Ioo.1])]
        have hφ_d0 : HasDerivAt (fun u : ℝ => (Φ (u : ℂ)).re - ‖Φ (u : ℂ)‖ * Real.sin δ)
            ((-F_s segM.stop / deriv F_s segM.stop).re -
              ((segM.stop.re / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).re +
               (segM.stop.im / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).im) * Real.sin δ) 0 := by
          have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hΦ_d0
          have him_d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hΦ_d0
          have hsq_d : HasDerivAt (fun u : ℝ => (Φ (u : ℂ)).re ^ 2 + (Φ (u : ℂ)).im ^ 2)
              (2 * segM.stop.re * (-F_s segM.stop / deriv F_s segM.stop).re +
               2 * segM.stop.im * (-F_s segM.stop / deriv F_s segM.stop).im) 0 :=
            ((hre_d.fun_pow 2).fun_add (him_d.fun_pow 2)).congr_deriv (by
              simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofReal_zero, hΦ_0]; ring)
          have hpos0 : segM.stop.re ^ 2 + segM.stop.im ^ 2 ≠ 0 := by
            rw [show segM.stop.re ^ 2 + segM.stop.im ^ 2 = ‖segM.stop‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring, hz_norm]
            exact pow_ne_zero 2 (by linarith [htm_Ioo.1])
          have hnorm_d : HasDerivAt (fun u : ℝ => ‖Φ (u : ℂ)‖)
              ((segM.stop.re / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).re +
               (segM.stop.im / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).im) 0 := by
            have hrew : (fun u : ℝ => ‖Φ (u : ℂ)‖) = fun u : ℝ => Real.sqrt ((Φ (u : ℂ)).re ^ 2 + (Φ (u : ℂ)).im ^ 2) := by
              ext u; rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
            have hpos0' : (Φ ((0 : ℝ) : ℂ)).re ^ 2 + (Φ ((0 : ℝ) : ℂ)).im ^ 2 ≠ 0 := by rw [Complex.ofReal_zero, hΦ_0]; exact hpos0
            have hsqrt_d := HasDerivAt.comp (0 : ℝ) (Real.hasDerivAt_sqrt hpos0') hsq_d
            rw [hrew]; refine hsqrt_d.congr_deriv ?_
            simp only [Complex.ofReal_zero, hΦ_0]
            rw [show segM.stop.re ^ 2 + segM.stop.im ^ 2 = ‖segM.stop‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring,
              Real.sqrt_sq (norm_nonneg _)]
            have hn_ne : ‖segM.stop‖ ≠ 0 := by rw [hz_norm]; linarith [htm_Ioo.1]
            field_simp [hn_ne]; all_goals ring
          exact hre_d.fun_sub (hnorm_d.mul_const (Real.sin δ))
        have hderiv_pos : 0 < (-F_s segM.stop / deriv F_s segM.stop).re -
            ((segM.stop.re / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).re +
             (segM.stop.im / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).im) * Real.sin δ := by
          have hre_ge : 1 - δ / 50 ≤ (-F_s segM.stop / deriv F_s segM.stop).re := by
            have h1 := (Complex.abs_re_le_norm _).trans hΦ'_close; simp only [Complex.sub_re, Complex.one_re] at h1; linarith [(abs_le.mp h1).1]
          have him_le : |(-F_s segM.stop / deriv F_s segM.stop).im| ≤ δ / 50 := by
            simpa using (Complex.abs_im_le_norm _).trans hΦ'_close
          have hre_div : |segM.stop.re / ‖segM.stop‖| ≤ 1 := by
            rw [abs_div, abs_of_nonneg (norm_nonneg _)]; exact (div_le_one (by rw [hz_norm]; linarith [htm_Ioo.1])).mpr (Complex.abs_re_le_norm _)
          have him_div : |segM.stop.im / ‖segM.stop‖| ≤ 1 := by
            rw [abs_div, abs_of_nonneg (norm_nonneg _)]; exact (div_le_one (by rw [hz_norm]; linarith [htm_Ioo.1])).mpr (Complex.abs_im_le_norm _)
          have hsin_le : |Real.sin δ| ≤ δ := (Real.abs_sin_le_abs).trans (by rw [abs_of_pos hδ0])
          have hre_abs : |(-F_s segM.stop / deriv F_s segM.stop).re| ≤ 2 := by
            have h1 := (Complex.abs_re_le_norm _).trans hΦ'_close; simp only [Complex.sub_re, Complex.one_re] at h1
            rw [hδ] at h1; rw [abs_le]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
          have hbound2 : |((segM.stop.re / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).re +
              (segM.stop.im / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).im) * Real.sin δ| ≤ 3 * δ := by
            rw [abs_mul]
            have hsum_le : |(segM.stop.re / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).re +
                (segM.stop.im / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).im| ≤ 3 := by
              calc _ ≤ |(segM.stop.re / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).re| +
                      |(segM.stop.im / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).im| := abs_add_le _ _
                _ = |segM.stop.re / ‖segM.stop‖| * |(-F_s segM.stop / deriv F_s segM.stop).re| +
                    |segM.stop.im / ‖segM.stop‖| * |(-F_s segM.stop / deriv F_s segM.stop).im| := by rw [abs_mul, abs_mul]
                _ ≤ 1 * 2 + 1 * (δ / 50) := add_le_add (mul_le_mul hre_div hre_abs (abs_nonneg _) zero_le_one)
                      (mul_le_mul him_div him_le (abs_nonneg _) zero_le_one)
                _ ≤ 3 := by rw [hδ]; norm_num
            exact (mul_le_mul hsum_le hsin_le (abs_nonneg _) (by norm_num)).trans_eq (by ring)
          rw [hδ] at hre_ge hbound2 ⊢; linarith [(abs_le.mp hbound2).2]
        have hφ0 : (Φ ((0 : ℝ) : ℂ)).re - ‖Φ ((0 : ℝ) : ℂ)‖ * Real.sin δ = 0 := by simp [hΦ_0, hz_norm, hz_re]
        have hev_pos : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), ‖Φ (u : ℂ)‖ * Real.sin δ < (Φ (u : ℂ)).re := by
          filter_upwards [hφ_d0.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hderiv_pos), self_mem_nhdsWithin] with u hu hu0
          simp only [smul_eq_mul, zero_add, hφ0, sub_zero] at hu
          have h1 := (mul_pos_iff_of_pos_left (inv_pos.mpr (Set.mem_Ioi.mp hu0))).mp hu; linarith
        have hΦ_c : ContinuousAt Φ ((0 : ℝ) : ℂ) := by
          simpa using hΦ_d.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε)
        have hc : ContinuousAt (fun u : ℝ => Φ (u : ℂ)) 0 := hΦ_c.comp Complex.continuous_ofReal.continuousAt
        have hev_rad : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), ρ_in < ‖Φ (u : ℂ)‖ ∧ ‖Φ (u : ℂ)‖ < 6 * ρ := by
          have hlo : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), ρ_in < ‖Φ (u : ℂ)‖ :=
            (hc.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually
              (by rw [Complex.ofReal_zero, hΦ_0, hz_norm]; exact Ioi_mem_nhds (by linarith [htm_Ioo.1]))
          have hhi : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), ‖Φ (u : ℂ)‖ < 6 * ρ := by
            have hmem : Set.Iio (6 * ρ) ∈ 𝓝 ‖Φ ((0 : ℝ) : ℂ)‖ := by
              rw [Complex.ofReal_zero, hΦ_0, hz_norm]; exact Iio_mem_nhds (by linarith [htm_Ioo.2])
            exact (hc.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually hmem
          exact hlo.and hhi
        have hev_im : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), 2 * ρ < |(Φ (u : ℂ)).im| :=
          ((Complex.continuous_im.continuousAt.comp hc).abs.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (by dsimp only [Function.comp_apply]; rw [Complex.ofReal_zero, hΦ_0, hz_im]; exact Ioi_mem_nhds (by nlinarith [htm_Ioo.1]))
        obtain ⟨t, ht_Ioo, ht_pos, ht_rad, ht_im⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hε) (hev_pos.and (hev_rad.and hev_im))).exists
        exact ⟨t, ht_Ioo, ⟨ht_rad.1, by linarith [ht_rad.2], ht_pos⟩, ht_im.le, ht_rad.2.le⟩
      obtain ⟨t_end, ht_Ioo, ht_Sig, ht_im, ht_norm⟩ := hpos_t
      set rem : ℝ := segM_conj.b - τ
      have hrem_nn : 0 ≤ rem := sub_nonneg.mpr hτ.2
      let γ_asc : ℝ → ℂ := fun u => if u ≤ rem then segM.γ (τ + u) else Φ ((u - rem : ℝ) : ℂ)
      have hlift : IsAscLift F_s R₀ (segM.γ τ) (rem + ε) γ_asc := by
        refine ⟨by linarith, by simp [γ_asc, hrem_nn], ?_, ?_⟩
        · have hc1 : ContinuousOn (fun u : ℝ => segM.γ (τ + u)) (Set.Icc 0 rem) :=
            segM.hcont.comp (continuous_const.add continuous_id).continuousOn
              (fun u hu => ⟨by linarith [hτ.1, hu.1], by dsimp [rem] at hu; linarith [hu.2]⟩)
          have hc2 : ContinuousOn (fun u : ℝ => Φ ((u - rem : ℝ) : ℂ)) (Set.Ico rem (rem + ε)) :=
            hΦ_d.continuousOn.comp (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
              (fun u hu => by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2])
          have hglue : segM.γ (τ + rem) = Φ 0 := by
            rw [show τ + rem = segM.b by dsimp [rem, segM]; ring, hΦ_0]; rfl
          intro u hu
          by_cases hlt : u < rem
          · have hnh : Set.Icc 0 rem ∈ 𝓝[Set.Ico 0 (rem + ε)] u := by
              rw [mem_nhdsWithin]; exact ⟨Set.Iio rem, isOpen_Iio, hlt, fun v ⟨h1, h2⟩ => ⟨h2.1, h1.le⟩⟩
            exact ((hc1 u ⟨hu.1, hlt.le⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnh (fun v hv => by simp [γ_asc, hv.2])) (by simp [γ_asc, hlt.le])
          · by_cases heq : u = rem
            · subst heq; rw [Metric.continuousWithinAt_iff]; intro η hη
              obtain ⟨δ₁, hδ₁, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 rem ⟨hrem_nn, le_rfl⟩) η hη
              obtain ⟨δ₂, hδ₂, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 rem ⟨le_rfl, by linarith⟩) η hη
              refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv hd => ?_⟩
              simp only [γ_asc, le_rfl, ite_true]
              by_cases hv_le : v ≤ rem
              · rw [if_pos hv_le]; exact hL ⟨hv.1, hv_le⟩ (lt_of_lt_of_le hd (min_le_left _ _))
              · rw [if_neg hv_le, hglue]; simpa [sub_self] using hR ⟨(not_le.mp hv_le).le, hv.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
            · have hgt : rem < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
              have hnh : Set.Ico rem (rem + ε) ∈ 𝓝[Set.Ico 0 (rem + ε)] u := by
                rw [mem_nhdsWithin]; exact ⟨Set.Ioi rem, isOpen_Ioi, hgt, fun v ⟨h1, h2⟩ => ⟨h1.le, h2.2⟩⟩
              exact ((hc2 u ⟨hgt.le, hu.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                (Filter.eventually_of_mem hnh (fun v hv => by
                  dsimp [γ_asc]; split_ifs with h1
                  · have : v = rem := le_antisymm h1 hv.1; subst this; simpa using hglue
                  · rfl)) (by simp [γ_asc, not_le.mpr hgt])
        · intro u hu
          dsimp [γ_asc]; split_ifs with hle
          · have hsp := hsegM_all (segM_conj.b - (τ + u)) (by rw [hsegM_a]; dsimp [rem] at hle; exact ⟨by linarith, by linarith [hτ.1, hu.1]⟩)
            have hspτ := hsegM_all (segM_conj.b - τ) (by rw [hsegM_a]; exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
            have hball_u : segM.γ (τ + u) ∈ Metric.ball (0 : ℂ) R₀ := by
              dsimp [segM]; rw [Metric.mem_ball, dist_zero_right, Complex.norm_conj]; linarith [hsp.2.2.1]
            have hF_star : ∀ v ∈ Set.Icc segM_conj.a segM_conj.b,
                F_s (star (segM_conj.γ v)) = Complex.exp (v : ℂ) * F_s (star segM_conj.start) := fun v hv => by
              have h1 := congrArg star (hsegM_all v hv).2.2.2.1
              have h1L : star (F_conj (segM_conj.γ v)) = F_s (star (segM_conj.γ v)) := star_star _
              have h1R : star (Complex.exp (v : ℂ) * F_conj segM_conj.start) =
                  Complex.exp (v : ℂ) * F_s (star segM_conj.start) := by
                have hexp : star (Complex.exp (v : ℂ)) = Complex.exp (v : ℂ) := by
                  rw [Complex.star_def, ← Complex.exp_conj, Complex.conj_ofReal]
                rw [star_mul', hexp]
                exact congrArg (Complex.exp (v : ℂ) * ·) (star_star _)
              rw [h1L, h1R] at h1; exact h1
            have hd_star : deriv F_s (segM.γ (τ + u)) ≠ 0 := by
              have h1 := hsp.2.2.2.2
              rw [hF_conj_deriv _ (by rw [Metric.mem_ball, dist_zero_right]; linarith [hsp.2.2.1])] at h1
              exact star_ne_zero.mp h1
            refine ⟨hball_u, ?_, hd_star⟩
            change F_s (star (segM_conj.γ (segM_conj.b - (τ + u)))) = Complex.exp (-(u : ℂ)) * F_s (star (segM_conj.γ (segM_conj.b - τ)))
            rw [hF_star (segM_conj.b - (τ + u)) (by rw [hsegM_a]; dsimp [rem] at hle; exact ⟨by linarith, by linarith [hτ.1, hu.1]⟩),
              hF_star (segM_conj.b - τ) (by rw [hsegM_a]; exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩),
              ← mul_assoc, ← Complex.exp_add]
            congr 2; push_cast; ring
          · have hgt : rem < u := not_le.mp hle
            have hw : ((u - rem : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
              rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hgt.le)]; linarith [hu.2]
            rcases hΦ_prop _ hw with ⟨h1, h2, h3, _⟩
            refine ⟨h1, ?_, h3⟩
            have hspτ := hsegM_all (segM_conj.b - τ) (by rw [hsegM_a]; exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
            have hFτ : F_s (segM.γ τ) = Complex.exp (rem : ℂ) * F_s segM.stop := by
              have h1 := congrArg star hspτ.2.2.2.1
              have h1L : star (F_conj (segM_conj.γ (segM_conj.b - τ))) = F_s (star (segM_conj.γ (segM_conj.b - τ))) := star_star _
              have h1R : star (Complex.exp ((segM_conj.b - τ : ℝ) : ℂ) * F_conj segM_conj.start) =
                  Complex.exp (rem : ℂ) * F_s (star segM_conj.start) := by
                have hexp : star (Complex.exp ((segM_conj.b - τ : ℝ) : ℂ)) = Complex.exp (rem : ℂ) := by
                  rw [Complex.star_def, ← Complex.exp_conj, Complex.conj_ofReal]
                rw [star_mul', hexp]
                exact congrArg (Complex.exp (rem : ℂ) * ·) (star_star _)
              rw [h1L, h1R] at h1
              have hsp_eq : segM.stop = star segM_conj.start := by dsimp [segM, SmoothSeg.stop, SmoothSeg.start]; rw [sub_self, ← hsegM_a]
              rw [hsp_eq]; exact h1
            rw [h2, hFτ, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      exact ⟨rem + t_end, rem + ε, γ_asc, by linarith [ht_Ioo.1], by linarith [ht_Ioo.2], hlift,
        by simp [γ_asc, not_le.mpr (show rem < rem + t_end by linarith [ht_Ioo.1]), ht_Sig],
        by simp [γ_asc, not_le.mpr (show rem < rem + t_end by linarith [ht_Ioo.1]), ht_im],
        by simp [γ_asc, not_le.mpr (show rem < rem + t_end by linarith [ht_Ioo.1]), ht_norm]⟩
  refine ⟨fun K hK hK_sub z_in hzin_K z_out hzout_K hzin_le hzout_ge => ?_,
    segR.start, Q, hwind.1, hwind.2, hQ_ann, hQ_entry⟩
  have hK_disj : K ⊆ (chainTrace Q)ᶜ := fun z hzK hzQ => by
    rcases hK_sub hzK with ⟨hz_ball, hz_Fne, hz_lt1, hz_notB⟩
    by_cases hzSig : z ∈ rightSector ρ_in R₀ δ
    · exact hz_notB ⟨hz_ball, hz_Fne, hz_lt1, Or.inl hzSig⟩
    · obtain ⟨t_e, T', γ', hte_pos, hte_lt, hlift, hSig, _, _⟩ := hQ_entry z hzQ hz_Fne hz_lt1 hzSig
      exact hz_notB ⟨hz_ball, hz_Fne, hz_lt1, Or.inr ⟨t_e, T', γ', hte_pos, hte_lt, hlift, hSig⟩⟩
  exact annulus_no_connected_crossing_of_wind_ne_zero hwind.1 hρ (by linarith)
    (fun z hz => (hQ_ann z hz).1) (fun z hz => (hQ_ann z hz).2) (by rw [hwind.2]; exact one_ne_zero)
    hK hK_disj hzin_K hzout_K hzin_le hzout_ge




/-! ### Part 4: Lemma 6.4 (`lem:mark-B`) — Local Chart Inclusion & Univalent Logarithm on `ℬ` -/

/-- **Lemma 6.4, Part 1 (`lem:mark-B`):**
    If every zero of `F_s` in `B(0, R₀)` is simple, every critical site in `B(0, R₀)` has
    `Real.exp (-1) < ‖F_s s_crit‖` (`g < 1`), the blocking separation holds at `ρ = 2 ρ_in`, and
    `s_loc` is a continuous injective local inverse of `w = -log F_s` on `{0 < Re w ≤ 2, |Im w| ≤ S}`
    (`2 π < S`) mapping into `closedBall 0 ρ_in`, then the ENTIRE chart `{0 < Re w ≤ 2, |Im w| ≤ S}`
    maps into `posPhaseBasin F_s ρ_in R₀ δ`! -/
theorem lemma_6_4_local_chart_in_basin
    {F_s s_loc : ℂ → ℂ} {ρ_in R₀ δ S : ℝ}
    (hρ_in : 0 < ρ_in) (h16ρ : 16 * ρ_in < R₀) (hS : 2 * Real.pi < S)
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀))
    (hzeros_fin : {z ∈ Metric.ball (0 : ℂ) R₀ | F_s z = 0}.Finite)
    (hcrits_fin : {z ∈ Metric.ball (0 : ℂ) R₀ | deriv F_s z = 0}.Finite)
    (hzeros_simple : ∀ q ∈ Metric.ball (0 : ℂ) R₀, F_s q = 0 → deriv F_s q ≠ 0)
    (hcrits_g_lt1 : ∀ s ∈ Metric.ball (0 : ℂ) R₀, deriv F_s s = 0 → Real.exp (-1) < ‖F_s s‖)
    (hB_no_zero : ∀ s ∈ posPhaseBasin F_s ρ_in R₀ δ,
      ¬ ∃ (γ : ℝ → ℂ) (q : ℂ), (∀ T > 0, IsAscLift F_s R₀ s T γ) ∧ q ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s q = 0 ∧ Tendsto γ atTop (𝓝 q))
    (hblock : ∀ (K : Set ℂ), IsPreconnected K →
      K ⊆ {s ∈ Metric.ball (0 : ℂ) R₀ | F_s s ≠ 0 ∧ ‖F_s s‖ < 1 ∧ s ∉ posPhaseBasin F_s ρ_in R₀ δ} →
      ∀ z_in ∈ K, ∀ z_out ∈ K, ‖z_in‖ ≤ 2 * ρ_in → 16 * ρ_in ≤ ‖z_out‖ → False)
    (hs_loc_cont : ContinuousOn s_loc {w : ℂ | 0 < w.re ∧ w.re ≤ 2 ∧ |w.im| ≤ S})
    (hs_loc_inj : InjOn s_loc {w : ℂ | 0 < w.re ∧ w.re ≤ 2 ∧ |w.im| ≤ S})
    (hs_loc_spec : ∀ w : ℂ, 0 < w.re → w.re ≤ 2 → |w.im| ≤ S →
      ‖s_loc w‖ ≤ ρ_in ∧ F_s (s_loc w) = Complex.exp (-w) ∧ deriv F_s (s_loc w) ≠ 0) :
    ∀ w : ℂ, 0 < w.re → w.re ≤ 2 → |w.im| ≤ S →
      s_loc w ∈ posPhaseBasin F_s ρ_in R₀ δ := by
  have hR₀ : 0 < R₀ := by linarith
  -- Step 1: Prove `c(y) := s_loc (2 + i y) ∈ posPhaseBasin` for EVERY `y ∈ [-S, S]`!
  let c : ℝ → ℂ := fun y => s_loc ((2 : ℂ) + (y : ℂ) * Complex.I)
  have hc_mem : ∀ y ∈ Set.Icc (-S) S, ((2 : ℂ) + (y : ℂ) * Complex.I) ∈ {w : ℂ | 0 < w.re ∧ w.re ≤ 2 ∧ |w.im| ≤ S} :=
    fun y hy => ⟨by simp, by simp, by simpa using abs_le.mpr hy⟩
  have hc_cont : ContinuousOn c (Set.Icc (-S) S) :=
    hs_loc_cont.comp (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)) hc_mem
  have hc_spec : ∀ y ∈ Set.Icc (-S) S, c y ∈ Metric.ball (0 : ℂ) R₀ ∧
      F_s (c y) = Complex.exp (-((2 : ℂ) + (y : ℂ) * Complex.I)) ∧ deriv F_s (c y) ≠ 0 := by
    intro y hy
    have h1 := hs_loc_spec ((2 : ℂ) + (y : ℂ) * Complex.I) (by simp) (by simp) (by simpa using abs_le.mpr hy)
    exact ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith [h1.1], h1.2.1, h1.2.2⟩
  -- For EVERY `y ∈ [-S, S]`, either `c y ∈ ℬ` OR `c y` has a global ascending lift converging to a simple zero `q`!
  let U_B : Set ℝ := {y ∈ Set.Icc (-S) S | c y ∈ posPhaseBasin F_s ρ_in R₀ δ}
  let U_zero : ℂ → Set ℝ := fun q =>
    {y ∈ Set.Icc (-S) S | ∃ γ : ℝ → ℂ, (∀ T > 0, IsAscLift F_s R₀ (c y) T γ) ∧ Tendsto γ atTop (𝓝 q)}
  have htrich_y : ∀ y ∈ Set.Icc (-S) S, y ∈ U_B ∨ ∃ q ∈ Metric.ball (0 : ℂ) R₀, F_s q = 0 ∧ y ∈ U_zero q := by
    intro y hy
    by_cases hB : c y ∈ posPhaseBasin F_s ρ_in R₀ δ
    · exact Or.inl ⟨hy, hB⟩
    · right
      have hsp := hc_spec y hy
      have hFc_ne : F_s (c y) ≠ 0 := by rw [hsp.2.1]; exact Complex.exp_ne_zero _
      obtain ⟨T_max, γ, hTmax_pos, hγ_lift, _, htrich⟩ :=
        maximal_ascLift_trichotomy hR₀ hF_diff hzeros_fin hcrits_fin hsp.1 hFc_ne hsp.2.2
      rcases htrich with hesc | ⟨T₀, s_crit, _, hT₀_pos, hsc_ball, hsc_d0, hsc_F, _⟩ | ⟨hTtop, q, hq_ball, hFq, hγ_q⟩
      · -- Escape contradicts `hblock`!
        exfalso
        obtain ⟨t_out, ht_out_nn, ht_out_lt, ht_out_rad⟩ := hesc (16 * ρ_in) h16ρ
        obtain ⟨T₁, hT₁_gt, hT₁_le⟩ : ∃ T₁ : ℝ, t_out < T₁ ∧ ENNReal.ofReal T₁ ≤ T_max := by
          obtain ⟨e, he_gt, he_lt⟩ := exists_between ht_out_lt
          have he_top : e ≠ ⊤ := ne_top_of_lt he_lt
          refine ⟨e.toReal, ?_, by rw [ENNReal.ofReal_toReal he_top]; exact he_lt.le⟩
          have he_pos : 0 < e.toReal := ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt zero_le he_gt)) he_top
          rw [← ENNReal.ofReal_toReal he_top] at he_gt
          exact (ENNReal.ofReal_lt_ofReal_iff he_pos).mp he_gt
        have hlift_out := hγ_lift T₁ (by linarith) hT₁_le
        let K : Set ℂ := γ '' Set.Icc 0 t_out
        have hK_conn : IsPreconnected K :=
          isPreconnected_Icc.image γ (hlift_out.2.2.1.mono (fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hT₁_gt⟩))
        have hK_sub : K ⊆ {s ∈ Metric.ball (0 : ℂ) R₀ | F_s s ≠ 0 ∧ ‖F_s s‖ < 1 ∧ s ∉ posPhaseBasin F_s ρ_in R₀ δ} := by
          rintro _ ⟨t, ht, rfl⟩
          have hst := hlift_out.2.2.2 t ⟨ht.1, lt_of_le_of_lt ht.2 hT₁_gt⟩
          have hFt_ne : F_s (γ t) ≠ 0 := by rw [hst.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) hFc_ne
          have hFt_lt1 : ‖F_s (γ t)‖ < 1 := by
            rw [hst.2.1, hsp.2.1, ← Complex.exp_add, Complex.norm_exp]
            simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
              Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
            exact Real.exp_lt_one_iff.mpr (by linarith [ht.1])
          refine ⟨hst.1, hFt_ne, hFt_lt1, fun hγt_B => hB ?_⟩
          -- If `γ t ∈ ℬ`, gluing `[0, t]` of `γ` with `γ t`'s lift to `Σ` puts `c y ∈ ℬ`!
          have hc_lt1 : ‖F_s (c y)‖ < 1 := by
            rw [hsp.2.1, Complex.norm_exp]; simp only [Complex.neg_re, Complex.add_re, Complex.re_ofNat,
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
              mul_zero, mul_one, sub_zero, add_zero]; exact Real.exp_lt_one_iff.mpr (by norm_num)
          rcases hγt_B.2.2.2 with hγt_Sig | ⟨T_e, T_s, γ_s, hTe_pos, hTe_lt, hls, hγs_Sig⟩
          · by_cases ht0 : t = 0
            · subst ht0; rw [hlift_out.2.1] at hγt_Sig; exact ⟨hsp.1, hFc_ne, hc_lt1, Or.inl hγt_Sig⟩
            · exact ⟨hsp.1, hFc_ne, hc_lt1, Or.inr ⟨t, T₁, γ, lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_lt ht.2 hT₁_gt, hlift_out, hγt_Sig⟩⟩
          · let γ_g : ℝ → ℂ := fun u => if u < t then γ u else γ_s (u - t)
            have hlg : IsAscLift F_s R₀ (c y) (t + T_s) γ_g := by
              refine ⟨by linarith [ht.1, hls.1], ?_, ?_, ?_⟩
              · dsimp [γ_g]; by_cases h0 : (0 : ℝ) < t
                · rw [if_pos h0]; exact hlift_out.2.1
                · have ht0 : t = 0 := le_antisymm (not_lt.mp h0) ht.1; subst ht0; simp [hls.2.1, hlift_out.2.1]
              · have hc1 : ContinuousOn γ (Set.Icc 0 t) := hlift_out.2.2.1.mono (fun u hu => ⟨hu.1, lt_of_le_of_lt (hu.2.trans ht.2) hT₁_gt⟩)
                have hc2 : ContinuousOn (fun u : ℝ => γ_s (u - t)) (Set.Ico t (t + T_s)) :=
                  hls.2.2.1.comp (continuous_id.sub continuous_const).continuousOn (fun u hu => ⟨sub_nonneg.mpr hu.1, by linarith [hu.2]⟩)
                intro u hu
                by_cases hlt : u < t
                · have hnh : Set.Ico 0 t ∈ 𝓝[Set.Ico 0 (t + T_s)] u := by
                    rw [mem_nhdsWithin]; exact ⟨Set.Iio t, isOpen_Iio, hlt, fun v ⟨h1, h2⟩ => ⟨h2.1, h1⟩⟩
                  exact ((hc1.mono Set.Ico_subset_Icc_self u ⟨hu.1, hlt⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                    (Filter.eventually_of_mem hnh (fun v hv => by simp [γ_g, hv.2])) (by simp [γ_g, hlt])
                · by_cases heq : u = t
                  · subst u; rw [Metric.continuousWithinAt_iff]; intro ε hε
                    obtain ⟨δ₁, hδ₁, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 t ⟨ht.1, le_rfl⟩) ε hε
                    obtain ⟨δ₂, hδ₂, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 t ⟨le_rfl, by linarith [hls.1]⟩) ε hε
                    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv hd => ?_⟩
                    simp only [γ_g, lt_irrefl, ite_false, sub_self, hls.2.1]
                    by_cases hv_lt : v < t
                    · rw [if_pos hv_lt]; exact hL ⟨hv.1, hv_lt.le⟩ (lt_of_lt_of_le hd (min_le_left _ _))
                    · rw [if_neg hv_lt, ← hls.2.1]; simpa [sub_self] using hR ⟨not_lt.mp hv_lt, hv.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
                  · have hgt : t < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
                    have hnh : Set.Ico t (t + T_s) ∈ 𝓝[Set.Ico 0 (t + T_s)] u := by
                      rw [mem_nhdsWithin]; exact ⟨Set.Ioi t, isOpen_Ioi, hgt, fun v ⟨h1, h2⟩ => ⟨h1.le, h2.2⟩⟩
                    exact ((hc2 u ⟨hgt.le, hu.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                      (Filter.eventually_of_mem hnh (fun v hv => by simp [γ_g, not_lt.mpr hv.1])) (by simp [γ_g, hlt])
              · intro u hu
                dsimp [γ_g]; split_ifs with hlt
                · exact hlift_out.2.2.2 u ⟨hu.1, lt_trans hlt (lt_of_le_of_lt ht.2 hT₁_gt)⟩
                · have hge : t ≤ u := not_lt.mp hlt
                  have h2 := hls.2.2.2 (u - t) ⟨sub_nonneg.mpr hge, by linarith [hu.2]⟩
                  refine ⟨h2.1, ?_, h2.2.2⟩
                  rw [h2.2.1, hst.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
            exact ⟨hsp.1, hFc_ne, hc_lt1, Or.inr ⟨t + T_e, t + T_s, γ_g, by linarith [ht.1, hTe_pos], by linarith,
              hlg, by simp [γ_g, not_lt.mpr (show t ≤ t + T_e by linarith [hTe_pos]), hγs_Sig]⟩⟩
        have hc_norm : ‖c y‖ ≤ 2 * ρ_in :=
          ((hs_loc_spec _ (by simp) (by simp) (by simpa using abs_le.mpr hy)).1).trans (by linarith)
        exact hblock K hK_conn hK_sub (c y) ⟨0, ⟨le_rfl, ht_out_nn⟩, hlift_out.2.1⟩
          (γ t_out) ⟨t_out, ⟨ht_out_nn, le_rfl⟩, rfl⟩ hc_norm ht_out_rad.le
      · -- Critical point impossible since `‖F_s s_crit‖ = exp(-(2 + T₀)) < exp(-1)`!
        exfalso
        have hnorm_sc : ‖F_s s_crit‖ = Real.exp (-(2 + T₀)) := by
          rw [hsc_F, hsp.2.1, ← Complex.exp_add, Complex.norm_exp]
          simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
            Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
          ring_nf
        have hgt1 := hcrits_g_lt1 s_crit hsc_ball hsc_d0
        have hlt1 : Real.exp (-(2 + T₀)) < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith)
        linarith
      · exact ⟨q, hq_ball, hFq, hy, γ, fun T hT => hγ_lift T hT (by rw [hTtop]; exact le_top), hγ_q⟩
  -- Step 2: Every `U_zero q` is relatively open (by `ascLift_open_simple_zero_basin`), and `U_B` is relatively open (`posPhaseBasin_isOpen`)!
  -- Show `U_zero q` CANNOT be all of `[-S, S]` (contradicting `c 0 ≠ c (2 π)`!):
  have hall_B : ∀ y ∈ Set.Icc (-S) S, c y ∈ posPhaseBasin F_s ρ_in R₀ δ := by
    by_contra hnot; push_neg at hnot
    rcases hnot with ⟨y₀, hy₀, hnotB⟩
    rcases htrich_y y₀ hy₀ with hB | ⟨q₀, hq₀_ball, hFq₀, hy₀_q⟩
    · exact hnotB hB.2
    · -- Show ALL `y ∈ [-S, S]` lie in `U_zero q₀` by connectedness of `Icc (-S) S`!
      let V_q0 : Set ℝ := {y ∈ Set.Icc (-S) S | y ∈ U_zero q₀}
      let V_other : Set ℝ := {y ∈ Set.Icc (-S) S | y ∉ U_zero q₀}
      -- `V_q0` is relatively open in `Icc (-S) S`!
      have hVq0_open : ∃ U, IsOpen U ∧ V_q0 = Set.Icc (-S) S ∩ U := by
        have hloc : ∀ y ∈ V_q0, ∃ r > 0, Set.Icc (-S) S ∩ Metric.ball y r ⊆ V_q0 := by
          intro y ⟨hy, _, γ, hγ_all, hγ_q⟩
          have hFc_ne : F_s (c y) ≠ 0 := by rw [(hc_spec y hy).2.1]; exact Complex.exp_ne_zero _
          obtain ⟨η, hη, _, hopen_q⟩ := ascLift_open_simple_zero_basin hF_diff hq₀_ball hFq₀
            (hzeros_simple q₀ hq₀_ball hFq₀) hFc_ne hγ_all hγ_q
          obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hc_cont y hy) η hη
          refine ⟨r, hr, fun y' ⟨hy', hy'_b⟩ => ?_⟩
          obtain ⟨γ', hγ'_all, hγ'_q⟩ := hopen_q (c y') (Metric.mem_ball.mpr (hball hy' (Metric.mem_ball.mp hy'_b)))
          exact ⟨hy', hy', γ', hγ'_all, hγ'_q⟩
        choose r hr hsub using hloc
        refine ⟨⋃ y : V_q0, Metric.ball y.1 (r y.1 y.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
        ext y; constructor
        · intro hy; exact ⟨hy.1, Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr y hy)⟩⟩
        · rintro ⟨hy, hU⟩; rcases Set.mem_iUnion.mp hU with ⟨w, hb⟩; exact hsub w.1 w.2 ⟨hy, hb⟩
      -- `V_other` is ALSO relatively open in `Icc (-S) S` (union of `U_B` and `U_zero q` for `q ≠ q₀`!)!
      have hVoth_open : ∃ V, IsOpen V ∧ V_other = Set.Icc (-S) S ∩ V := by
        have hloc : ∀ y ∈ V_other, ∃ r > 0, Set.Icc (-S) S ∩ Metric.ball y r ⊆ V_other := by
          intro y ⟨hy, hy_notq0⟩
          rcases htrich_y y hy with ⟨_, hyB⟩ | ⟨q, hq_ball, hFq, _, γ, hγ_all, hγ_q⟩
          · obtain ⟨η, hη, hB_sub⟩ := Metric.isOpen_iff.mp (posPhaseBasin_isOpen hF_diff) (c y) hyB
            obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hc_cont y hy) η hη
            refine ⟨r, hr, fun y' ⟨hy', hy'_b⟩ => ⟨hy', fun ⟨_, γ', hγ'_all, hγ'_q⟩ => ?_⟩⟩
            have hy'B : c y' ∈ posPhaseBasin F_s ρ_in R₀ δ := hB_sub (Metric.mem_ball.mpr (hball hy' (Metric.mem_ball.mp hy'_b)))
            exact hB_no_zero (c y') hy'B ⟨γ', q₀, hγ'_all, hq₀_ball, hFq₀, hγ'_q⟩
          · have hq_ne : q ≠ q₀ := fun heq => hy_notq0 (heq ▸ ⟨hy, γ, hγ_all, hγ_q⟩)
            have hFc_ne : F_s (c y) ≠ 0 := by rw [(hc_spec y hy).2.1]; exact Complex.exp_ne_zero _
            obtain ⟨η, hη, _, hopen_q⟩ := ascLift_open_simple_zero_basin hF_diff hq_ball hFq
              (hzeros_simple q hq_ball hFq) hFc_ne hγ_all hγ_q
            obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hc_cont y hy) η hη
            refine ⟨r, hr, fun y' ⟨hy', hy'_b⟩ => ⟨hy', fun ⟨_, γ₀, hγ₀_all, hγ₀_q0⟩ => ?_⟩⟩
            obtain ⟨γ₁, hγ₁_all, hγ₁_q⟩ := hopen_q (c y') (Metric.mem_ball.mpr (hball hy' (Metric.mem_ball.mp hy'_b)))
            have hFc'_ne : F_s (c y') ≠ 0 := by rw [(hc_spec y' hy').2.1]; exact Complex.exp_ne_zero _
            have hagree : ∀ t ≥ 0, γ₁ t = γ₀ t := fun t ht =>
              ascLift_unique hF_diff hFc'_ne (hγ₁_all (t + 1) (by linarith)) (hγ₀_all (t + 1) (by linarith)) t ⟨ht, by rw [min_self]; linarith⟩
            exact hq_ne (tendsto_nhds_unique hγ₁_q (hγ₀_q0.congr' (Filter.eventually_of_mem (Filter.eventually_ge_atTop (0 : ℝ)) (fun t ht => (hagree t ht).symm))))
        choose r hr hsub using hloc
        refine ⟨⋃ y : V_other, Metric.ball y.1 (r y.1 y.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
        ext y; constructor
        · intro hy; exact ⟨hy.1, Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr y hy)⟩⟩
        · rintro ⟨hy, hV⟩; rcases Set.mem_iUnion.mp hV with ⟨w, hb⟩; exact hsub w.1 w.2 ⟨hy, hb⟩
      rcases hVq0_open with ⟨U, hU, hVU⟩; rcases hVoth_open with ⟨V, hV, hVV⟩
      -- Connectedness of `Icc (-S) S` forces EVERY `y ∈ [-S, S]` to lie in `U_zero q₀`!
      have hall_q0 : ∀ y ∈ Set.Icc (-S) S, y ∈ U_zero q₀ := by
        intro y hy; by_contra hnot
        have hcov : Set.Icc (-S) S ⊆ U ∪ V := fun u hu => by
          by_cases h : u ∈ U_zero q₀
          · left; exact (hVU ▸ ⟨hu, h⟩ : u ∈ Set.Icc (-S) S ∩ U).2
          · right; exact (hVV ▸ ⟨hu, h⟩ : u ∈ Set.Icc (-S) S ∩ V).2
        obtain ⟨u, huI, huU, huV⟩ := isPreconnected_Icc U V hU hV hcov
          ⟨y₀, by rw [← hVU]; exact ⟨hy₀, hy₀_q⟩⟩
          ⟨y, by rw [← hVV]; exact ⟨hy, hnot⟩⟩
        exact (hVV.symm ▸ ⟨huI, huV⟩ : u ∈ V_other).2 (hVU.symm ▸ ⟨huI, huU⟩ : u ∈ V_q0).2
      -- Now evaluate at `y = 0` and `y = 2 π` (`0, 2 π ∈ [-S, S]`):
      obtain ⟨_, γ₀, hγ₀_all, hγ₀_q⟩ := hall_q0 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      obtain ⟨_, γ₂, hγ₂_all, hγ₂_q⟩ := hall_q0 (2 * Real.pi) ⟨by linarith [Real.pi_pos], hS.le⟩
      have hF_eq02 : F_s (c 0) = F_s (c (2 * Real.pi)) := by
        rw [(hc_spec 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).2.1,
          (hc_spec (2 * Real.pi) ⟨by linarith [Real.pi_pos], hS.le⟩).2.1]
        have hdiff : -((2 : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = -(2 : ℂ) - 2 * (Real.pi : ℂ) * Complex.I := by push_cast; ring
        rw [hdiff, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]; simp
      -- Near simple zero `q₀`, `F_s` is injective (`HasStrictDerivAt.eventually_left_inverse`)!
      have hF_an : AnalyticAt ℂ F_s q₀ := (hF_diff.analyticOnNhd Metric.isOpen_ball) q₀ hq₀_ball
      have hdq₀ := hzeros_simple q₀ hq₀_ball hFq₀
      set loc := hF_an.hasStrictDerivAt.localInverse F_s (deriv F_s q₀) q₀ hdq₀
      obtain ⟨r_inj, hr_inj, hleft⟩ := Metric.eventually_nhds_iff_ball.mp
        (HasStrictDerivAt.eventually_left_inverse (hf := hF_an.hasStrictDerivAt) (hf' := hdq₀))
      obtain ⟨T₁, hT₁_pos, h0_in, h2_in⟩ : ∃ T₁ > 0, γ₀ T₁ ∈ Metric.ball q₀ r_inj ∧ γ₂ T₁ ∈ Metric.ball q₀ r_inj := by
        have hev := (Filter.eventually_gt_atTop (0 : ℝ)).and
          ((hγ₀_q.eventually (Metric.ball_mem_nhds q₀ hr_inj)).and (hγ₂_q.eventually (Metric.ball_mem_nhds q₀ hr_inj)))
        obtain ⟨T₁, a, b, c⟩ := hev.exists; exact ⟨T₁, a, b, c⟩
      have hγ_eq_T1 : γ₀ T₁ = γ₂ T₁ := by
        have hF_T1 : F_s (γ₀ T₁) = F_s (γ₂ T₁) := by
          rw [((hγ₀_all (T₁ + 1) (by linarith)).2.2.2 T₁ ⟨hT₁_pos.le, by linarith⟩).2.1,
            ((hγ₂_all (T₁ + 1) (by linarith)).2.2.2 T₁ ⟨hT₁_pos.le, by linarith⟩).2.1, hF_eq02]
        rw [← hleft _ h0_in, ← hleft _ h2_in, hF_T1]
      -- Trace backward from `T₁` to `0` (`u ↦ γ₀ (T₁ - u)` and `u ↦ γ₂ (T₁ - u)`): uniqueness forces `c 0 = c (2 π)`!
      have hc0_eq_c2 : c 0 = c (2 * Real.pi) := by
        let β₀ : ℝ → ℂ := fun u => γ₀ (T₁ - u)
        let β₂ : ℝ → ℂ := fun u => γ₂ (T₁ - u)
        have hβ₀_c : ContinuousOn β₀ (Set.Icc 0 T₁) :=
          (hγ₀_all (T₁ + 1) (by linarith)).2.2.1.comp (continuous_const.sub continuous_id).continuousOn
            (fun u hu => ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩)
        have hβ₂_c : ContinuousOn β₂ (Set.Icc 0 T₁) :=
          (hγ₂_all (T₁ + 1) (by linarith)).2.2.1.comp (continuous_const.sub continuous_id).continuousOn
            (fun u hu => ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩)
        have hFc0_ne : F_s (c 0) ≠ 0 := by
          rw [(hc_spec 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).2.1]; exact Complex.exp_ne_zero _
        by_contra hne
        let A := {u ∈ Set.Icc 0 T₁ | β₀ u = β₂ u}
        let B := {u ∈ Set.Icc 0 T₁ | β₀ u ≠ β₂ u}
        have hA_o : ∃ U', IsOpen U' ∧ A = Set.Icc 0 T₁ ∩ U' := by
          have hloc : ∀ u ∈ A, ∃ r > 0, Set.Icc 0 T₁ ∩ Metric.ball u r ⊆ A := by
            intro u ⟨hu, hueq⟩
            have hsp := (hγ₀_all (T₁ + 1) (by linarith)).2.2.2 (T₁ - u) ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩
            have hFu : F_s (β₀ u) ≠ 0 := by rw [show β₀ u = γ₀ (T₁ - u) from rfl, hsp.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) hFc0_ne
            obtain ⟨ε_u, Φ_u, hε_u, _, _, _, η_u, hη_u, _, huniq_u⟩ := ascLift_local_holomorphic hF_diff hsp.1 hFu hsp.2.2
            obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hβ₀_c u hu) η_u hη_u
            obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hβ₂_c u hu) η_u hη_u
            refine ⟨min ε_u (min δ₁ δ₂), lt_min hε_u (lt_min hδ₁ hδ₂), fun v ⟨hv, hb⟩ => ⟨hv, ?_⟩⟩
            have hd := Metric.mem_ball.mp hb
            have h1m : β₀ v ∈ Metric.ball (β₀ u) η_u := Metric.mem_ball.mpr (hb₁ hv (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _))))
            have h2m : β₂ v ∈ Metric.ball (β₀ u) η_u := by rw [hueq]; exact Metric.mem_ball.mpr (hb₂ hv (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _))))
            have hwm : (-((v - u : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) ε_u := by
              rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs]; simpa [Real.dist_eq] using lt_of_lt_of_le hd (min_le_left _ _)
            have hF1 : F_s (β₀ v) = Complex.exp (-(-((v - u : ℝ) : ℂ))) * F_s (β₀ u) := by
              rw [show β₀ v = γ₀ (T₁ - v) from rfl, ((hγ₀_all (T₁ + 1) (by linarith)).2.2.2 (T₁ - v) ⟨sub_nonneg.mpr hv.2, by linarith [hv.1]⟩).2.1,
                show β₀ u = γ₀ (T₁ - u) from rfl, hsp.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
            have hF2 : F_s (β₂ v) = Complex.exp (-(-((v - u : ℝ) : ℂ))) * F_s (β₀ u) := by
              rw [show β₂ v = γ₂ (T₁ - v) from rfl, ((hγ₂_all (T₁ + 1) (by linarith)).2.2.2 (T₁ - v) ⟨sub_nonneg.mpr hv.2, by linarith [hv.1]⟩).2.1,
                ← hF_eq02, show β₀ u = γ₀ (T₁ - u) from rfl, hsp.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
            rw [huniq_u (β₀ v) h1m _ hwm hF1, huniq_u (β₂ v) h2m _ hwm hF2]
          choose r hr hsub using hloc
          refine ⟨⋃ u : A, Metric.ball u.1 (r u.1 u.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
          ext u; constructor
          · intro hu; exact ⟨hu.1, Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hr u hu)⟩⟩
          · rintro ⟨hu, hU⟩; rcases Set.mem_iUnion.mp hU with ⟨w, hb⟩; exact hsub w.1 w.2 ⟨hu, hb⟩
        have hB_o : ∃ V', IsOpen V' ∧ B = Set.Icc 0 T₁ ∩ V' := by
          have hloc : ∀ u ∈ B, ∃ r > 0, Set.Icc 0 T₁ ∩ Metric.ball u r ⊆ B := by
            intro u ⟨hu, hune⟩
            obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hβ₀_c u hu) (dist (β₀ u) (β₂ u) / 3) (div_pos (dist_pos.mpr hune) (by norm_num))
            obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hβ₂_c u hu) (dist (β₀ u) (β₂ u) / 3) (div_pos (dist_pos.mpr hune) (by norm_num))
            refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v ⟨hv, hb⟩ => ⟨hv, fun heq => ?_⟩⟩
            have hd := Metric.mem_ball.mp hb
            have htri := dist_triangle (β₀ u) (β₀ v) (β₂ u); rw [dist_comm (β₀ u) (β₀ v)] at htri
            have h1 := hb₁ hv (lt_of_lt_of_le hd (min_le_left _ _))
            have h2 := hb₂ hv (lt_of_lt_of_le hd (min_le_right _ _))
            rw [← heq] at h2; linarith [dist_nonneg (x := β₀ u) (y := β₂ u)]
          choose r hr hsub using hloc
          refine ⟨⋃ u : B, Metric.ball u.1 (r u.1 u.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
          ext u; constructor
          · intro hu; exact ⟨hu.1, Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hr u hu)⟩⟩
          · rintro ⟨hu, hV⟩; rcases Set.mem_iUnion.mp hV with ⟨w, hb⟩; exact hsub w.1 w.2 ⟨hu, hb⟩
        rcases hA_o with ⟨U', hU', hAU'⟩; rcases hB_o with ⟨V', hV', hBV'⟩
        have hcov : Set.Icc 0 T₁ ⊆ U' ∪ V' := fun u hu => by
          by_cases h : β₀ u = β₂ u
          · left; exact (hAU' ▸ ⟨hu, h⟩ : u ∈ Set.Icc 0 T₁ ∩ U').2
          · right; exact (hBV' ▸ ⟨hu, h⟩ : u ∈ Set.Icc 0 T₁ ∩ V').2
        obtain ⟨u, huI, huU, huV⟩ := isPreconnected_Icc U' V' hU' hV' hcov
          ⟨0, by rw [← hAU']; exact ⟨⟨le_rfl, hT₁_pos.le⟩, by simpa [β₀, β₂] using hγ_eq_T1⟩⟩
          ⟨T₁, by rw [← hBV']; exact ⟨⟨hT₁_pos.le, le_rfl⟩, by simpa [β₀, β₂, (hγ₀_all (T₁ + 1) (by linarith)).2.1, (hγ₂_all (T₁ + 1) (by linarith)).2.1] using hne⟩⟩
        exact (hBV'.symm ▸ ⟨huI, huV⟩ : u ∈ B).2 (hAU'.symm ▸ ⟨huI, huU⟩ : u ∈ A).2
      have hinj := hs_loc_inj (hc_mem 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
        (hc_mem (2 * Real.pi) ⟨by linarith [Real.pi_pos], hS.le⟩) hc0_eq_c2
      have him := congrArg Complex.im hinj
      simp only [Complex.add_im, Complex.im_ofNat, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add] at him
      linarith [Real.pi_pos]
  -- Step 3: Any `w = x + i y` with `0 < x ≤ 2` and `|y| ≤ S` ascends horizontally inside `s_loc` to `c y ∈ ℬ`!
  intro w hw_pos hw_le2 hw_im
  have hy_Icc : w.im ∈ Set.Icc (-S) S := abs_le.mp hw_im
  have hcy_B : c w.im ∈ posPhaseBasin F_s ρ_in R₀ δ := hall_B w.im hy_Icc
  by_cases hx2 : w.re = 2
  · have hweq : w = (2 : ℂ) + (w.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hx2]
    rwa [hweq]
  · have hx_lt2 : w.re < 2 := lt_of_le_of_ne hw_le2 hx2
    have hsp_w := hs_loc_spec w hw_pos hw_le2 hw_im
    have hw_ball : s_loc w ∈ Metric.ball (0 : ℂ) R₀ := by rw [Metric.mem_ball, dist_zero_right]; linarith [hsp_w.1]
    have hFw_ne : F_s (s_loc w) ≠ 0 := by rw [hsp_w.2.1]; exact Complex.exp_ne_zero _
    have hFw_lt1 : ‖F_s (s_loc w)‖ < 1 := by
      rw [hsp_w.2.1, Complex.norm_exp, Complex.neg_re]; exact Real.exp_lt_one_iff.mpr (by linarith)
    set Δ : ℝ := 2 - w.re
    have hΔ_pos : 0 < Δ := sub_pos.mpr hx_lt2
    -- Glue `u ↦ s_loc (w + u)` on `[0, Δ]` with `c w.im`'s ascending lift to `Σ` (or local extension if `c w.im ∈ Σ`)!
    rcases hcy_B.2.2.2 with hcy_Sig | ⟨T_e, T_s, γ_s, hTe_pos, hTe_lt, hls, hγs_Sig⟩
    · -- `c w.im ∈ Σ` (open!), so local extension past `c w.im` gives `T > Δ` with `γ Δ = c w.im ∈ Σ`!
      have hcy_sp := hc_spec w.im hy_Icc
      obtain ⟨ε, Φ, hε, hΦ_d, hΦ_0, hΦ_prop, _⟩ :=
        ascLift_local_holomorphic hF_diff hcy_sp.1 (by rw [hcy_sp.2.1]; exact Complex.exp_ne_zero _) hcy_sp.2.2
      let γ_g : ℝ → ℂ := fun u => if u ≤ Δ then s_loc (w + (u : ℂ)) else Φ ((u - Δ : ℝ) : ℂ)
      have hlg : IsAscLift F_s R₀ (s_loc w) (Δ + ε) γ_g := by
        refine ⟨by linarith, by simp [γ_g, hΔ_pos.le], ?_, ?_⟩
        · have hc1 : ContinuousOn (fun u : ℝ => s_loc (w + (u : ℂ))) (Set.Icc 0 Δ) :=
            hs_loc_cont.comp (continuousOn_const.add Complex.continuous_ofReal.continuousOn) (fun u hu =>
              ⟨by simp; linarith [hu.1], by simp; dsimp [Δ] at hu; linarith [hu.2], by simpa using hw_im⟩)
          have hc2 : ContinuousOn (fun u : ℝ => Φ ((u - Δ : ℝ) : ℂ)) (Set.Ico Δ (Δ + ε)) :=
            hΦ_d.continuousOn.comp (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
              (fun u hu => by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2])
          have hglue : s_loc (w + (Δ : ℂ)) = Φ 0 := by
            rw [hΦ_0]; dsimp [c]; congr 1; apply Complex.ext <;> simp [Δ]
          intro u hu
          by_cases hlt : u < Δ
          · have hnh : Set.Icc 0 Δ ∈ 𝓝[Set.Ico 0 (Δ + ε)] u := by
              rw [mem_nhdsWithin]; exact ⟨Set.Iio Δ, isOpen_Iio, hlt, fun v ⟨h1, h2⟩ => ⟨h2.1, h1.le⟩⟩
            exact ((hc1 u ⟨hu.1, hlt.le⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnh (fun v hv => by simp [γ_g, hv.2])) (by simp [γ_g, hlt.le])
          · by_cases heq : u = Δ
            · subst heq; rw [Metric.continuousWithinAt_iff]; intro η hη
              obtain ⟨δ₁, hδ₁, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 Δ ⟨hΔ_pos.le, le_rfl⟩) η hη
              obtain ⟨δ₂, hδ₂, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 Δ ⟨le_rfl, by linarith⟩) η hη
              refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv hd => ?_⟩
              simp only [γ_g, le_rfl, ite_true]
              by_cases hv_le : v ≤ Δ
              · rw [if_pos hv_le]; exact hL ⟨hv.1, hv_le⟩ (lt_of_lt_of_le hd (min_le_left _ _))
              · rw [if_neg hv_le, hglue]; simpa [sub_self] using hR ⟨(not_le.mp hv_le).le, hv.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
            · have hgt : Δ < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
              have hnh : Set.Ico Δ (Δ + ε) ∈ 𝓝[Set.Ico 0 (Δ + ε)] u := by
                rw [mem_nhdsWithin]; exact ⟨Set.Ioi Δ, isOpen_Ioi, hgt, fun v ⟨h1, h2⟩ => ⟨h1.le, h2.2⟩⟩
              exact ((hc2 u ⟨hgt.le, hu.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                (Filter.eventually_of_mem hnh (fun v hv => by
                  dsimp [γ_g]; split_ifs with h1
                  · have : v = Δ := le_antisymm h1 hv.1; subst this; simpa using hglue
                  · rfl)) (by simp [γ_g, not_le.mpr hgt])
        · intro u hu
          dsimp [γ_g]; split_ifs with hle
          · have hsp := hs_loc_spec (w + (u : ℂ)) (by simp; linarith [hu.1]) (by simp; dsimp [Δ] at hle; linarith) (by simpa using hw_im)
            refine ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith [hsp.1], ?_, hsp.2.2⟩
            rw [hsp.2.1, hsp_w.2.1, ← Complex.exp_add]; congr 1; ring
          · have hgt : Δ < u := not_le.mp hle
            have hw' : ((u - Δ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
              rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hgt.le)]; linarith [hu.2]
            rcases hΦ_prop _ hw' with ⟨h1, h2, h3, _⟩
            refine ⟨h1, ?_, h3⟩
            rw [h2, hcy_sp.2.1, hsp_w.2.1, ← Complex.exp_add, ← Complex.exp_add]
            congr 1; dsimp [Δ]; apply Complex.ext <;> simp <;> ring
      exact ⟨hw_ball, hFw_ne, hFw_lt1, Or.inr ⟨Δ, Δ + ε, γ_g, hΔ_pos, by linarith, hlg, by
        simp only [γ_g, le_rfl, ite_true]
        have heq : w + (Δ : ℂ) = (2 : ℂ) + (w.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [Δ]
        rwa [heq]⟩⟩
    · -- `c w.im` reaches `Σ` via `γ_s` at `T_e`: glue `s_loc (w + u)` on `[0, Δ]` with `γ_s (u - Δ)` on `[Δ, Δ + T_s)`!
      let γ_g : ℝ → ℂ := fun u => if u ≤ Δ then s_loc (w + (u : ℂ)) else γ_s (u - Δ)
      have hglue : s_loc (w + (Δ : ℂ)) = γ_s 0 := by
        rw [hls.2.1]; dsimp [c]; congr 1; apply Complex.ext <;> simp [Δ]
      have hlg : IsAscLift F_s R₀ (s_loc w) (Δ + T_s) γ_g := by
        refine ⟨by linarith [hls.1], by simp [γ_g, hΔ_pos.le], ?_, ?_⟩
        · have hc1 : ContinuousOn (fun u : ℝ => s_loc (w + (u : ℂ))) (Set.Icc 0 Δ) :=
            hs_loc_cont.comp (continuousOn_const.add Complex.continuous_ofReal.continuousOn) (fun u hu =>
              ⟨by simp; linarith [hu.1], by simp; dsimp [Δ] at hu; linarith [hu.2], by simpa using hw_im⟩)
          have hc2 : ContinuousOn (fun u : ℝ => γ_s (u - Δ)) (Set.Ico Δ (Δ + T_s)) :=
            hls.2.2.1.comp (continuous_id.sub continuous_const).continuousOn (fun u hu => ⟨sub_nonneg.mpr hu.1, by linarith [hu.2]⟩)
          intro u hu
          by_cases hlt : u < Δ
          · have hnh : Set.Icc 0 Δ ∈ 𝓝[Set.Ico 0 (Δ + T_s)] u := by
              rw [mem_nhdsWithin]; exact ⟨Set.Iio Δ, isOpen_Iio, hlt, fun v ⟨h1, h2⟩ => ⟨h2.1, h1.le⟩⟩
            exact ((hc1 u ⟨hu.1, hlt.le⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnh (fun v hv => by simp [γ_g, hv.2])) (by simp [γ_g, hlt.le])
          · by_cases heq : u = Δ
            · subst heq; rw [Metric.continuousWithinAt_iff]; intro η hη
              obtain ⟨δ₁, hδ₁, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 Δ ⟨hΔ_pos.le, le_rfl⟩) η hη
              obtain ⟨δ₂, hδ₂, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 Δ ⟨le_rfl, by linarith [hls.1]⟩) η hη
              refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv hd => ?_⟩
              simp only [γ_g, le_rfl, ite_true]
              by_cases hv_le : v ≤ Δ
              · rw [if_pos hv_le]; exact hL ⟨hv.1, hv_le⟩ (lt_of_lt_of_le hd (min_le_left _ _))
              · rw [if_neg hv_le, hglue]; simpa [sub_self] using hR ⟨(not_le.mp hv_le).le, hv.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
            · have hgt : Δ < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
              have hnh : Set.Ico Δ (Δ + T_s) ∈ 𝓝[Set.Ico 0 (Δ + T_s)] u := by
                rw [mem_nhdsWithin]; exact ⟨Set.Ioi Δ, isOpen_Ioi, hgt, fun v ⟨h1, h2⟩ => ⟨h1.le, h2.2⟩⟩
              exact ((hc2 u ⟨hgt.le, hu.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                (Filter.eventually_of_mem hnh (fun v hv => by
                  dsimp [γ_g]; split_ifs with h1
                  · have : v = Δ := le_antisymm h1 hv.1; subst this; simpa using hglue
                  · rfl)) (by simp [γ_g, not_le.mpr hgt])
        · intro u hu
          dsimp [γ_g]; split_ifs with hle
          · have hsp := hs_loc_spec (w + (u : ℂ)) (by simp; linarith [hu.1]) (by simp; dsimp [Δ] at hle; linarith) (by simpa using hw_im)
            refine ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith [hsp.1], ?_, hsp.2.2⟩
            rw [hsp.2.1, hsp_w.2.1, ← Complex.exp_add]; congr 1; ring
          · have hgt : Δ < u := not_le.mp hle
            have h2 := hls.2.2.2 (u - Δ) ⟨sub_nonneg.mpr hgt.le, by linarith [hu.2]⟩
            refine ⟨h2.1, ?_, h2.2.2⟩
            rw [h2.2.1, (hc_spec w.im hy_Icc).2.1, hsp_w.2.1, ← Complex.exp_add, ← Complex.exp_add]
            congr 1; dsimp [Δ]; apply Complex.ext <;> simp <;> ring
      exact ⟨hw_ball, hFw_ne, hFw_lt1, Or.inr ⟨Δ + T_e, Δ + T_s, γ_g, by linarith [hTe_pos], by linarith, hlg, by
        simp [γ_g, not_le.mpr (show Δ < Δ + T_e by linarith), hγs_Sig]⟩⟩



end DualSmale.Proofs
end
end




