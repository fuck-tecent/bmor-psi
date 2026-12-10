import Mathlib

namespace Conjectures.Goldbach.AlpogeRouteRatiosAdaptiveMixedRadiusAux

open Metric Filter Topology

/-- Cauchy estimate on an open disc, with the radius pushed to the boundary. -/
theorem cauchy_open (ψ : ℂ → ℂ) (r C : ℝ) (hr : 0 < r)
    (hd : DifferentiableOn ℂ ψ (ball 0 r)) (hb : ∀ z : ℂ, ‖z‖ < r → ‖ψ z‖ ≤ C) :
    ‖deriv ψ 0‖ ≤ C / r := by
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hb 0 (by simpa using hr))
  have key : ∀ ρ : ℝ, 0 < ρ → ρ < r → ‖deriv ψ 0‖ * ρ ≤ C := by
    intro ρ hρ hρr
    have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 r := closedBall_subset_ball hρr
    have h1 : ‖deriv ψ 0‖ ≤ C / ρ :=
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ (hd.diffContOnCl_ball hsub)
        (fun z hz => hb z (by rw [mem_sphere_zero_iff_norm] at hz; rw [hz]; exact hρr))
    rwa [le_div_iff₀ hρ] at h1
  rw [le_div_iff₀ hr]
  by_contra hlt
  push_neg at hlt
  have ha0 : 0 < ‖deriv ψ 0‖ := by
    by_contra h0
    have h00 : ‖deriv ψ 0‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
    rw [h00] at hlt
    linarith
  have hρ1 : 0 < (C / ‖deriv ψ 0‖ + r) / 2 := by positivity
  have hCa : C / ‖deriv ψ 0‖ < r := by
    rw [div_lt_iff₀ ha0]
    linarith
  have hρ2 : (C / ‖deriv ψ 0‖ + r) / 2 < r := by linarith
  have h3 := key _ hρ1 hρ2
  have h4 : ‖deriv ψ 0‖ * ((C / ‖deriv ψ 0‖ + r) / 2) = (C + ‖deriv ψ 0‖ * r) / 2 := by
    field_simp
  rw [h4] at h3
  linarith

/-- Second-order Schwarz bound for the increment of a bounded holomorphic function. -/
theorem increment_bound (ψ : ℂ → ℂ) (r C : ℝ) (hr : 0 < r)
    (hd : DifferentiableOn ℂ ψ (ball 0 r)) (hb : ∀ z : ℂ, ‖z‖ < r → ‖ψ z‖ ≤ C)
    (k : ℂ) (hk : ‖k‖ < r) :
    ‖ψ k - ψ 0‖ ≤ ‖k‖ * (C / r + 3 * C / r ^ 2 * ‖k‖) := by
  have hr0 : ‖(0 : ℂ)‖ < r := by simpa using hr
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hb 0 hr0)
  have hda : DifferentiableAt ℂ ψ 0 := hd.differentiableAt (ball_mem_nhds 0 hr)
  have hD : ‖deriv ψ 0‖ ≤ C / r := cauchy_open ψ r C hr hd hb
  have hφd : DifferentiableOn ℂ (fun z : ℂ => ψ z - z * deriv ψ 0) (ball 0 r) :=
    hd.sub (differentiableOn_id.mul_const _)
  have hmaps : Set.MapsTo (fun z : ℂ => ψ z - z * deriv ψ 0) (ball 0 r)
      (closedBall ((fun z : ℂ => ψ z - z * deriv ψ 0) 0) (3 * C)) := by
    intro z hz
    have hz' : ‖z‖ < r := mem_ball_zero_iff.mp hz
    rw [mem_closedBall, dist_eq_norm]
    have e : (fun z : ℂ => ψ z - z * deriv ψ 0) z - (fun z : ℂ => ψ z - z * deriv ψ 0) 0 =
        (ψ z - ψ 0) - z * deriv ψ 0 := by
      simp only [zero_mul, sub_zero]
      ring
    rw [e]
    have b1 : ‖ψ z - ψ 0‖ ≤ C + C := (norm_sub_le _ _).trans (add_le_add (hb z hz') (hb 0 hr0))
    have b2 : ‖z * deriv ψ 0‖ ≤ r * (C / r) := by
      rw [norm_mul]
      exact mul_le_mul hz'.le hD (norm_nonneg _) hr.le
    have b3 : r * (C / r) = C := by field_simp
    calc ‖(ψ z - ψ 0) - z * deriv ψ 0‖ ≤ ‖ψ z - ψ 0‖ + ‖z * deriv ψ 0‖ := norm_sub_le _ _
      _ ≤ (C + C) + C := by rw [b3] at b2; exact add_le_add b1 b2
      _ = 3 * C := by ring
  have hlittle : (fun z : ℂ => (fun z : ℂ => ψ z - z * deriv ψ 0) z -
      (fun z : ℂ => ψ z - z * deriv ψ 0) 0) =o[𝓝 0] (fun w : ℂ => ‖w - 0‖ ^ 1) := by
    have h := hda.hasDerivAt.isLittleO
    have e : (fun z : ℂ => (fun z : ℂ => ψ z - z * deriv ψ 0) z -
        (fun z : ℂ => ψ z - z * deriv ψ 0) 0) =
        fun x' : ℂ => ψ x' - ψ 0 - (x' - 0) • deriv ψ 0 := by
      funext z
      simp only [zero_mul, sub_zero, smul_eq_mul]
      ring
    rw [e]
    simp only [pow_one]
    exact h.norm_right
  have hS := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := 1) hφd hmaps hlittle
    (mem_ball_zero_iff.mpr hk)
  rw [dist_eq_norm, dist_zero_right] at hS
  simp only [zero_mul, sub_zero] at hS
  have e2 : ψ k - ψ 0 = (ψ k - k * deriv ψ 0 - ψ 0) + k * deriv ψ 0 := by ring
  have b4 : ‖k * deriv ψ 0‖ ≤ ‖k‖ * (C / r) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hD (norm_nonneg _)
  calc ‖ψ k - ψ 0‖ = ‖(ψ k - k * deriv ψ 0 - ψ 0) + k * deriv ψ 0‖ := congrArg norm e2
    _ ≤ ‖ψ k - k * deriv ψ 0 - ψ 0‖ + ‖k * deriv ψ 0‖ := norm_add_le _ _
    _ ≤ 3 * C * (‖k‖ / r) ^ (1 + 1) + ‖k‖ * (C / r) := add_le_add hS b4
    _ = ‖k‖ * (C / r + 3 * C / r ^ 2 * ‖k‖) := by
      have hrne : r ≠ 0 := hr.ne'
      rw [show (1 + 1 : ℕ) = 2 from rfl, div_pow]
      field_simp
      ring

/-- Sharp mixed Cauchy estimate for a bounded separately holomorphic function. -/
theorem mixed (f : ℂ → ℂ → ℂ) (r C : ℝ) (hr : 0 < r) (hC : 0 ≤ C)
    (h1 : ∀ v : ℂ, ‖v‖ < r → DifferentiableOn ℂ (fun u : ℂ => f u v) (ball 0 r))
    (h2 : ∀ u : ℂ, ‖u‖ < r → DifferentiableOn ℂ (fun v : ℂ => f u v) (ball 0 r))
    (hb : ∀ u v : ℂ, ‖u‖ < r → ‖v‖ < r → ‖f u v‖ ≤ C) :
    ‖deriv (fun v : ℂ => deriv (fun u : ℂ => f u v) 0) 0‖ ≤ C / r ^ 2 := by
  have hr0 : ‖(0 : ℂ)‖ < r := by simpa using hr
  by_cases hdiff : DifferentiableAt ℂ (fun v : ℂ => deriv (fun u : ℂ => f u v) 0) 0
  swap
  · rw [deriv_zero_of_not_differentiableAt hdiff, norm_zero]
    positivity
  have hT' : Tendsto (fun k => ‖slope (fun v : ℂ => deriv (fun u : ℂ => f u v) 0) 0 k‖)
      (𝓝[≠] 0) (𝓝 ‖deriv (fun v : ℂ => deriv (fun u : ℂ => f u v) 0) 0‖) :=
    hdiff.hasDerivAt.tendsto_slope.norm
  have hcont : Continuous (fun k : ℂ => (C / r + 3 * C / r ^ 2 * ‖k‖) / r) := by fun_prop
  have hR : Tendsto (fun k : ℂ => (C / r + 3 * C / r ^ 2 * ‖k‖) / r) (𝓝[≠] 0)
      (𝓝 ((C / r + 3 * C / r ^ 2 * ‖(0 : ℂ)‖) / r)) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ k in 𝓝[≠] (0 : ℂ),
      ‖slope (fun v : ℂ => deriv (fun u : ℂ => f u v) 0) 0 k‖ ≤
        (C / r + 3 * C / r ^ 2 * ‖k‖) / r := by
    have hball : ∀ᶠ k in 𝓝[≠] (0 : ℂ), k ∈ ball (0 : ℂ) r :=
      eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds 0 hr)
    filter_upwards [hball, self_mem_nhdsWithin] with k hk hk0
    have hkr : ‖k‖ < r := mem_ball_zero_iff.mp hk
    have hk0' : k ≠ 0 := hk0
    have hdk : DifferentiableAt ℂ (fun u : ℂ => f u k) 0 :=
      (h1 k hkr).differentiableAt (ball_mem_nhds 0 hr)
    have hd0 : DifferentiableAt ℂ (fun u : ℂ => f u 0) 0 :=
      (h1 0 hr0).differentiableAt (ball_mem_nhds 0 hr)
    have hslope : slope (fun v : ℂ => deriv (fun u : ℂ => f u v) 0) 0 k =
        deriv (fun u : ℂ => (f u k - f u 0) / k) 0 := by
      simp only [slope_def_field, sub_zero]
      rw [deriv_div_const, deriv_fun_sub hdk hd0]
    rw [hslope]
    refine cauchy_open _ r _ hr (((h1 k hkr).sub (h1 0 hr0)).div_const k) ?_
    intro u hu
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hk0')]
    have hinc := increment_bound (fun v : ℂ => f u v) r C hr (h2 u hu)
      (fun z hz => hb u z hu hz) k hkr
    linarith [mul_comm ‖k‖ (C / r + 3 * C / r ^ 2 * ‖k‖)]
  have hfin := le_of_tendsto_of_tendsto hT' hR hev
  simp only [norm_zero, mul_zero, add_zero] at hfin
  calc ‖deriv (fun v : ℂ => deriv (fun u : ℂ => f u v) 0) 0‖ ≤ C / r / r := hfin
    _ = C / r ^ 2 := by
      field_simp

end Conjectures.Goldbach.AlpogeRouteRatiosAdaptiveMixedRadiusAux

theorem Conjectures.Goldbach.AlpogeRouteRatiosAdaptiveMixedRadius : (∀ (f : ℂ → ℂ → ℂ) (q η ω ε C : ℝ),
  3 ≤ q → 0 < η → 0 ≤ ω → ω ≤ 1/2 → 0 ≤ ε → 0 ≤ C →
  let r : ℝ := η/4
  (∀ v : ℂ, ‖v‖ < r →
    DifferentiableOn ℂ (fun u : ℂ => f u v) (Metric.ball 0 r)) →
  (∀ u : ℂ, ‖u‖ < r →
    DifferentiableOn ℂ (fun v : ℂ => f u v) (Metric.ball 0 r)) →
  (∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
    ∀ (u v : ℂ), ‖u‖ < ρ → ‖v‖ < ρ →
      ‖f u v‖ ≤ C*q^(1-ω+84*(η+ρ)+ε)) →
  ‖deriv (fun v : ℂ => deriv (fun u : ℂ => f u v) 0) 0‖ ≤
    Real.exp 2 * C * q^(1-ω+84*η+ε) * max ((4/η)^2) ((42*Real.log q)^2)) := by
  intro f q η ω ε C hq hη hω hω2 hε hC r h1 h2 hb
  have hq0 : (0 : ℝ) < q := by linarith
  have hL : 0 < Real.log q := Real.log_pos (by linarith)
  have hqa : 0 ≤ q ^ (1 - ω + 84 * η + ε) := (Real.rpow_pos_of_pos hq0 _).le
  have hpre : 0 ≤ Real.exp 2 * C * q ^ (1 - ω + 84 * η + ε) :=
    mul_nonneg (mul_nonneg (Real.exp_pos 2).le hC) hqa
  have step : ∀ ρ : ℝ, 0 < ρ → ρ ≤ η / 4 → 84 * ρ * Real.log q ≤ 2 →
      ‖deriv (fun v : ℂ => deriv (fun u : ℂ => f u v) 0) 0‖ ≤
        Real.exp 2 * C * q ^ (1 - ω + 84 * η + ε) * (1 / ρ) ^ 2 := by
    intro ρ hρ hρr hρL
    have hsub : Metric.ball (0 : ℂ) ρ ⊆ Metric.ball 0 r := Metric.ball_subset_ball hρr
    have hmix := Conjectures.Goldbach.AlpogeRouteRatiosAdaptiveMixedRadiusAux.mixed f ρ
      (C * q ^ (1 - ω + 84 * (η + ρ) + ε)) hρ (mul_nonneg hC (Real.rpow_nonneg hq0.le _))
      (fun v hv => (h1 v (lt_of_lt_of_le hv hρr)).mono hsub)
      (fun u hu => (h2 u (lt_of_lt_of_le hu hρr)).mono hsub)
      (fun u v hu hv => hb ρ hρ hρr u v hu hv)
    have e1 : q ^ (1 - ω + 84 * (η + ρ) + ε) = q ^ (1 - ω + 84 * η + ε) * q ^ (84 * ρ) := by
      rw [← Real.rpow_add hq0]
      congr 1
      ring
    have e2 : q ^ (84 * ρ) ≤ Real.exp 2 := by
      rw [Real.rpow_def_of_pos hq0]
      exact Real.exp_le_exp.mpr (by linarith)
    have hρne : ρ ≠ 0 := hρ.ne'
    calc ‖deriv (fun v : ℂ => deriv (fun u : ℂ => f u v) 0) 0‖
        ≤ C * q ^ (1 - ω + 84 * (η + ρ) + ε) / ρ ^ 2 := hmix
      _ = C * q ^ (1 - ω + 84 * η + ε) * q ^ (84 * ρ) * (1 / ρ) ^ 2 := by
        rw [e1]
        field_simp
      _ ≤ C * q ^ (1 - ω + 84 * η + ε) * Real.exp 2 * (1 / ρ) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 (mul_nonneg hC hqa))
          (sq_nonneg _)
      _ = Real.exp 2 * C * q ^ (1 - ω + 84 * η + ε) * (1 / ρ) ^ 2 := by ring
  have h42 : (0 : ℝ) < 42 * Real.log q := by positivity
  by_cases hcase : η / 4 ≤ 1 / (42 * Real.log q)
  · have hρL : 84 * (η / 4) * Real.log q ≤ 2 := by
      have h := (le_div_iff₀ h42).mp hcase
      linarith
    have h := step (η / 4) (by positivity) le_rfl hρL
    rw [one_div_div] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hpre)
  · have hcase' : 1 / (42 * Real.log q) < η / 4 := not_le.mp hcase
    have hρL : 84 * (1 / (42 * Real.log q)) * Real.log q ≤ 2 := by
      have hLne : Real.log q ≠ 0 := hL.ne'
      have e : 84 * (1 / (42 * Real.log q)) * Real.log q = 2 := by
        field_simp
        norm_num
      exact e.le
    have h := step (1 / (42 * Real.log q)) (by positivity) hcase'.le hρL
    rw [one_div_one_div] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hpre)
