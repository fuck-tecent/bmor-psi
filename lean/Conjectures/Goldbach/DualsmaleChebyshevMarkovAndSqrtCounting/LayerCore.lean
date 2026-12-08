import Mathlib
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.BasicCore
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.HomCauchy
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.BlaschkeCt
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.HalfPlane
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.TangentCont

section

/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/Section2Discharge.lean.
This version selects dependencies, reorganizes declarations and updates them for version 4.36.
-/

noncomputable section

namespace DualSmale.Proofs
open DualSmale Polynomial Complex Filter Metric Set Topology
open scoped Topology BigOperators Classical

set_option maxHeartbeats 600000 in
lemma section2_layer_mu_bij {v : ℂ} (hv_ne : v ≠ 0) {s T U₀ : ℝ}
    (hs_pos : 0 < s) (hT_pos : 0 < T) (hU₀_pos : 0 < U₀) :
    let W_targ : ℂ → ℂ := fun z => (s : ℂ) * v / z - (1 / 2 : ℂ)
    let D_half : Set ℂ := {z ∈ tangentDisc v s | ‖W_targ z‖ < T}
    let μ : ℂ → ℂ := fun z => (halfDiscU T (W_targ z) - (U₀ : ℂ)) / (halfDiscU T (W_targ z) + (U₀ : ℂ))
    let μ_inv : ℂ → ℂ := fun ζ => (s : ℂ) * v / (halfDiscUInv T ((U₀ : ℂ) * (1 + ζ) / (1 - ζ)) + (1 / 2 : ℂ))
    DifferentiableOn ℂ μ D_half ∧ BijOn μ D_half (Metric.ball 0 1) ∧
    ContinuousOn μ_inv (Metric.ball 0 1) ∧
    (∀ ζ ∈ Metric.ball (0 : ℂ) 1, μ_inv ζ ∈ D_half) ∧
    (∀ z ∈ D_half, μ_inv (μ z) = z) := by
  intro W_targ D_half μ μ_inv
  have hD_ne0 : ∀ z ∈ D_half, z ≠ 0 := by
    intro z hz h0
    have h1 : ‖z - (s : ℂ) * v‖ < s * ‖v‖ := hz.1
    rw [h0, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at h1
    exact lt_irrefl _ h1
  obtain ⟨hU_diff, hUinv_diff, hU_bij, hU_left, hU_right⟩ := halfDiscU_bijOn_rhp hT_pos
  set H_T : Set ℂ := {W : ℂ | 0 < W.re ∧ ‖W‖ < T}
  let κ : ℂ → ℂ := fun u => (u - (U₀ : ℂ)) / (u + (U₀ : ℂ))
  let κ_inv : ℂ → ℂ := fun ζ => (U₀ : ℂ) * (1 + ζ) / (1 - ζ)
  have hκ_den : ∀ u ∈ rightHalfPlane, u + (U₀ : ℂ) ≠ 0 := by
    intro u hu h0; have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this; linarith [show 0 < u.re from hu]
  have hκ_maps : ∀ u ∈ rightHalfPlane, κ u ∈ Metric.ball (0 : ℂ) 1 := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [κ]
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hκ_den u hu))]
    have hdiff : ‖u + (U₀ : ℂ)‖ ^ 2 - ‖u - (U₀ : ℂ)‖ ^ 2 = 4 * u.re * U₀ := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    have hu_re : 0 < u.re := hu
    have hpos : 0 < 4 * u.re * U₀ := by positivity
    nlinarith [norm_nonneg (u + (U₀ : ℂ)), norm_nonneg (u - (U₀ : ℂ))]
  have hκ_inv_den : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 1 - ζ ≠ 0 := by
    intro ζ hζ h0; have : ζ = 1 := (sub_eq_zero.mp h0).symm
    rw [this, Metric.mem_ball, dist_zero_right, norm_one] at hζ; exact lt_irrefl 1 hζ
  have hκ_inv_maps : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, κ_inv ζ ∈ rightHalfPlane := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    have hne := hκ_inv_den ζ hζ
    have hre : ((1 + ζ) / (1 - ζ)).re = (1 - ‖ζ‖ ^ 2) / ‖1 - ζ‖ ^ 2 := by
      rw [Complex.div_re, Complex.normSq_eq_norm_sq]
      have hnum : (1 + ζ).re * (1 - ζ).re + (1 + ζ).im * (1 - ζ).im = 1 - ‖ζ‖ ^ 2 := by
        have hζ2 : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by
          have := Complex.normSq_eq_norm_sq ζ; rw [Complex.normSq_apply] at this; linarith
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im]; linarith
      rw [← add_div, hnum]
    change 0 < (κ_inv ζ).re
    dsimp [κ_inv]
    rw [mul_div_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre]
    exact mul_pos hU₀_pos (div_pos (by nlinarith [norm_nonneg ζ]) (sq_pos_of_pos (norm_pos_iff.mpr hne)))
  have hκ_left : ∀ u ∈ rightHalfPlane, κ_inv (κ u) = u := by
    intro u hu
    have hd := hκ_den u hu
    have hU0c : (U₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hU₀_pos)
    dsimp [κ_inv, κ]
    have h1 : 1 + (u - (U₀ : ℂ)) / (u + (U₀ : ℂ)) = 2 * u / (u + (U₀ : ℂ)) := by field_simp [hd]; ring
    have h2 : 1 - (u - (U₀ : ℂ)) / (u + (U₀ : ℂ)) = 2 * (U₀ : ℂ) / (u + (U₀ : ℂ)) := by field_simp [hd]; ring
    rw [h1, h2]; field_simp [hd, hU0c]
  have hκ_right : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, κ (κ_inv ζ) = ζ := by
    intro ζ hζ
    have hd := hκ_inv_den ζ hζ
    have hU0c : (U₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hU₀_pos)
    dsimp [κ_inv, κ]
    have h1 : (U₀ : ℂ) * (1 + ζ) / (1 - ζ) - (U₀ : ℂ) = 2 * (U₀ : ℂ) * ζ / (1 - ζ) := by field_simp [hd]; ring
    have h2 : (U₀ : ℂ) * (1 + ζ) / (1 - ζ) + (U₀ : ℂ) = 2 * (U₀ : ℂ) / (1 - ζ) := by field_simp [hd]; ring
    rw [h1, h2]; field_simp [hd, hU0c]
  have hW_maps_HT : ∀ z ∈ D_half, W_targ z ∈ H_T := fun z hz =>
    ⟨(mem_tangentDisc_iff_re_pos hs_pos (hD_ne0 z hz)).mp hz.1, hz.2⟩
  have hμ_diff : DifferentiableOn ℂ μ D_half := by
    intro z hz
    have hW_at : DifferentiableAt ℂ W_targ z :=
      ((differentiableAt_const _).div differentiableAt_id (hD_ne0 z hz)).sub (differentiableAt_const _)
    have hHT_open : IsOpen H_T := by
      change IsOpen ({z : ℂ | 0 < z.re} ∩ {z : ℂ | ‖z‖ < T})
      exact (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_norm continuous_const)
    have hU_at : DifferentiableAt ℂ (halfDiscU T) (W_targ z) :=
      hU_diff.differentiableAt (hHT_open.mem_nhds (hW_maps_HT z hz))
    have hu_rhp : halfDiscU T (W_targ z) ∈ rightHalfPlane := hU_bij.mapsTo (hW_maps_HT z hz)
    have hκ_at : DifferentiableAt ℂ κ (halfDiscU T (W_targ z)) :=
      (differentiableAt_id.sub (differentiableAt_const _)).div
        (differentiableAt_id.add (differentiableAt_const _)) (hκ_den _ hu_rhp)
    exact ((hκ_at.comp _ hU_at).comp z hW_at).differentiableWithinAt
  have hμ_inv_mem : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, μ_inv ζ ∈ D_half := by
    intro ζ hζ
    have hW_mem : halfDiscUInv T (κ_inv ζ) ∈ H_T := by
      obtain ⟨W, hW_HT, hUW⟩ := hU_bij.surjOn (hκ_inv_maps ζ hζ)
      rwa [← hUW, hU_left W hW_HT]
    have hW12_ne : halfDiscUInv T (κ_inv ζ) + (1 / 2 : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0
      rw [Complex.add_re, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num, Complex.zero_re] at this; linarith [hW_mem.1]
    have hz_ne : μ_inv ζ ≠ 0 := div_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)) hv_ne) hW12_ne
    have hW_id : W_targ (μ_inv ζ) = halfDiscUInv T (κ_inv ζ) := by
      dsimp [W_targ, μ_inv]
      have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
      field_simp [hsc, hv_ne, hW12_ne]; ring
    exact ⟨(mem_tangentDisc_iff_re_pos hs_pos hz_ne).mpr (by rw [← hW_id] at hW_mem; exact hW_mem.1),
      by rw [← hW_id] at hW_mem; exact hW_mem.2⟩
  have hμ_inv_cont : ContinuousOn μ_inv (Metric.ball 0 1) := by
    intro ζ hζ
    have hκi_c : ContinuousAt κ_inv ζ := by
      have hnum : ContinuousAt (fun z : ℂ => (U₀ : ℂ) * (1 + z)) ζ := by fun_prop
      have hden : ContinuousAt (fun z : ℂ => 1 - z) ζ := by fun_prop
      exact hnum.div hden (hκ_inv_den ζ hζ)
    have hUi_c : ContinuousAt (halfDiscUInv T) (κ_inv ζ) :=
      (hUinv_diff.differentiableAt (isOpen_rightHalfPlane.mem_nhds (hκ_inv_maps ζ hζ))).continuousAt
    have hW_re : 0 < (halfDiscUInv T (κ_inv ζ)).re := by
      obtain ⟨W, hW_HT, hUW⟩ := hU_bij.surjOn (hκ_inv_maps ζ hζ)
      rw [← hUW, hU_left W hW_HT]; exact hW_HT.1
    have hden_ne : halfDiscUInv T (κ_inv ζ) + (1 / 2 : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0
      rw [Complex.add_re, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num, Complex.zero_re] at this; linarith
    exact (continuousAt_const.div ((hUi_c.comp hκi_c).add continuousAt_const) hden_ne).continuousWithinAt
  have hμ_left : ∀ z ∈ D_half, μ_inv (μ z) = z := by
    intro z hz
    change (s : ℂ) * v / (halfDiscUInv T (κ_inv (κ (halfDiscU T (W_targ z)))) + (1 / 2 : ℂ)) = z
    rw [hκ_left _ (hU_bij.mapsTo (hW_maps_HT z hz)), hU_left _ (hW_maps_HT z hz)]
    dsimp [W_targ]
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
    have hz_ne := hD_ne0 z hz
    have h1 : (s : ℂ) * v / z - (1 / 2 : ℂ) + (1 / 2 : ℂ) = (s : ℂ) * v / z := by ring
    rw [h1]; field_simp [hsc, hv_ne, hz_ne]
  have hμ_right : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, μ (μ_inv ζ) = ζ := by
    intro ζ hζ
    have hW_mem : halfDiscUInv T (κ_inv ζ) ∈ H_T := by
      obtain ⟨W, hW_HT, hUW⟩ := hU_bij.surjOn (hκ_inv_maps ζ hζ)
      rwa [← hUW, hU_left W hW_HT]
    have hW12_ne : halfDiscUInv T (κ_inv ζ) + (1 / 2 : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0
      rw [Complex.add_re, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num, Complex.zero_re] at this; linarith [hW_mem.1]
    have hW_id : W_targ (μ_inv ζ) = halfDiscUInv T (κ_inv ζ) := by
      dsimp [W_targ, μ_inv]
      have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
      field_simp [hsc, hv_ne, hW12_ne]; ring
    change κ (halfDiscU T (W_targ (μ_inv ζ))) = ζ
    rw [hW_id, hU_right _ (hκ_inv_maps ζ hζ), hκ_right ζ hζ]
  have hμ_bij : BijOn μ D_half (Metric.ball 0 1) :=
    ⟨fun z hz => hκ_maps _ (hU_bij.mapsTo (hW_maps_HT z hz)),
     fun z₁ hz₁ z₂ hz₂ heq => by rw [← hμ_left z₁ hz₁, ← hμ_left z₂ hz₂, heq],
     fun ζ hζ => ⟨μ_inv ζ, hμ_inv_mem ζ hζ, hμ_right ζ hζ⟩⟩
  exact ⟨hμ_diff, hμ_bij, hμ_inv_cont, hμ_inv_mem, hμ_left⟩

lemma section2_layer_lift_gamma {P : ℂ[X]}
    {f : ℂ → ℂ} {ρ : ℝ} {v c₁ : ℂ}
    (hinv : IsFirstInverseBranch P f ρ) (hsing : IsFirstSingularTarget P f ρ v c₁)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hs_gt : 1 / 2 < ratPosS r) (hσ0 : 0 < ratPosSigma r) (hσ1 : ratPosSigma r < 1)
    (hU_sigma : (1 / ratPosLowerT r - ratPosLowerT r / ratPosUpperT r ^ 2 -
      (1 / ratPosW r - ratPosW r / ratPosUpperT r ^ 2)) /
      (1 / ratPosLowerT r - ratPosLowerT r / ratPosUpperT r ^ 2 +
      (1 / ratPosW r - ratPosW r / ratPosUpperT r ^ 2)) = ratPosSigma r)
    (hc₁_D : P.eval c₁ ∈ {z ∈ tangentDisc v (ratPosS r) | ‖(ratPosS r : ℂ) * v / z - (1 / 2 : ℂ)‖ < ratPosUpperT r})
    (hV_noHoles : HasNoHoles (connectedComponentIn (P.eval ⁻¹' {z ∈ tangentDisc v (ratPosS r) |
      ‖(ratPosS r : ℂ) * v / z - (1 / 2 : ℂ)‖ < ratPosUpperT r}) c₁)) :
    let s : ℝ := ratPosS r
    let T : ℝ := ratPosUpperT r
    let w : ℝ := ratPosW r
    let σ : ℝ := ratPosSigma r
    let U₀ : ℝ := 1 / w - w / T ^ 2
    let W_targ : ℂ → ℂ := fun z => (s : ℂ) * v / z - (1 / 2 : ℂ)
    let D_half : Set ℂ := {z ∈ tangentDisc v s | ‖W_targ z‖ < T}
    let V_half : Set ℂ := connectedComponentIn (P.eval ⁻¹' D_half) c₁
    let μ : ℂ → ℂ := fun z => (halfDiscU T (W_targ z) - (U₀ : ℂ)) / (halfDiscU T (W_targ z) + (U₀ : ℂ))
    let zstar : ℂ := f ((r : ℂ) * v)
    zstar ∈ V_half ∧ μ (P.eval zstar) = 0 ∧
    ∃ γ₀ : ℝ → ℂ,
      ContinuousOn γ₀ (Ico 0 1) ∧
      (∀ τ ∈ Ico (0 : ℝ) 1, γ₀ τ ∈ V_half) ∧
      γ₀ 0 = zstar ∧
      (∀ τ ∈ Ico (0 : ℝ) 1, μ (P.eval (γ₀ τ)) = (τ : ℂ) * (σ : ℂ)) ∧
      Tendsto γ₀ (𝓝[<] 1) (𝓝 c₁) := by
  intro s T w σ U₀ W_targ D_half V_half μ zstar
  let t : ℝ := ratPosLowerT r
  have hρ : 0 < ρ := hinv.1
  have hv_norm : ‖v‖ = ρ := hsing.1
  have hv_pos : 0 < ‖v‖ := hv_norm.symm ▸ hρ
  have hv_ne : v ≠ 0 := norm_pos_iff.mp hv_pos
  have hs_pos : 0 < s := by linarith
  have ht_pos : 0 < t := by dsimp [t, ratPosLowerT]; linarith
  have hw_gt_t : t < w := by
    dsimp [t, w, ratPosLowerT, ratPosW]
    have : s < s / r := (lt_div_iff₀ hr0).mpr (by nlinarith)
    linarith
  have hT_gt_w : w < T := by
    dsimp [w, T, ratPosW, ratPosUpperT]
    have hr_sq : r ^ 2 < r := by nlinarith [hr0, hr1]
    have : s / r < s / r ^ 2 := by rw [div_lt_div_iff₀ hr0 (sq_pos_of_pos hr0)]; exact mul_lt_mul_of_pos_left hr_sq hs_pos
    linarith
  have hT_pos : 0 < T := lt_trans (lt_trans ht_pos hw_gt_t) hT_gt_w
  have hw_pos : 0 < w := lt_trans ht_pos hw_gt_t
  set U₁ : ℝ := 1 / t - t / T ^ 2
  have hU₀_pos : 0 < U₀ := by dsimp [U₀]; rw [sub_pos, div_lt_div_iff₀ (sq_pos_of_pos hT_pos) hw_pos]; nlinarith
  have hU₁_pos : 0 < U₁ := by dsimp [U₁]; rw [sub_pos, div_lt_div_iff₀ (sq_pos_of_pos hT_pos) ht_pos]; nlinarith
  obtain ⟨hU_diff, hUinv_diff, hU_bij, hU_left, hU_right⟩ := halfDiscU_bijOn_rhp hT_pos
  set H_T : Set ℂ := {W : ℂ | 0 < W.re ∧ ‖W‖ < T}
  let κ : ℂ → ℂ := fun u => (u - (U₀ : ℂ)) / (u + (U₀ : ℂ))
  -- Step 4: Radial lift along `[r, 1)` inside `V_half`!
  have hrad_Vhalf : ∀ a ∈ Ico r 1, f ((a : ℂ) * v) ∈ V_half := by
    have hball_m : ∀ a ∈ Ico r 1, (a : ℂ) * v ∈ Metric.ball (0 : ℂ) ρ := fun a ha => by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [ha.1]), hv_norm]; nlinarith [ha.2, hρ]
    have hpre : ∀ a ∈ Ico r 1, f ((a : ℂ) * v) ∈ P.eval ⁻¹' D_half := fun a ha => by
      change P.eval (f ((a : ℂ) * v)) ∈ D_half
      rw [hinv.2.2.2.1 _ (hball_m a ha)]
      have ha_pos : 0 < a := lt_of_lt_of_le hr0 ha.1
      have hWa : W_targ ((a : ℂ) * v) = ((s / a - 1 / 2 : ℝ) : ℂ) := by
        dsimp [W_targ]; push_cast
        rw [show (s : ℂ) * v / ((a : ℂ) * v) = (s : ℂ) / (a : ℂ) by field_simp [hv_ne, Complex.ofReal_ne_zero.mpr (ne_of_gt ha_pos)]]
      have hWa_pos : 0 < s / a - 1 / 2 := by
        have : s < s / a := (lt_div_iff₀ ha_pos).mpr (by nlinarith [ha.2])
        linarith
      have hWa_lt_T : s / a - 1 / 2 < T := by
        dsimp [T, ratPosUpperT]
        have : s / a ≤ s / r := div_le_div_of_nonneg_left (le_of_lt hs_pos) hr0 ha.1
        have hr_sq : r ^ 2 < r := by nlinarith [hr0, hr1]
        have : s / r < s / r ^ 2 := by rw [div_lt_div_iff₀ hr0 (sq_pos_of_pos hr0)]; exact mul_lt_mul_of_pos_left hr_sq hs_pos
        linarith
      refine ⟨?_, ?_⟩
      · change ‖(a : ℂ) * v - (s : ℂ) * v‖ < s * ‖v‖
        have : (a : ℂ) * v - (s : ℂ) * v = ((a - s : ℝ) : ℂ) * v := by push_cast; ring
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_lt_mul_of_pos_right (abs_lt.mpr ⟨by linarith, by linarith [ha.2]⟩) hv_pos
      · rw [hWa, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hWa_pos)]
        exact hWa_lt_T
    have hcont : ContinuousOn (fun a : ℝ => f ((a : ℂ) * v)) (Ico r 1) :=
      hinv.2.1.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hball_m
    obtain ⟨a₀, ha₀_mem, ha₀_V⟩ : ∃ a₀ ∈ Ico r 1, f ((a₀ : ℂ) * v) ∈ V_half := by
      have hev := hsing.2.2.2.eventually (hV_noHoles.1.mem_nhds (mem_connectedComponentIn hc₁_D))
      obtain ⟨a, ha1, ha_ev⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
      let a₀ : ℝ := (max a r + 1) / 2
      have hmax_lt : max a r < 1 := max_lt ha1 hr1
      exact ⟨a₀, ⟨by dsimp [a₀]; linarith [le_max_right a r], by dsimp [a₀]; linarith⟩,
        ha_ev ⟨by dsimp [a₀]; linarith [le_max_left a r], by dsimp [a₀]; linarith⟩⟩
    have hcomp_eq : connectedComponentIn (P.eval ⁻¹' D_half) (f ((a₀ : ℂ) * v)) = V_half :=
      (connectedComponentIn_eq ha₀_V).symm
    intro a ha
    rw [← hcomp_eq]
    exact ((convex_Ico r 1).isPreconnected.image _ hcont).subset_connectedComponentIn ⟨a₀, ha₀_mem, rfl⟩
      (by rintro _ ⟨u, hu, rfl⟩; exact hpre u hu) ⟨a, ha, rfl⟩
  have hzstar_V : zstar ∈ V_half := hrad_Vhalf r ⟨le_rfl, hr1⟩
  have hμ_zstar : μ (P.eval zstar) = 0 := by
    have hPz : P.eval zstar = (r : ℂ) * v := hinv.2.2.2.1 _ (by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hr0), hv_norm]; nlinarith)
    have hWr : W_targ ((r : ℂ) * v) = (w : ℂ) := by
      dsimp [W_targ, w, ratPosW]; push_cast
      rw [show (s : ℂ) * v / ((r : ℂ) * v) = (s : ℂ) / (r : ℂ) by field_simp [hv_ne, Complex.ofReal_ne_zero.mpr (ne_of_gt hr0)]]
    have hUw : halfDiscU T (w : ℂ) = (U₀ : ℂ) := by dsimp [halfDiscU, U₀]; push_cast; ring
    dsimp [μ, κ]; rw [hPz, hWr, hUw, sub_self, zero_div]
  -- Explicit continuous lift `γ₀(τ) = f (λ(τ) * v)` with `μ(P(γ₀ τ)) = τ * σ` and `λ(τ) → 1⁻`!
  let y_fn : ℝ → ℝ := fun τ => U₀ * (1 + τ * σ) / (1 - τ * σ)
  let W_fnR : ℝ → ℝ := fun τ => (T ^ 2 / 2) * (Real.sqrt (y_fn τ ^ 2 + 4 / T ^ 2) - y_fn τ)
  let lam_fn : ℝ → ℝ := fun τ => s / (W_fnR τ + 1 / 2)
  let γ₀ : ℝ → ℂ := fun τ => f ((lam_fn τ : ℂ) * v)
  have hy_mem : ∀ τ ∈ Ico (0 : ℝ) 1, U₀ ≤ y_fn τ ∧ y_fn τ < U₁ := by
    intro τ hτ
    have hden_pos : 0 < 1 - τ * σ := by nlinarith [hτ.2, hσ0, hσ1]
    have h1mσ_pos : 0 < 1 - σ := by linarith
    have hU1_eq : U₀ * (1 + σ) / (1 - σ) = U₁ := by
      have hU_sigma' : (U₁ - U₀) / (U₁ + U₀) = σ := hU_sigma
      rw [← hU_sigma']
      have hden1 : U₁ + U₀ ≠ 0 := by linarith
      have hden2 : 1 - (U₁ - U₀) / (U₁ + U₀) = 2 * U₀ / (U₁ + U₀) := by field_simp [hden1]; ring
      have hnum : 1 + (U₁ - U₀) / (U₁ + U₀) = 2 * U₁ / (U₁ + U₀) := by field_simp [hden1]; ring
      rw [hnum, hden2]; field_simp [hden1, ne_of_gt hU₀_pos]
    refine ⟨?_, ?_⟩
    · dsimp [y_fn]; rw [le_div_iff₀ hden_pos]
      have h1 : 0 ≤ τ * σ := mul_nonneg hτ.1 (le_of_lt hσ0)
      nlinarith [hU₀_pos]
    · rw [← hU1_eq]; dsimp [y_fn]
      rw [div_lt_div_iff₀ hden_pos h1mσ_pos]
      have h1 : τ * σ < σ := mul_lt_of_lt_one_left hσ0 hτ.2
      nlinarith [hU₀_pos]
  have hW_inv_real : ∀ y : ℝ, 0 < y →
      halfDiscUInv T (y : ℂ) = (((T ^ 2 / 2) * (Real.sqrt (y ^ 2 + 4 / T ^ 2) - y) : ℝ) : ℂ) := by
    intro y hy
    have hD_pos : 0 < y ^ 2 + 4 / T ^ 2 := by positivity
    have hroot : Complex.exp (Complex.log ((y : ℂ) ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ)) / 2) =
        (Real.sqrt (y ^ 2 + 4 / T ^ 2) : ℂ) := by
      have h1 : (y : ℂ) ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ) = (((y ^ 2 + 4 / T ^ 2 : ℝ) : ℂ)) := by push_cast; ring
      rw [h1, ← Complex.ofReal_log (le_of_lt hD_pos)]
      have h2 : (Real.log (y ^ 2 + 4 / T ^ 2) : ℂ) / 2 = ((Real.log (y ^ 2 + 4 / T ^ 2) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h2, ← Complex.ofReal_exp]; congr 1
      rw [show Real.log (y ^ 2 + 4 / T ^ 2) / 2 = Real.log (y ^ 2 + 4 / T ^ 2) * (1 / 2) by ring,
        ← Real.rpow_def_of_pos hD_pos, ← Real.sqrt_eq_rpow]
    dsimp [halfDiscUInv]; rw [hroot]; push_cast; ring
  have hW_fnR_bounds : ∀ τ ∈ Ico (0 : ℝ) 1, t < W_fnR τ ∧ W_fnR τ ≤ w := by
    intro τ hτ
    have hy := hy_mem τ hτ
    have hy_pos : 0 < y_fn τ := lt_of_lt_of_le hU₀_pos hy.1
    have hW_pos : 0 < W_fnR τ := by
      dsimp [W_fnR]
      have hsq_gt : y_fn τ < Real.sqrt (y_fn τ ^ 2 + 4 / T ^ 2) := by
        calc y_fn τ = Real.sqrt (y_fn τ ^ 2) := (Real.sqrt_sq (le_of_lt hy_pos)).symm
          _ < Real.sqrt (y_fn τ ^ 2 + 4 / T ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (by positivity))
      exact mul_pos (by positivity) (sub_pos.mpr hsq_gt)
    have hU_eq : 1 / W_fnR τ - W_fnR τ / T ^ 2 = y_fn τ := by
      have hC := hU_right (y_fn τ : ℂ) (by change 0 < ((y_fn τ : ℂ)).re; simpa using hy_pos)
      rw [hW_inv_real (y_fn τ) hy_pos] at hC
      have hreal : halfDiscU T (W_fnR τ : ℂ) = (((1 / W_fnR τ - W_fnR τ / T ^ 2 : ℝ) : ℂ)) := by
        dsimp [halfDiscU]; push_cast; ring
      change halfDiscU T (W_fnR τ : ℂ) = (y_fn τ : ℂ) at hC
      rw [hreal] at hC
      exact Complex.ofReal_injective hC
    have hstrict_dec : ∀ a b : ℝ, 0 < a → 0 < b → 1 / a - a / T ^ 2 < 1 / b - b / T ^ 2 → b < a := by
      intro a b ha hb hlt
      by_contra hle; push Not at hle
      have h1 : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha hle
      have h2 : a / T ^ 2 ≤ b / T ^ 2 := div_le_div_of_nonneg_right hle (sq_nonneg T)
      linarith
    refine ⟨hstrict_dec (W_fnR τ) t hW_pos ht_pos (by rw [hU_eq]; exact hy.2), ?_⟩
    by_contra hgt; push Not at hgt
    have h1 : 1 / W_fnR τ < 1 / w := one_div_lt_one_div_of_lt hw_pos hgt
    have h2 : w / T ^ 2 < W_fnR τ / T ^ 2 := div_lt_div_of_pos_right hgt (sq_pos_of_pos hT_pos)
    have : y_fn τ < U₀ := by dsimp [U₀]; linarith
    linarith [hy.1]
  have hlam_fn_mem : ∀ τ ∈ Ico (0 : ℝ) 1, lam_fn τ ∈ Ico r 1 := by
    intro τ hτ
    have hWb := hW_fnR_bounds τ hτ
    have hW12_pos : 0 < W_fnR τ + 1 / 2 := by linarith
    refine ⟨?_, ?_⟩
    · dsimp [lam_fn]
      have h1 : s / (w + 1 / 2) ≤ s / (W_fnR τ + 1 / 2) :=
        div_le_div_of_nonneg_left (le_of_lt hs_pos) hW12_pos (by linarith [hWb.2])
      have h2 : s / (w + 1 / 2) = r := by
        dsimp [w, ratPosW]; field_simp [ne_of_gt hr0, ne_of_gt hs_pos]; ring
      linarith
    · dsimp [lam_fn]
      rw [div_lt_one hW12_pos]
      have : t + 1 / 2 = s := by dsimp [t, ratPosLowerT]; ring
      linarith [hWb.1]
  have hγ₀_V : ∀ τ ∈ Ico (0 : ℝ) 1, γ₀ τ ∈ V_half := fun τ hτ => hrad_Vhalf (lam_fn τ) (hlam_fn_mem τ hτ)
  have hy_cont : ContinuousOn y_fn (Ico 0 1) :=
    (continuousOn_const.mul (continuousOn_const.add (continuousOn_id.mul continuousOn_const))).div
      (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
      (fun τ hτ => by
        change 1 - τ * σ ≠ 0
        apply ne_of_gt (sub_pos.mpr _)
        calc
          τ * σ < 1 * σ := mul_lt_mul_of_pos_right hτ.2 hσ0
          _ < 1 := by simpa only [one_mul] using hσ1)
  have hW_cont : ContinuousOn W_fnR (Ico 0 1) :=
    continuousOn_const.mul (((hy_cont.pow 2).add continuousOn_const).sqrt.sub hy_cont)
  have hlam_fn_cont : ContinuousOn lam_fn (Ico 0 1) :=
    continuousOn_const.div (hW_cont.add continuousOn_const)
      (fun τ hτ => by
        change W_fnR τ + 1 / 2 ≠ 0
        exact (add_pos ((lt_trans ht_pos (hW_fnR_bounds τ hτ).1)) (by norm_num)).ne')
  have hγ₀_cont : ContinuousOn γ₀ (Ico 0 1) := by
    refine hinv.2.1.continuousOn.comp
      ((Complex.continuous_ofReal.continuousOn.comp hlam_fn_cont (mapsTo_univ _ _)).mul continuousOn_const) ?_
    intro τ hτ
    have h1 := hlam_fn_mem τ hτ
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [h1.1]), hv_norm]; nlinarith [h1.2, hρ]
  have hγ₀_0 : γ₀ 0 = zstar := by
    have hy0 : y_fn 0 = U₀ := by dsimp [y_fn]; ring
    have hW0 : W_fnR 0 = w := by
      have hC := hW_inv_real U₀ hU₀_pos
      have hUw : halfDiscU T (w : ℂ) = (U₀ : ℂ) := by dsimp [halfDiscU, U₀]; push_cast; ring
      have hw_HT : (w : ℂ) ∈ H_T := ⟨by simpa using hw_pos, by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hw_pos)]; exact hT_gt_w⟩
      have hleft := hU_left (w : ℂ) hw_HT
      rw [hUw, hC] at hleft
      have hEq := Complex.ofReal_injective hleft
      simpa [W_fnR, hy0] using hEq
    have hlam0 : lam_fn 0 = r := by
      dsimp [lam_fn]; rw [hW0]; dsimp [w, ratPosW]; field_simp [ne_of_gt hr0, ne_of_gt hs_pos]; ring
    dsimp [γ₀, zstar]; rw [hlam0]
  have hγ₀_val : ∀ τ ∈ Ico (0 : ℝ) 1, μ (P.eval (γ₀ τ)) = (τ : ℂ) * (σ : ℂ) := by
    intro τ hτ
    have h1 := hlam_fn_mem τ hτ
    have hPγ : P.eval (γ₀ τ) = (lam_fn τ : ℂ) * v := hinv.2.2.2.1 _ (by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [h1.1]), hv_norm]; nlinarith [h1.2, hρ])
    have hWlam : W_targ ((lam_fn τ : ℂ) * v) = (W_fnR τ : ℂ) := by
      have hlam_fn_pos : 0 < lam_fn τ := lt_of_lt_of_le hr0 h1.1
      have hW12_ne : (W_fnR τ : ℂ) + (1 / 2 : ℂ) ≠ 0 := by
        intro h0; have hre := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.ofReal_re, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num, Complex.zero_re] at hre
        linarith [(hW_fnR_bounds τ hτ).1]
      dsimp [W_targ, lam_fn]
      push_cast
      field_simp [hv_ne, Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos), hW12_ne]
      ring
    have hy_pos : 0 < y_fn τ := lt_of_lt_of_le hU₀_pos (hy_mem τ hτ).1
    have hU_W : halfDiscU T (W_fnR τ : ℂ) = (y_fn τ : ℂ) := by
      rw [← hW_inv_real (y_fn τ) hy_pos]
      exact hU_right (y_fn τ : ℂ) (by change 0 < ((y_fn τ : ℂ)).re; simpa using hy_pos)
    dsimp [μ, κ]
    rw [hPγ, hWlam, hU_W]
    dsimp [y_fn]
    have hden_ne : (1 - (τ : ℂ) * (σ : ℂ)) ≠ 0 := by
      have : (1 - τ * σ : ℝ) ≠ 0 := by nlinarith [hτ.2, hσ0, hσ1]
      exact_mod_cast this
    have hU0c : (U₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hU₀_pos)
    push_cast
    field_simp [hden_ne, hU0c]
    ring
  have hγ₀_lim : Tendsto γ₀ (𝓝[<] 1) (𝓝 c₁) := by
    have hU1_eq : U₀ * (1 + σ) / (1 - σ) = U₁ := by
      have hU_sigma' : (U₁ - U₀) / (U₁ + U₀) = σ := hU_sigma
      rw [← hU_sigma']
      have hden1 : U₁ + U₀ ≠ 0 := by linarith
      have hden2 : 1 - (U₁ - U₀) / (U₁ + U₀) = 2 * U₀ / (U₁ + U₀) := by field_simp [hden1]; ring
      have hnum : 1 + (U₁ - U₀) / (U₁ + U₀) = 2 * U₁ / (U₁ + U₀) := by field_simp [hden1]; ring
      rw [hnum, hden2]; field_simp [hden1, ne_of_gt hU₀_pos]
    have hy_lim : Tendsto y_fn (𝓝[<] 1) (𝓝 U₁) := by
      have hc : ContinuousAt y_fn 1 :=
        (continuousAt_const.mul (continuousAt_const.add (continuousAt_id.mul continuousAt_const))).div
          (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) (by
            change 1 - 1 * σ ≠ 0
            simpa only [one_mul] using (sub_pos.mpr hσ1).ne')
      have hval : y_fn 1 = U₁ := by dsimp [y_fn]; simpa [one_mul] using hU1_eq
      exact (hval ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
    have hW_lim : Tendsto W_fnR (𝓝[<] 1) (𝓝 t) := by
      have ht_HT : (t : ℂ) ∈ H_T := ⟨by simpa using ht_pos,
        by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos)]; exact lt_trans hw_gt_t hT_gt_w⟩
      have hUt : halfDiscU T (t : ℂ) = (U₁ : ℂ) := by dsimp [halfDiscU, U₁]; push_cast; ring
      have hW_U1 : (T ^ 2 / 2) * (Real.sqrt (U₁ ^ 2 + 4 / T ^ 2) - U₁) = t := by
        have hleft := hU_left (t : ℂ) ht_HT
        rw [hUt, hW_inv_real U₁ hU₁_pos] at hleft
        exact Complex.ofReal_injective hleft
      have hc : ContinuousAt (fun y : ℝ => (T ^ 2 / 2) * (Real.sqrt (y ^ 2 + 4 / T ^ 2) - y)) U₁ :=
        continuousAt_const.mul (((continuousAt_id.pow 2).add continuousAt_const).sqrt.sub continuousAt_id)
      exact (hW_U1 ▸ hc.tendsto).comp hy_lim
    have hlam_fn_lim : Tendsto lam_fn (𝓝[<] 1) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun W : ℝ => s / (W + 1 / 2)) t :=
          continuousAt_const.div (continuousAt_id.add continuousAt_const) (by
            change t + 1 / 2 ≠ 0
            exact (add_pos ht_pos (by norm_num)).ne')
        have hval : s / (t + 1 / 2) = 1 := by
          dsimp [t, ratPosLowerT]; field_simp [ne_of_gt hs_pos]; ring
        exact (hval ▸ hc.tendsto).comp hW_lim
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with τ hτ
        exact (hlam_fn_mem τ ⟨le_of_lt hτ.1, hτ.2⟩).2
    exact hsing.2.2.2.comp hlam_fn_lim
  exact ⟨hzstar_V, hμ_zstar, γ₀, hγ₀_cont, hγ₀_V, hγ₀_0, hγ₀_val, hγ₀_lim⟩

end DualSmale.Proofs
end
end


section

/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/Section2Discharge.lean.
This version selects dependencies, reorganizes declarations and updates them for version 4.36.
-/

noncomputable section

namespace DualSmale.Proofs
open DualSmale Polynomial Complex Filter Metric Set Topology
open scoped Topology BigOperators Classical

set_option maxHeartbeats 1200000 in
lemma section2_layer_heights {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {f : ℂ → ℂ} {ρ : ℝ} {v c₁ : ℂ}
    (hinv : IsFirstInverseBranch P f ρ) (hsing : IsFirstSingularTarget P f ρ v c₁)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    let r : ℝ := Real.sqrt h
    let s : ℝ := ratPosS r
    let t : ℝ := ratPosLowerT r
    let w : ℝ := ratPosW r
    let σ : ℝ := ratPosSigma r
    ∃ (m : ℕ) (pts : Fin m → ℂ) (X : ℝ) (u : Fin m → ℝ) (x : ℂ → ℝ),
      ((List.ofFn pts : List ℂ) : Multiset ℂ) ≤
        (criticalCopies P).filter (fun c => c ∈ layerDomain P v c₁ h) ∧
      0 < X ∧ comparisonJReal t w ≤ X ∧
      (∀ j, 0 < x (pts j)) ∧ (∀ j, 0 ≤ u j) ∧
      (∀ j, |X - x (pts j)| / (X + x (pts j)) ≤ u j) ∧
      (∏ j, u j) ≤ Real.sqrt σ ∧
      (∀ j, 2 * x (pts j) / ((d : ℝ) * s ^ 2) ≤ ‖v‖ ^ 2 / ‖pts j‖ ^ 2) := by
  intro r s t w σ
  have hρ : 0 < ρ := hinv.1
  have hv_norm : ‖v‖ = ρ := hsing.1
  have hv_pos : 0 < ‖v‖ := hv_norm.symm ▸ hρ
  have hv_ne : v ≠ 0 := norm_pos_iff.mp hv_pos
  have hr0 : 0 < r := Real.sqrt_pos.mpr hh0
  have hr1 : r < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (le_of_lt hh0) hh1
  have hr2 : r ^ 2 = h := Real.sq_sqrt (le_of_lt hh0)
  have hs_eq : s = 1 - 3 * h / 8 := by dsimp [s, ratPosS, ratPosA]; rw [hr2]; ring
  have hs_gt : 1 / 2 < s := by rw [hs_eq]; linarith
  have hs_pos : 0 < s := by linarith
  have ht_pos : 0 < t := by dsimp [t, ratPosLowerT]; linarith
  set T : ℝ := ratPosUpperT r
  have hw_gt_t : t < w := by
    dsimp [t, w, ratPosLowerT, ratPosW]
    have : s < s / r := (lt_div_iff₀ hr0).mpr (by nlinarith)
    linarith
  have hT_gt_w : w < T := by
    dsimp [w, T, ratPosW, ratPosUpperT]
    have hr_sq : r ^ 2 < r := by nlinarith [hr0, hr1]
    have : s / r < s / r ^ 2 := by
      rw [div_lt_div_iff₀ hr0 (sq_pos_of_pos hr0)]
      nlinarith [hs_pos]
    linarith
  have hT_pos : 0 < T := lt_trans (lt_trans ht_pos hw_gt_t) hT_gt_w
  have hw_pos : 0 < w := lt_trans ht_pos hw_gt_t
  obtain ⟨hσ0, hσ1, hH1, _⟩ := lemma_2_5_rat_pos r hr0 hr1
  obtain ⟨_, _, hJH⟩ := thm_1_3_comparisonJ_identities r hr0 hr1
  obtain ⟨hG_diff, _, hG_maps, ⟨C_G, hG_asymp⟩, hG_w⟩ := comparisonG_properties hr0 hr1
  -- Obtain tangent-disc uniformization `ξ : Us ≃ ℍ`
  obtain ⟨hUs_noHoles, hc₁_Us, hf_inter_Us, _, ξ, hξ_diff, hξ_bij, ⟨R₀, C₀, hR₀, hW_asymp⟩, hcor⟩ :=
    exists_tangentDisc_uniformization hd hP hinv hsing hs_gt
  set Us : Set ℂ := connectedComponentIn (P.eval ⁻¹' tangentDisc v s) c₁
  -- Step 1: Lower bound `comparisonJReal t w ≤ X := (ξ (f (r * v))).re` via `julia_lemma_rhp` on `F ∘ comparisonG t`!
  set zstar : ℂ := f ((r : ℂ) * v)
  let F : ℂ → ℂ := fun W => ξ (f ((s : ℂ) * v / (W + (1 / 2 : ℂ))))
  have hΩ_mem : ∀ W : ℂ, 0 < W.re → s < ‖W + (1 / 2 : ℂ)‖ →
      (s : ℂ) * v / (W + (1 / 2 : ℂ)) ∈ Metric.ball (0 : ℂ) ρ ∩ tangentDisc v s := by
    intro W hWre hWs
    have hW12_ne : W + (1 / 2 : ℂ) ≠ 0 := norm_pos_iff.mp (lt_trans hs_pos hWs)
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hs_pos), hv_norm, div_lt_iff₀ (lt_trans hs_pos hWs)]
      nlinarith
    · have hw_ne : (s : ℂ) * v / (W + (1 / 2 : ℂ)) ≠ 0 :=
        div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)) hv_ne) hW12_ne
      rw [mem_tangentDisc_iff_re_pos hs_pos hw_ne]
      have h1 : (s : ℂ) * v / ((s : ℂ) * v / (W + (1 / 2 : ℂ))) - (1 / 2 : ℂ) = W := by
        have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
        field_simp [hsc, hv_ne, hW12_ne]; ring
      rwa [h1]
  let FG : ℂ → ℂ := fun u => F (comparisonG t u)
  have hFG_diff : DifferentiableOn ℂ FG rightHalfPlane := by
    intro u hu
    have hGm := hG_maps u hu
    have hG_at : DifferentiableAt ℂ (comparisonG t) u :=
      hG_diff.differentiableAt (isOpen_rightHalfPlane.mem_nhds hu)
    have hW12_ne : comparisonG t u + (1 / 2 : ℂ) ≠ 0 := norm_pos_iff.mp (lt_trans hs_pos hGm.2)
    have hdiv_at : DifferentiableAt ℂ (fun W => (s : ℂ) * v / (W + (1 / 2 : ℂ))) (comparisonG t u) :=
      (differentiableAt_const _).div (differentiableAt_id.add (differentiableAt_const _)) hW12_ne
    have hf_at : DifferentiableAt ℂ f ((s : ℂ) * v / (comparisonG t u + (1 / 2 : ℂ))) :=
      hinv.2.1.differentiableAt (Metric.isOpen_ball.mem_nhds (hΩ_mem _ hGm.1 hGm.2).1)
    have hξ_at : DifferentiableAt ℂ ξ (f ((s : ℂ) * v / (comparisonG t u + (1 / 2 : ℂ)))) :=
      hξ_diff.differentiableAt (hUs_noHoles.1.mem_nhds (hf_inter_Us _ (hΩ_mem _ hGm.1 hGm.2)))
    have h1 : DifferentiableAt ℂ (fun W => f ((s : ℂ) * v / (W + (1 / 2 : ℂ)))) (comparisonG t u) :=
      DifferentiableAt.comp (g := f) (f := fun W => (s : ℂ) * v / (W + (1 / 2 : ℂ))) (comparisonG t u) hf_at hdiv_at
    have h2 : DifferentiableAt ℂ F (comparisonG t u) :=
      DifferentiableAt.comp (g := ξ) (f := fun W => f ((s : ℂ) * v / (W + (1 / 2 : ℂ)))) (comparisonG t u) hξ_at h1
    exact (DifferentiableAt.comp (g := F) (f := comparisonG t) u h2 hG_at).differentiableWithinAt
  have hFG_rhp : ∀ u ∈ rightHalfPlane, 0 < (FG u).re := fun u hu =>
    hξ_bij.mapsTo (hf_inter_Us _ (hΩ_mem _ (hG_maps u hu).1 (hG_maps u hu).2))
  have hFG_asymp : ∃ C : ℝ, ∀ M : ℝ, 1 ≤ M → ‖FG (M : ℂ) - (M : ℂ)‖ ≤ C := by
    let B : ℝ := max 1 (R₀ + max C_G 0 + 1)
    have hcont : ContinuousOn (fun M : ℝ => ‖FG (M : ℂ) - (M : ℂ)‖) (Icc 1 B) :=
      continuous_norm.comp_continuousOn
        ((hFG_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
          (fun M hM => by change 0 < ((M : ℂ)).re; simp; linarith [hM.1])).sub Complex.continuous_ofReal.continuousOn)
    obtain ⟨M₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨1, left_mem_Icc.mpr (le_max_left _ _)⟩ hcont
    refine ⟨max (C₀ + C_G) ‖FG (M₀ : ℂ) - (M₀ : ℂ)‖, fun M hM => ?_⟩
    by_cases hMB : M ≤ B
    · exact (hmax ⟨hM, hMB⟩).trans (le_max_right _ _)
    · push Not at hMB
      have hM_rhp : (M : ℂ) ∈ rightHalfPlane := by change 0 < ((M : ℂ)).re; simp; linarith
      have hGm := hG_maps (M : ℂ) hM_rhp
      have hG_diff_le := hG_asymp M hM
      have hG_norm : R₀ ≤ ‖comparisonG t (M : ℂ)‖ := by
        have htri := norm_sub_norm_le (M : ℂ) (comparisonG t (M : ℂ))
        rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at htri
        have : R₀ + max C_G 0 + 1 < M := lt_of_le_of_lt (le_max_right _ _) hMB
        linarith [le_max_left C_G 0]
      have hF_bd := hW_asymp (comparisonG t (M : ℂ)) hGm.1 hGm.2 hG_norm
      have htri2 : ‖FG (M : ℂ) - (M : ℂ)‖ ≤
          ‖F (comparisonG t (M : ℂ)) - comparisonG t (M : ℂ)‖ + ‖comparisonG t (M : ℂ) - (M : ℂ)‖ := by
        have heq : FG (M : ℂ) - (M : ℂ) =
            (F (comparisonG t (M : ℂ)) - comparisonG t (M : ℂ)) + (comparisonG t (M : ℂ) - (M : ℂ)) := by
          dsimp [FG]; ring
        rw [heq]; exact norm_add_le _ _
      exact (by linarith : ‖FG (M : ℂ) - (M : ℂ)‖ ≤ C₀ + C_G).trans (le_max_left _ _)
  have hJ_pos : 0 < comparisonJReal t w := by
    have h1 : 0 < s ^ 2 * (1 - r ^ 2) := mul_pos (sq_pos_of_pos hs_pos) (by rw [hr2]; linarith)
    have h2 : 0 < 2 * comparisonJReal t w / (s ^ 2 * (1 - r ^ 2)) := by rw [hJH]; linarith
    have h3 := (div_pos_iff_of_pos_right h1).mp h2
    linarith
  have hFG_J : FG (comparisonJReal t w : ℂ) = ξ zstar := by
    dsimp [FG, F, zstar]
    rw [hG_w]
    congr 2
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr0)
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
    have hw12 : (w : ℂ) + (1 / 2 : ℂ) = (s : ℂ) / (r : ℂ) := by dsimp [w, ratPosW]; push_cast; ring
    rw [hw12]; field_simp [hrc, hsc]
  have hX_low : comparisonJReal t w ≤ (ξ zstar).re := by
    have hj := julia_lemma_rhp hFG_diff hFG_rhp hFG_asymp (z := (comparisonJReal t w : ℂ)) (by simpa using hJ_pos)
    rwa [hFG_J, Complex.ofReal_re] at hj
  -- Step 2: Half-disc domain `D_half` and preimage component `V_half ⊆ layerDomain P v c₁ h`
  let W_fn : ℂ → ℂ := fun z => (s : ℂ) * v / P.eval z - (1 / 2 : ℂ)
  let W_targ : ℂ → ℂ := fun z => (s : ℂ) * v / z - (1 / 2 : ℂ)
  set D_half : Set ℂ := {z ∈ tangentDisc v s | ‖W_targ z‖ < T}
  have hD_sub_Δ : D_half ⊆ tangentDisc v s := fun _ h => h.1
  have hD_ne0 : ∀ z ∈ D_half, z ≠ 0 := by
    intro z hz h0
    have h1 : ‖z - (s : ℂ) * v‖ < s * ‖v‖ := hz.1
    rw [h0, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at h1
    exact lt_irrefl _ h1
  have hD_open : IsOpen D_half := by
    have hΔ_open : IsOpen (tangentDisc v s) :=
      isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzΔ, hzT⟩
    have hz_ne : z ≠ 0 := hD_ne0 z ⟨hzΔ, hzT⟩
    have hcont : ContinuousAt W_targ z :=
      (continuousAt_const.div continuousAt_id hz_ne).sub continuousAt_const
    exact Filter.inter_mem (hΔ_open.mem_nhds hzΔ)
      (hcont.norm.preimage_mem_nhds (Iio_mem_nhds hzT))
  have hD_bdd : Bornology.IsBounded D_half := by
    refine (Metric.isBounded_ball (x := (s : ℂ) * v) (r := s * ‖v‖)).subset (hD_sub_Δ.trans ?_)
    intro z hz; simpa [tangentDisc, Metric.mem_ball, dist_eq_norm] using hz
  have hc₁_D : P.eval c₁ ∈ D_half := by
    have hv_Δ : v ∈ tangentDisc v s := by
      change ‖v - (s : ℂ) * v‖ < s * ‖v‖
      have : v - (s : ℂ) * v = ((1 - s : ℝ) : ℂ) * v := by push_cast; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_lt_mul_of_pos_right (abs_lt.mpr ⟨by linarith, by linarith⟩) hv_pos
    refine ⟨hsing.2.2.1.symm ▸ hv_Δ, ?_⟩
    rw [hsing.2.2.1]
    have hWv : W_targ v = (t : ℂ) := by
      dsimp [W_targ, t, ratPosLowerT]; rw [mul_div_cancel_right₀ _ hv_ne]; push_cast; ring
    rw [hWv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos)]
    exact lt_trans hw_gt_t hT_gt_w
  set V_half : Set ℂ := connectedComponentIn (P.eval ⁻¹' D_half) c₁
  have hV_sub_Us : V_half ⊆ Us :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hc₁_D)
      ((connectedComponentIn_subset _ c₁).trans (preimage_mono hD_sub_Δ))
  -- Identify `V_half` with `connectedComponentIn {z ∈ Us | 0 < (W_fn z).re ∧ ‖W_fn z‖ < T} c₁` for `hasNoHoles_halfDisc_preimage_component`!
  have hV_eq_Us : V_half = connectedComponentIn {z ∈ Us | 0 < (W_fn z).re ∧ ‖W_fn z‖ < T} c₁ := by
    have hsub1 : V_half ⊆ {z ∈ Us | 0 < (W_fn z).re ∧ ‖W_fn z‖ < T} := by
      intro z hz
      have hzD : P.eval z ∈ D_half := connectedComponentIn_subset (P.eval ⁻¹' D_half) c₁ hz
      exact ⟨hV_sub_Us hz, (mem_tangentDisc_iff_re_pos hs_pos (hD_ne0 _ hzD)).mp hzD.1, hzD.2⟩
    have hsub2 : {z ∈ Us | 0 < (W_fn z).re ∧ ‖W_fn z‖ < T} ⊆ P.eval ⁻¹' D_half := by
      rintro z ⟨hzUs, _, hzT⟩
      exact ⟨connectedComponentIn_subset (P.eval ⁻¹' tangentDisc v s) c₁ hzUs, hzT⟩
    exact subset_antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hc₁_D) hsub1)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn ⟨hc₁_Us, (mem_tangentDisc_iff_re_pos hs_pos (hD_ne0 _ hc₁_D)).mp hc₁_D.1, hc₁_D.2⟩)
        ((connectedComponentIn_subset _ c₁).trans hsub2))
  have hW_fn_diff : DifferentiableOn ℂ W_fn Us := by
    intro z hz
    have hPz_ne : P.eval z ≠ 0 := by
      intro h0
      have h1 : ‖P.eval z - (s : ℂ) * v‖ < s * ‖v‖ := connectedComponentIn_subset _ c₁ hz
      rw [h0, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at h1
      exact lt_irrefl _ h1
    exact ((differentiableAt_const _).div P.differentiableAt hPz_ne |>.sub (differentiableAt_const _)).differentiableWithinAt
  have hV_noHoles : HasNoHoles V_half := by
    rw [hV_eq_Us]
    exact hasNoHoles_halfDisc_preimage_component hUs_noHoles hW_fn_diff hT_pos hc₁_Us
      ((mem_tangentDisc_iff_re_pos hs_pos (hD_ne0 _ hc₁_D)).mp hc₁_D.1) hc₁_D.2
  have hV_ne_univ : V_half ≠ univ := fun huniv => by
    have h0 : P.eval 0 ∈ D_half := connectedComponentIn_subset (P.eval ⁻¹' D_half) c₁ (by change (0 : ℂ) ∈ V_half; rw [huniv]; trivial)
    exact hD_ne0 _ h0 hP.2.1
  -- Show `V_half ⊆ layerDomain P v c₁ h`!
  have hV_sub_Ch : V_half ⊆ layerDomain P v c₁ h := by
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hc₁_D) ?_
    intro z hz
    have hzD : P.eval z ∈ D_half := connectedComponentIn_subset (P.eval ⁻¹' D_half) c₁ hz
    have hPz_ne : P.eval z ≠ 0 := hD_ne0 _ hzD
    refine ⟨by simpa [tangentDisc, hs_eq] using hzD.1, ?_⟩
    have htri : ‖(s : ℂ) * v / P.eval z‖ ≤ ‖W_targ (P.eval z)‖ + 1 / 2 := by
      have heq : (s : ℂ) * v / P.eval z = W_targ (P.eval z) + (1 / 2 : ℂ) := by dsimp [W_targ]; ring
      rw [heq]
      calc ‖W_targ (P.eval z) + (1 / 2 : ℂ)‖ ≤ ‖W_targ (P.eval z)‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
        _ = ‖W_targ (P.eval z)‖ + 1 / 2 := by norm_num
    have hlt_T : ‖(s : ℂ) * v / P.eval z‖ < s / h := by
      have hT12 : T + 1 / 2 = s / h := by dsimp [T, ratPosUpperT]; rw [hr2]; ring
      linarith [hzD.2]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at hlt_T
    have hPz_pos : 0 < ‖P.eval z‖ := norm_pos_iff.mpr hPz_ne
    rw [div_lt_div_iff₀ hPz_pos hh0] at hlt_T
    nlinarith [hs_pos]
  -- Step 3: Biholomorphism `μ : D_half ≃ 𝔻` via `W_targ ↦ halfDiscU T ↦ (U - U₀) / (U + U₀)`!
  set U₀ : ℝ := 1 / w - w / T ^ 2
  set U₁ : ℝ := 1 / t - t / T ^ 2
  have hU₀_pos : 0 < U₀ := by
    dsimp [U₀]; rw [sub_pos, div_lt_div_iff₀ (sq_pos_of_pos hT_pos) hw_pos]; nlinarith
  have hU₁_pos : 0 < U₁ := by
    dsimp [U₁]; rw [sub_pos, div_lt_div_iff₀ (sq_pos_of_pos hT_pos) ht_pos]; nlinarith
  have hU_sigma : (U₁ - U₀) / (U₁ + U₀) = σ := by
    have hU1_sub : U₁ - U₀ = (w - t) * (T ^ 2 + t * w) / (t * w * T ^ 2) := by
      dsimp [U₁, U₀]; field_simp [ne_of_gt ht_pos, ne_of_gt hw_pos, ne_of_gt hT_pos]; ring
    have hU1_add : U₁ + U₀ = (w + t) * (T ^ 2 - t * w) / (t * w * T ^ 2) := by
      dsimp [U₁, U₀]; field_simp [ne_of_gt ht_pos, ne_of_gt hw_pos, ne_of_gt hT_pos]; ring
    rw [hU1_sub, hU1_add, div_div_div_cancel_right₀ (by positivity : t * w * T ^ 2 ≠ 0)]
    dsimp [σ, ratPosSigma, w, t, T]
    have hwt : ratPosW r + ratPosLowerT r ≠ 0 := by linarith [show w = ratPosW r from rfl, show t = ratPosLowerT r from rfl]
    have hTw : ratPosUpperT r ^ 2 - ratPosLowerT r * ratPosW r ≠ 0 := by
      nlinarith [show T = ratPosUpperT r from rfl, show w = ratPosW r from rfl, show t = ratPosLowerT r from rfl]
    field_simp [hwt, hTw]
  obtain ⟨hU_diff, hUinv_diff, hU_bij, hU_left, hU_right⟩ := halfDiscU_bijOn_rhp hT_pos
  set H_T : Set ℂ := {W : ℂ | 0 < W.re ∧ ‖W‖ < T}
  let κ : ℂ → ℂ := fun u => (u - (U₀ : ℂ)) / (u + (U₀ : ℂ))
  let κ_inv : ℂ → ℂ := fun ζ => (U₀ : ℂ) * (1 + ζ) / (1 - ζ)
  let μ : ℂ → ℂ := fun z => κ (halfDiscU T (W_targ z))
  let μ_inv : ℂ → ℂ := fun ζ => (s : ℂ) * v / (halfDiscUInv T (κ_inv ζ) + (1 / 2 : ℂ))
  obtain ⟨hμ_diff, hμ_bij, hμ_inv_cont, hμ_inv_mem, hμ_left⟩ :=
    section2_layer_mu_bij hv_ne hs_pos hT_pos hU₀_pos
  obtain ⟨hzstar_V, hμ_zstar, γ₀, hγ₀_cont, hγ₀_V, hγ₀_0, hγ₀_val, hγ₀_lim⟩ :=
    section2_layer_lift_gamma hinv hsing hr0 hr1 hs_gt hσ0 hσ1 hU_sigma hc₁_D hV_noHoles
  -- Step 5: Apply shared component Blaschke engine and assemble!
  obtain ⟨m, pts, u, hpts, hu_nn, hsp, hprod⟩ :=
    component_blaschke_critical_bound hd hP hD_open hD_bdd hc₁_D hsing.2.1
      hV_noHoles hV_ne_univ hzstar_V hμ_diff hμ_bij hμ_inv_cont hμ_inv_mem hμ_left hμ_zstar
      hσ0 hσ1 hγ₀_cont hγ₀_V hγ₀_0 hγ₀_val hγ₀_lim
      (hξ_diff.mono hV_sub_Us) (fun z hz => hξ_bij.mapsTo (hV_sub_Us hz))
  have hpts_in_V : ∀ j : Fin m, pts j ∈ V_half := fun j => by
    have hmem : pts j ∈ ((List.ofFn pts : List ℂ) : Multiset ℂ) := by simp [List.mem_ofFn]
    rw [hpts] at hmem
    exact (Multiset.mem_filter.mp hmem).2
  have hpts_le_Ch : ((List.ofFn pts : List ℂ) : Multiset ℂ) ≤
      (criticalCopies P).filter (fun c => c ∈ layerDomain P v c₁ h) := by
    rw [hpts]
    rw [Multiset.le_iff_count]
    intro c
    by_cases hcV : c ∈ V_half
    · rw [Multiset.count_filter_of_pos hcV, Multiset.count_filter_of_pos (hV_sub_Ch hcV)]
    · rw [Multiset.count_filter_of_neg hcV]; exact Nat.zero_le _
  refine ⟨m, pts, (ξ zstar).re, u, fun z => (ξ z).re, hpts_le_Ch,
    hξ_bij.mapsTo (hV_sub_Us hzstar_V), hX_low,
    fun j => hξ_bij.mapsTo (hV_sub_Us (hpts_in_V j)), hu_nn, hsp, hprod, ?_⟩
  intro j
  exact (hcor (pts j) (hV_sub_Us (hpts_in_V j))).1

end DualSmale.Proofs
end
end


section
/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/LinearAssembly.lean.
This version selects dependencies, reorganizes declarations and updates them for version 4.36.
-/

noncomputable section

namespace DualSmale.Proofs
open DualSmale Polynomial Filter Set
open scoped Topology BigOperators Classical

private lemma rational_prod_step {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (_hab : a + b < 1) :
    (1 - (a + b)) / (1 + (a + b)) ≤ ((1 - a) / (1 + a)) * ((1 - b) / (1 + b)) := by
  have ha1 : 0 < 1 + a := by linarith
  have hb1 : 0 < 1 + b := by linarith
  have hab1 : 0 < 1 + (a + b) := by linarith
  have hdiff :
      ((1 - a) / (1 + a)) * ((1 - b) / (1 + b)) - (1 - (a + b)) / (1 + (a + b)) =
        2 * a * b * (a + b) / ((1 + a) * (1 + b) * (1 + (a + b))) := by
    field_simp [ne_of_gt ha1, ne_of_gt hb1, ne_of_gt hab1]
    ring
  have hnonneg : 0 ≤ 2 * a * b * (a + b) / ((1 + a) * (1 + b) * (1 + (a + b))) :=
    div_nonneg (by positivity) (by positivity)
  linarith

private lemma rational_prod_finset {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (ha : ∀ j ∈ S, 0 ≤ a j) (hsum : ∑ j ∈ S, a j < 1) :
    (1 - ∑ j ∈ S, a j) / (1 + ∑ j ∈ S, a j) ≤ ∏ j ∈ S, (1 - a j) / (1 + a j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    have hak : 0 ≤ a k := ha k (Finset.mem_insert_self k s)
    have has : ∀ j ∈ s, 0 ≤ a j := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hsum_ins : a k + ∑ j ∈ s, a j < 1 := by
      rwa [Finset.sum_insert hks] at hsum
    have hs_nonneg : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg has
    have hsum_s : ∑ j ∈ s, a j < 1 := by linarith
    have ihs := ih has hsum_s
    rw [Finset.sum_insert hks, Finset.prod_insert hks]
    have hstep := rational_prod_step hak hs_nonneg hsum_ins
    have hfac_nonneg : 0 ≤ (1 - a k) / (1 + a k) :=
      div_nonneg (by linarith) (by linarith)
    calc
      (1 - (a k + ∑ j ∈ s, a j)) / (1 + (a k + ∑ j ∈ s, a j))
          ≤ ((1 - a k) / (1 + a k)) * ((1 - ∑ j ∈ s, a j) / (1 + ∑ j ∈ s, a j)) := hstep
      _ ≤ ((1 - a k) / (1 + a k)) * (∏ j ∈ s, (1 - a j) / (1 + a j)) :=
          mul_le_mul_of_nonneg_left ihs hfac_nonneg

private lemma finset_prod_le_prod_nonneg {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ j ∈ S, 0 ≤ f j) (hfg : ∀ j ∈ S, f j ≤ g j) :
    ∏ j ∈ S, f j ≤ ∏ j ∈ S, g j := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.prod_insert hks, Finset.prod_insert hks]
    have hfk : 0 ≤ f k := hf k (Finset.mem_insert_self k s)
    have hfgk : f k ≤ g k := hfg k (Finset.mem_insert_self k s)
    have hfs : ∀ j ∈ s, 0 ≤ f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hfgs : ∀ j ∈ s, f j ≤ g j := fun j hj => hfg j (Finset.mem_insert_of_mem hj)
    have hprod_nonneg : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg hfs
    exact mul_le_mul hfgk (ih hfs hfgs) hprod_nonneg (le_trans hfk hfgk)

theorem height_sum_of_blaschke_product {ι : Type*} (S : Finset ι)
    (u x : ι → ℝ) (X σ : ℝ)
    (hX : 0 < X) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hx : ∀ j ∈ S, 0 < x j)
    (hu_nonneg : ∀ j ∈ S, 0 ≤ u j)
    (hsp : ∀ j ∈ S, |X - x j| / (X + x j) ≤ u j)
    (hprod : (∏ j ∈ S, u j) ≤ Real.sqrt σ) :
    X * ((1 - Real.sqrt σ) / (1 + Real.sqrt σ)) ≤ ∑ j ∈ S, x j := by
  have _ := hu_nonneg
  have hsq_pos : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ0
  have hsq_lt1 : Real.sqrt σ < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  set Y : ℝ := (∑ j ∈ S, x j) / X
  by_cases hY : 1 ≤ Y
  · have hfrac_le : (1 - Real.sqrt σ) / (1 + Real.sqrt σ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have hXle : X ≤ ∑ j ∈ S, x j := by
      rwa [one_le_div hX] at hY
    nlinarith
  · push Not at hY
    set a : ι → ℝ := fun j => x j / X
    have ha_nonneg : ∀ j ∈ S, 0 ≤ a j := fun j hj =>
      div_nonneg (le_of_lt (hx j hj)) (le_of_lt hX)
    have hsum_a : ∑ j ∈ S, a j = Y := by
      dsimp [a, Y]
      rw [← Finset.sum_div]
    have hsum_lt1 : ∑ j ∈ S, a j < 1 := by
      rw [hsum_a]
      exact hY
    have hterm_le : ∀ j ∈ S, (1 - a j) / (1 + a j) ≤ u j := by
      intro j hj
      have haj_le : a j ≤ ∑ i ∈ S, a i :=
        Finset.single_le_sum ha_nonneg hj
      have haj_lt1 : a j < 1 := lt_of_le_of_lt haj_le hsum_lt1
      have hxj_lt : x j < X := by
        dsimp [a] at haj_lt1
        rwa [div_lt_one hX] at haj_lt1
      have hratio : (1 - a j) / (1 + a j) = |X - x j| / (X + x j) := by
        rw [abs_of_pos (by linarith)]
        dsimp [a]
        have hXne : X ≠ 0 := ne_of_gt hX
        have hsum_ne : X + x j ≠ 0 := ne_of_gt (by linarith [hx j hj])
        field_simp [hXne, hsum_ne]
      rw [hratio]
      exact hsp j hj
    have hterm_nonneg : ∀ j ∈ S, 0 ≤ (1 - a j) / (1 + a j) := by
      intro j hj
      have haj_le : a j ≤ ∑ i ∈ S, a i := Finset.single_le_sum ha_nonneg hj
      exact div_nonneg (by linarith) (by linarith [ha_nonneg j hj])
    have hprod_le : (∏ j ∈ S, (1 - a j) / (1 + a j)) ≤ ∏ j ∈ S, u j :=
      finset_prod_le_prod_nonneg S (fun j => (1 - a j) / (1 + a j)) u hterm_nonneg hterm_le
    have hrat_le : (1 - Y) / (1 + Y) ≤ Real.sqrt σ := by
      rw [← hsum_a]
      exact le_trans (rational_prod_finset S a ha_nonneg hsum_lt1) (le_trans hprod_le hprod)
    have hY_nonneg : 0 ≤ Y := by
      rw [← hsum_a]
      exact Finset.sum_nonneg ha_nonneg
    have hY1_pos : 0 < 1 + Y := by linarith
    have h1 : 1 - Y ≤ Real.sqrt σ * (1 + Y) := (div_le_iff₀ hY1_pos).mp hrat_le
    have h2 : (1 - Real.sqrt σ) / (1 + Real.sqrt σ) ≤ Y := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hX)
    dsimp [Y] at h3
    rwa [mul_div_cancel₀ _ (ne_of_gt hX)] at h3

end DualSmale.Proofs
end
end


section
/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/ConformalAssembly.lean.
This version extracts the layer mass estimate for any first inverse branch.
-/

noncomputable section

namespace DualSmale.Proofs

open Polynomial
open scoped BigOperators Classical

private lemma multiset_map_sum_le_of_le {α : Type*} {M N : Multiset α}
    (hMN : M ≤ N) (f : α → ℝ) (hf : ∀ a ∈ N, 0 ≤ f a) :
    (M.map f).sum ≤ (N.map f).sum := by
  rcases Multiset.le_iff_exists_add.mp hMN with ⟨K, rfl⟩
  rw [Multiset.map_add, Multiset.sum_add]
  have hK : 0 ≤ (K.map f).sum := by
    apply Multiset.sum_nonneg
    intro r hr
    rcases Multiset.mem_map.mp hr with ⟨a, ha, rfl⟩
    exact hf a (Multiset.mem_add.mpr (Or.inr ha))
  linarith

private lemma list_ofFn_map_sum {m : ℕ} {α : Type*} (pts : Fin m → α) (f : α → ℝ) :
    ((((List.ofFn pts : List α) : Multiset α).map f).sum) = ∑ j : Fin m, f (pts j) := by
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn]
  exact List.sum_ofFn (f := fun j : Fin m => f (pts j))

theorem layerMass_lt {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {f : ℂ → ℂ} {ρ : ℝ} {v c₁ : ℂ}
    (hinv : IsFirstInverseBranch P f ρ) (hsing : IsFirstSingularTarget P f ρ v c₁)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    12 / 25 * (1 - h) < layerMassM P v c₁ h := by
  set r : ℝ := Real.sqrt h
  have hr0 : 0 < r := Real.sqrt_pos.mpr hh0
  have hr1 : r < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (le_of_lt hh0) hh1
  have hr2 : r ^ 2 = h := Real.sq_sqrt (le_of_lt hh0)
  obtain ⟨m, pts, X, u, x, hpts, hXpos, hXlow, hxpos, hunonneg, hsp, hprod, hkern⟩ :=
    section2_layer_heights hd hP hinv hsing hh0 hh1
  obtain ⟨hσ0, hσ1, _hH1, hrat⟩ := lemma_2_5_rat_pos r hr0 hr1
  obtain ⟨_hJ1, _hJ2, hJH⟩ := thm_1_3_comparisonJ_identities r hr0 hr1
  have hhs := height_sum_of_blaschke_product Finset.univ u (fun j => x (pts j)) X (ratPosSigma r)
    hXpos hσ0 hσ1 (fun j _ => hxpos j) (fun j _ => hunonneg j) (fun j _ => hsp j) hprod
  have hratio_pos : 0 < (1 - Real.sqrt (ratPosSigma r)) / (1 + Real.sqrt (ratPosSigma r)) := by
    have hs1 : Real.sqrt (ratPosSigma r) < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (le_of_lt hσ0) hσ1
    have hs0 : 0 ≤ Real.sqrt (ratPosSigma r) := Real.sqrt_nonneg _
    exact div_pos (by linarith) (by linarith)
  have hJ_le_sum :
      comparisonJReal (ratPosLowerT r) (ratPosW r) *
        ((1 - Real.sqrt (ratPosSigma r)) / (1 + Real.sqrt (ratPosSigma r))) ≤
      ∑ j : Fin m, x (pts j) :=
    le_trans (mul_le_mul_of_nonneg_right hXlow (le_of_lt hratio_pos)) hhs
  have hs_pos : 0 < ratPosS r := by
    dsimp [ratPosS, ratPosA]
    nlinarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hsum_kern :
      (2 / ratPosS r ^ 2) * ∑ j : Fin m, x (pts j) ≤
        (d : ℝ) * ∑ j : Fin m, (‖v‖ ^ 2 / ‖pts j‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hk := hkern j
    have h1 := mul_le_mul_of_nonneg_left hk (le_of_lt hd_pos)
    have hsimp : (d : ℝ) * (2 * x (pts j) / ((d : ℝ) * ratPosS r ^ 2)) =
        (2 / ratPosS r ^ 2) * x (pts j) := by
      field_simp [hd_ne, ne_of_gt hs_pos]
    linarith
  have hsub_sum :
      ∑ j : Fin m, (‖v‖ ^ 2 / ‖pts j‖ ^ 2) ≤
        (((criticalCopies P).filter (fun c => c ∈ layerDomain P v c₁ h)).map
          (fun c : ℂ => ‖v‖ ^ 2 / ‖c‖ ^ 2)).sum := by
    rw [← list_ofFn_map_sum pts (fun c : ℂ => ‖v‖ ^ 2 / ‖c‖ ^ 2)]
    exact multiset_map_sum_le_of_le hpts (fun c : ℂ => ‖v‖ ^ 2 / ‖c‖ ^ 2)
      (fun c _ => by positivity)
  have hM_ge :
      (2 / ratPosS r ^ 2) * ∑ j : Fin m, x (pts j) ≤ layerMassM P v c₁ h := by
    dsimp [layerMassM]
    rw [hP.1]
    exact le_trans hsum_kern (mul_le_mul_of_nonneg_left hsub_sum (le_of_lt hd_pos))
  have h1mh : 0 < 1 - h := by linarith
  have h2J_eq :
      2 / ratPosS r ^ 2 * comparisonJReal (ratPosLowerT r) (ratPosW r) =
        ratPosH r * (1 - h) := by
    have hJH' : 2 * comparisonJReal (ratPosLowerT r) (ratPosW r) /
        (ratPosS r ^ 2 * (1 - h)) = ratPosH r := by
      simpa [hr2] using hJH
    have hmul := congrArg (fun z => z * (1 - h)) hJH'
    rw [← hmul]
    field_simp [ne_of_gt hs_pos, ne_of_gt h1mh]
  have hstep1 :
      12 / 25 * (1 - h) <
        ratPosH r * (1 - h) * ((1 - Real.sqrt (ratPosSigma r)) / (1 + Real.sqrt (ratPosSigma r))) := by
    have hmul := mul_lt_mul_of_pos_right hrat h1mh
    linarith
  have hstep2 :
      ratPosH r * (1 - h) * ((1 - Real.sqrt (ratPosSigma r)) / (1 + Real.sqrt (ratPosSigma r))) ≤
        (2 / ratPosS r ^ 2) * ∑ j : Fin m, x (pts j) := by
    rw [← h2J_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hJ_le_sum (by positivity)
  exact lt_of_lt_of_le hstep1 (le_trans hstep2 hM_ge)

end DualSmale.Proofs
end
end
