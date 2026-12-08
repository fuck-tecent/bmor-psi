import Mathlib
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.Foundations
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.BlaschkeCt
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.Cauchy
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.KernelBound
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.RiemannMap
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.HalfPlane
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.TangentDisc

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

set_option maxHeartbeats 1500000 in
lemma exists_tangentDisc_uniformization {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {f : ℂ → ℂ} {ρ : ℝ} {v c₁ : ℂ}
    (hinv : IsFirstInverseBranch P f ρ) (hsing : IsFirstSingularTarget P f ρ v c₁)
    {s : ℝ} (hs : 1 / 2 < s) :
    let Us := connectedComponentIn (P.eval ⁻¹' tangentDisc v s) c₁
    HasNoHoles Us ∧
    c₁ ∈ Us ∧
    (∀ w ∈ Metric.ball (0 : ℂ) ρ ∩ tangentDisc v s, f w ∈ Us) ∧
    (∀ t : ℝ, 0 < t → t < 1 → f ((t : ℂ) * v) ∈ Us) ∧
    ∃ ξ : ℂ → ℂ,
      DifferentiableOn ℂ ξ Us ∧
      BijOn ξ Us rightHalfPlane ∧
      (∃ (R₀ C : ℝ), 0 < R₀ ∧ ∀ W : ℂ, 0 < W.re → s < ‖W + (1 / 2 : ℂ)‖ → R₀ ≤ ‖W‖ →
        ‖ξ (f ((s : ℂ) * v / (W + (1 / 2 : ℂ)))) - W‖ ≤ C) ∧
      (∀ z ∈ Us,
        2 * (ξ z).re / ((d : ℝ) * s ^ 2) ≤ ‖v‖ ^ 2 / ‖z‖ ^ 2 ∧
        (2 * (ξ z).re / (d : ℝ)) * (‖P.eval z‖ / (s * ‖v‖)) ^ 2 ≤ ‖P.eval z / z‖ ^ 2) := by
  intro Us
  have hρ : 0 < ρ := hinv.1
  have hv_norm : ‖v‖ = ρ := hsing.1
  have hv_pos : 0 < ‖v‖ := hv_norm.symm ▸ hρ
  have hv_ne : v ≠ 0 := norm_pos_iff.mp hv_pos
  have hs_pos : 0 < s := by linarith
  have hc₁_mem : c₁ ∈ P.eval ⁻¹' tangentDisc v s := by
    change ‖P.eval c₁ - (s : ℂ) * v‖ < s * ‖v‖
    rw [hsing.2.2.1]
    have heq : v - (s : ℂ) * v = ((1 - s : ℝ) : ℂ) * v := by push_cast; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have habs : |1 - s| < s := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact mul_lt_mul_of_pos_right habs hv_pos
  have hUs_noHoles : HasNoHoles Us := by
    have heq : P.eval ⁻¹' tangentDisc v s = {z : ℂ | ‖P.eval z - (s : ℂ) * v‖ < s * ‖v‖} := rfl
    rw [show Us = connectedComponentIn {z : ℂ | ‖P.eval z - (s : ℂ) * v‖ < s * ‖v‖} c₁ from by rw [← heq]]
    exact hasNoHoles_polySublevel_component P ((s : ℂ) * v) (s * ‖v‖) (by rw [hP.1]; omega) hc₁_mem
  have hUs_open : IsOpen Us := hUs_noHoles.1
  have hc₁_Us : c₁ ∈ Us := mem_connectedComponentIn hc₁_mem
  have h0_not_Us : (0 : ℂ) ∉ Us := by
    intro h0
    have hmem : ‖P.eval 0 - (s : ℂ) * v‖ < s * ‖v‖ := connectedComponentIn_subset _ c₁ h0
    rw [hP.2.1, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at hmem
    exact lt_irrefl _ hmem
  -- Step 1: Radial lift `f(t v) ∈ Us` for all `t ∈ (0, 1)`, and `f '' (ball 0 ρ ∩ tangentDisc v s) ⊆ Us`
  have hrad_Us : ∀ t : ℝ, 0 < t → t < 1 → f ((t : ℂ) * v) ∈ Us := by
    have hball_mem : ∀ t ∈ Ioo (0 : ℝ) 1, (t : ℂ) * v ∈ Metric.ball (0 : ℂ) ρ := fun t ht => by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht.1), hv_norm]
      nlinarith [ht.2, hρ]
    have hpre : ∀ t ∈ Ioo (0 : ℝ) 1, f ((t : ℂ) * v) ∈ P.eval ⁻¹' tangentDisc v s := fun t ht => by
      change ‖P.eval (f ((t : ℂ) * v)) - (s : ℂ) * v‖ < s * ‖v‖
      rw [hinv.2.2.2.1 _ (hball_mem t ht)]
      have heq : (t : ℂ) * v - (s : ℂ) * v = ((t - s : ℝ) : ℂ) * v := by push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_lt_mul_of_pos_right (abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) hv_pos
    have hcont : ContinuousOn (fun t : ℝ => f ((t : ℂ) * v)) (Ioo 0 1) :=
      hinv.2.1.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hball_mem
    obtain ⟨t₀, ht₀_mem, ht₀_Us⟩ : ∃ t₀ ∈ Ioo (0 : ℝ) 1, f ((t₀ : ℂ) * v) ∈ Us := by
      have hev := hsing.2.2.2.eventually (hUs_open.mem_nhds hc₁_Us)
      obtain ⟨a, ha1, ha_ev⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
      let t₀ : ℝ := (max a 0 + 1) / 2
      have ht₀0 : 0 < t₀ := by dsimp [t₀]; linarith [le_max_right a 0]
      have ht₀1 : t₀ < 1 := by dsimp [t₀]; linarith [max_lt (show a < 1 from ha1) zero_lt_one]
      have ht₀a : a < t₀ := by dsimp [t₀]; linarith [le_max_left a 0, max_lt (show a < 1 from ha1) zero_lt_one]
      exact ⟨t₀, ⟨ht₀0, ht₀1⟩, ha_ev ⟨ht₀a, ht₀1⟩⟩
    have hconn : IsPreconnected ((fun t : ℝ => f ((t : ℂ) * v)) '' Ioo 0 1) :=
      isPreconnected_Ioo.image _ hcont
    have hcomp_eq : connectedComponentIn (P.eval ⁻¹' tangentDisc v s) (f ((t₀ : ℂ) * v)) = Us :=
      (connectedComponentIn_eq ht₀_Us).symm
    intro t ht0 ht1
    rw [← hcomp_eq]
    exact hconn.subset_connectedComponentIn ⟨t₀, ht₀_mem, rfl⟩
      (by rintro _ ⟨u, hu, rfl⟩; exact hpre u hu) ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hf_inter_Us : ∀ w ∈ Metric.ball (0 : ℂ) ρ ∩ tangentDisc v s, f w ∈ Us := by
    have hconv : Convex ℝ (Metric.ball (0 : ℂ) ρ ∩ tangentDisc v s) :=
      (convex_ball 0 ρ).inter (by
        have heq : tangentDisc v s = Metric.ball ((s : ℂ) * v) (s * ‖v‖) := by
          ext w; simp [tangentDisc, Metric.mem_ball, dist_eq_norm]
        rw [heq]; exact convex_ball _ _)
    have hcont : ContinuousOn f (Metric.ball (0 : ℂ) ρ ∩ tangentDisc v s) :=
      hinv.2.1.continuousOn.mono inter_subset_left
    have hhalf_mem : ((1 / 2 : ℝ) : ℂ) * v ∈ Metric.ball (0 : ℂ) ρ ∩ tangentDisc v s := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), hv_norm]
        linarith
      · change ‖((1 / 2 : ℝ) : ℂ) * v - (s : ℂ) * v‖ < s * ‖v‖
        have heq : ((1 / 2 : ℝ) : ℂ) * v - (s : ℂ) * v = ((1 / 2 - s : ℝ) : ℂ) * v := by push_cast; ring
        rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_lt_mul_of_pos_right (abs_lt.mpr ⟨by linarith, by linarith⟩) hv_pos
    have hhalf_Us : f (((1 / 2 : ℝ) : ℂ) * v) ∈ Us := hrad_Us (1 / 2) (by norm_num) (by norm_num)
    have hcomp_eq : connectedComponentIn (P.eval ⁻¹' tangentDisc v s) (f (((1 / 2 : ℝ) : ℂ) * v)) = Us :=
      (connectedComponentIn_eq hhalf_Us).symm
    have hsub : f '' (Metric.ball (0 : ℂ) ρ ∩ tangentDisc v s) ⊆
        connectedComponentIn (P.eval ⁻¹' tangentDisc v s) (f (((1 / 2 : ℝ) : ℂ) * v)) :=
      (hconv.isPreconnected.image f hcont).subset_connectedComponentIn
        ⟨_, hhalf_mem, rfl⟩ (by rintro _ ⟨w, hw, rfl⟩; show P.eval (f w) ∈ tangentDisc v s; rw [hinv.2.2.2.1 w hw.1]; exact hw.2)
    intro w hw
    rw [← hcomp_eq]
    exact hsub ⟨w, hw, rfl⟩
  -- Step 2: Riemann map `φ : Us ≃ 𝔻` with inverse `ψ : 𝔻 ≃ Us`
  obtain ⟨φ, ψ, hφ_diff, hψ_diff, hφ_bij, hψ_bij, hψφ, hφψ, _, _, _⟩ :=
    riemann_mapping_of_hasSqrt (isAnalyticallySimplyConnected_of_hasNoHoles hUs_noHoles)
      (fun huniv => h0_not_Us (by rw [huniv]; trivial)) hc₁_Us
  -- Step 3: Coordinate `w(u) = 2 s v u / (u + 1)` on half-disc `H_δ`, and boundary limit `‖φ(f(w(u)))‖ → 1`
  let wMap : ℂ → ℂ := fun u => 2 * (s : ℂ) * v * u / (u + 1)
  let δ₀ : ℝ := min (1 / 2) (1 / (8 * s))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_le : δ₀ ≤ 1 / 2 := min_le_left _ _
  have hwMap_den_ne : ∀ u : ℂ, ‖u‖ ≤ δ₀ → u + 1 ≠ 0 := by
    intro u hu h0
    have : ‖u‖ = 1 := by
      have : u = -1 := eq_neg_of_add_eq_zero_left h0
      rw [this, norm_neg, norm_one]
    linarith
  have hwMap_ball : ∀ u : ℂ, ‖u‖ ≤ δ₀ → wMap u ∈ Metric.ball (0 : ℂ) ρ := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right]
    have hden_ge : 1 / 2 ≤ ‖u + 1‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (-u)
      rw [norm_one, norm_neg, sub_neg_eq_add, add_comm] at h1
      linarith
    have hnum : ‖2 * (s : ℂ) * v * u‖ ≤ 2 * s * ρ * δ₀ := by
      rw [norm_mul, norm_mul, norm_mul, norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hs_pos), hv_norm]
      have : 0 ≤ 2 * s * ρ := by positivity
      nlinarith
    dsimp [wMap]
    rw [norm_div, div_lt_iff₀ (by linarith)]
    have hδ_s : δ₀ ≤ 1 / (8 * s) := min_le_right _ _
    have h1 : 2 * s * ρ * δ₀ ≤ ρ / 4 := by
      have : 2 * s * δ₀ ≤ 1 / 4 := by
        have h2 := mul_le_mul_of_nonneg_left hδ_s (by positivity : 0 ≤ 2 * s)
        have h3 : 2 * s * (1 / (8 * s)) = 1 / 4 := by field_simp [ne_of_gt hs_pos]; ring
        linarith
      nlinarith
    nlinarith
  have hwMap_W : ∀ u : ℂ, u ≠ 0 → u + 1 ≠ 0 →
      (s : ℂ) * v / wMap u - (1 / 2 : ℂ) = 1 / (2 * u) := by
    intro u hu hu1
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
    dsimp [wMap]
    field_simp [hsc, hv_ne, hu, hu1]
    ring
  have hwMap_in_Δ : ∀ u : ℂ, ‖u‖ ≤ δ₀ → 0 < u.re → wMap u ∈ tangentDisc v s := by
    intro u hu hre
    have hu_ne : u ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre; linarith
    have hu1 : u + 1 ≠ 0 := hwMap_den_ne u hu
    have hw_ne : wMap u ≠ 0 := div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos))) hv_ne) hu_ne) hu1
    rw [mem_tangentDisc_iff_re_pos hs_pos hw_ne, hwMap_W u hu_ne hu1]
    rw [one_div, Complex.inv_re]
    have hre2 : (2 * u).re = 2 * u.re := by simp
    rw [hre2]
    exact div_pos (by linarith) (Complex.normSq_pos.mpr (mul_ne_zero two_ne_zero hu_ne))
  have hwMap_not_Δ_imag : ∀ y : ℝ, |y| ≤ δ₀ → wMap ((y : ℂ) * Complex.I) ∉ tangentDisc v s := by
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0
      change ¬ ‖wMap ((0 : ℝ) * Complex.I) - (s : ℂ) * v‖ < s * ‖v‖
      simp [wMap, abs_of_pos hs_pos]
    · have hu_ne : (y : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy0) Complex.I_ne_zero
      have hu_norm : ‖(y : ℂ) * Complex.I‖ ≤ δ₀ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; exact hy
      have hu1 : (y : ℂ) * Complex.I + 1 ≠ 0 := hwMap_den_ne _ hu_norm
      have hw_ne : wMap ((y : ℂ) * Complex.I) ≠ 0 := div_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos))) hv_ne) hu_ne) hu1
      rw [mem_tangentDisc_iff_re_pos hs_pos hw_ne, hwMap_W _ hu_ne hu1]
      rw [one_div, Complex.inv_re]
      simp [Complex.mul_re]
  let g : ℂ → ℂ := fun u => φ (f (wMap u))
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 δ₀ ∩ {u : ℂ | 0 < u.re}) := by
    intro u ⟨hu1, hu2⟩
    have hu_le : ‖u‖ ≤ δ₀ := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hu1)
    have hw_d : DifferentiableAt ℂ wMap u :=
      ((differentiableAt_const _).mul differentiableAt_id).div
        (differentiableAt_id.add (differentiableAt_const 1)) (hwMap_den_ne u hu_le)
    have hf_d : DifferentiableAt ℂ f (wMap u) :=
      hinv.2.1.differentiableAt (Metric.isOpen_ball.mem_nhds (hwMap_ball u hu_le))
    have hfw_Us : f (wMap u) ∈ Us := hf_inter_Us (wMap u) ⟨hwMap_ball u hu_le, hwMap_in_Δ u hu_le hu2⟩
    have hφ_d : DifferentiableAt ℂ φ (f (wMap u)) :=
      hφ_diff.differentiableAt (hUs_open.mem_nhds hfw_Us)
    exact (hφ_d.comp (wMap u) hf_d |>.comp u hw_d).differentiableWithinAt
  have hg_lt1 : ∀ u ∈ Metric.closedBall (0 : ℂ) δ₀, 0 < u.re → ‖g u‖ < 1 := by
    intro u hu hre
    have hu_le : ‖u‖ ≤ δ₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hfw_Us : f (wMap u) ∈ Us := hf_inter_Us (wMap u) ⟨hwMap_ball u hu_le, hwMap_in_Δ u hu_le hre⟩
    exact mem_ball_zero_iff.mp (hφ_bij.mapsTo hfw_Us)
  -- Boundary limit `‖g u‖ → 1` as `u → i y` (`|y| ≤ δ₀`) from `closedBall 0 δ₀ ∩ {Re > 0}`
  have hg_bdry : ∀ y : ℝ, |y| ≤ δ₀ →
      Tendsto (fun u => ‖g u‖) (𝓝[Metric.closedBall (0 : ℂ) δ₀ ∩ {u : ℂ | 0 < u.re}] ((y : ℂ) * Complex.I)) (𝓝 1) := by
    intro y hy
    rw [Metric.tendsto_nhds]
    intro ε hε
    by_contra hnot
    -- Extract sequence `u_n → i y` in `closedBall 0 δ₀ ∩ {Re > 0}` with `‖g (u_n)‖ ≤ 1 - ε`!
    have hex_seq : ∀ n : ℕ, ∃ u ∈ Metric.closedBall (0 : ℂ) δ₀ ∩ {u : ℂ | 0 < u.re},
        dist u ((y : ℂ) * Complex.I) < 1 / ((n : ℝ) + 1) ∧ ε ≤ |‖g u‖ - 1| := by
      intro n
      by_contra hall
      push Not at hall
      apply hnot
      refine Filter.eventually_of_mem
        (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds ((y : ℂ) * Complex.I) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))) ?_
      rintro u ⟨huS, huB⟩
      rw [Real.dist_eq]
      exact hall u huS (by simpa [Metric.mem_ball] using huB)
    choose u hu_mem hu_dist hu_eps using hex_seq
    have hu_lim : Tendsto u atTop (𝓝 ((y : ℂ) * Complex.I)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun n hn => ?_⟩
      have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact lt_trans (hu_dist n) (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hle) hN)
    have hgu_le : ∀ n, g (u n) ∈ Metric.closedBall (0 : ℂ) (1 - min ε (1 / 2)) := by
      intro n
      have hlt1 := hg_lt1 (u n) (hu_mem n).1 (hu_mem n).2
      have hge := hu_eps n
      rw [abs_of_neg (by linarith)] at hge
      rw [Metric.mem_closedBall, dist_zero_right]
      have : min ε (1 / 2) ≤ ε := min_le_left _ _
      linarith
    obtain ⟨ζ_lim, hζ_cb, φ_sub, hφ_mono, hζ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) (1 - min ε (1 / 2))).tendsto_subseq hgu_le
    have hζ_ball : ζ_lim ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hζ_cb
      rw [Metric.mem_ball, dist_zero_right]
      have : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
      linarith
    have hψ_cont : ContinuousAt ψ ζ_lim :=
      (hψ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ_ball)).continuousAt
    have hfw_sub_lim1 : Tendsto (fun k => f (wMap (u (φ_sub k)))) atTop (𝓝 (ψ ζ_lim)) := by
      have h1 := hψ_cont.tendsto.comp hζ_lim
      refine h1.congr (fun k => ?_)
      have hmem_Us : f (wMap (u (φ_sub k))) ∈ Us :=
        hf_inter_Us _ ⟨hwMap_ball _ (by simpa [Metric.mem_closedBall, dist_zero_right] using (hu_mem (φ_sub k)).1),
          hwMap_in_Δ _ (by simpa [Metric.mem_closedBall, dist_zero_right] using (hu_mem (φ_sub k)).1) (hu_mem (φ_sub k)).2⟩
      exact hψφ _ hmem_Us
    have hfw_cont : ContinuousAt (fun z => f (wMap z)) ((y : ℂ) * Complex.I) := by
      have hy_le : ‖(y : ℂ) * Complex.I‖ ≤ δ₀ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; exact hy
      have hw_d : ContinuousAt wMap ((y : ℂ) * Complex.I) := by
        have hnum : ContinuousAt (fun u : ℂ => 2 * (s : ℂ) * v * u) ((y : ℂ) * Complex.I) := by fun_prop
        have hden : ContinuousAt (fun u : ℂ => u + 1) ((y : ℂ) * Complex.I) := by fun_prop
        exact hnum.div hden (hwMap_den_ne _ hy_le)
      have hf_d : ContinuousAt f (wMap ((y : ℂ) * Complex.I)) :=
        (hinv.2.1.differentiableAt (Metric.isOpen_ball.mem_nhds (hwMap_ball _ hy_le))).continuousAt
      exact hf_d.comp hw_d
    have hfw_sub_lim2 : Tendsto (fun k => f (wMap (u (φ_sub k)))) atTop (𝓝 (f (wMap ((y : ℂ) * Complex.I)))) :=
      hfw_cont.tendsto.comp (hu_lim.comp hφ_mono.tendsto_atTop)
    have heq : ψ ζ_lim = f (wMap ((y : ℂ) * Complex.I)) := tendsto_nhds_unique hfw_sub_lim1 hfw_sub_lim2
    have hmem_Us : f (wMap ((y : ℂ) * Complex.I)) ∈ Us := heq ▸ hψ_bij.mapsTo hζ_ball
    have hP_in : P.eval (f (wMap ((y : ℂ) * Complex.I))) ∈ tangentDisc v s :=
      connectedComponentIn_subset (P.eval ⁻¹' tangentDisc v s) c₁ hmem_Us
    have hy_le : ‖(y : ℂ) * Complex.I‖ ≤ δ₀ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]; exact hy
    rw [hinv.2.2.2.1 _ (hwMap_ball _ hy_le)] at hP_in
    exact hwMap_not_Δ_imag y hy hP_in
  -- Step 4: Shrink to `η ∈ (0, δ₀)` where `1/2 < ‖g u‖ < 1` on `closedBall 0 η ∩ {Re > 0}`, apply odd reflection!
  obtain ⟨η₀, hη₀_pos, hη₀_half⟩ : ∃ η₀ > 0, ∀ u ∈ Metric.closedBall (0 : ℂ) δ₀ ∩ {u : ℂ | 0 < u.re},
      ‖u‖ < η₀ → 1 / 2 < ‖g u‖ := by
    have h0 := Metric.tendsto_nhds.mp (hg_bdry 0 (by simp [le_of_lt hδ₀_pos])) (1 / 2) (by norm_num)
    have h0' : {u : ℂ | dist ‖g u‖ 1 < 1 / 2} ∈ 𝓝[Metric.closedBall (0 : ℂ) δ₀ ∩ {u : ℂ | 0 < u.re}] (0 : ℂ) :=
      Filter.eventually_iff.mp (by simpa only [Complex.ofReal_zero, zero_mul] using h0)
    obtain ⟨η₀, hη₀, hball⟩ := Metric.mem_nhdsWithin_iff.mp h0'
    refine ⟨η₀, hη₀, fun u hu hnorm => ?_⟩
    have hdist : dist ‖g u‖ 1 < 1 / 2 := hball ⟨by simpa [Metric.mem_ball, dist_zero_right] using hnorm, hu⟩
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  set η : ℝ := min (δ₀ / 2) (η₀ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ₀_pos) (half_pos hη₀_pos)
  have hη_lt_δ₀ : η < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hη_lt_η₀ : η < η₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hg_gt_half : ∀ u ∈ Metric.closedBall (0 : ℂ) η, 0 < u.re → 1 / 2 < ‖g u‖ := by
    intro u hu hre
    have hu_le : ‖u‖ ≤ η := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    exact hη₀_half u ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith, hre⟩ (by linarith)
  let hLog : ℂ → ℝ := fun u => if 0 < u.re then -Real.log ‖g u‖ else 0
  have hhLog_harm : InnerProductSpace.HarmonicOnNhd hLog (Metric.ball 0 η ∩ {u : ℂ | 0 < u.re}) := by
    intro u ⟨hu1, hu2⟩
    have hopen : IsOpen (Metric.ball (0 : ℂ) η ∩ {w : ℂ | 0 < w.re}) :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hgu_ne : g u ≠ 0 := by
      have := hg_gt_half u (Metric.ball_subset_closedBall hu1) hu2
      exact norm_pos_iff.mp (by linarith)
    have hg_an : AnalyticAt ℂ g u :=
      (hg_diff.mono (inter_subset_inter_left _ (Metric.ball_subset_ball (le_of_lt hη_lt_δ₀)))).analyticAt
        (hopen.mem_nhds ⟨hu1, hu2⟩)
    have hharm_log : InnerProductSpace.HarmonicAt (fun w => -Real.log ‖g w‖) u :=
      (hg_an.harmonicAt_log_norm hgu_ne).neg
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mpr hharm_log
    filter_upwards [hopen.mem_nhds ⟨hu1, hu2⟩] with w ⟨_, hw2⟩
    dsimp [hLog]; rw [ite_eq_left (show 0 < w.re from hw2)]
  have hhLog_cont : ContinuousOn hLog (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}) := by
    intro u ⟨hu_cb, hu_re⟩
    by_cases hre0 : u.re = 0
    · have hu_im : u = (u.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre0]
      have him_le : |u.im| ≤ δ₀ := le_trans (Complex.abs_im_le_norm u)
        (le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hu_cb) (le_of_lt hη_lt_δ₀))
      have hlim_norm := (hg_bdry u.im him_le).mono_left
        (nhdsWithin_mono _ (inter_subset_inter_left _ (Metric.closedBall_subset_closedBall (le_of_lt hη_lt_δ₀))))
      have hlim_log : Tendsto (fun w => -Real.log ‖g w‖)
          (𝓝[Metric.closedBall (0 : ℂ) η ∩ {w : ℂ | 0 < w.re}] u) (𝓝 0) := by
        rw [hu_im]
        have h1 := ((Real.continuousAt_log one_ne_zero).neg.tendsto).comp hlim_norm
        simpa [Function.comp_def, Real.log_one] using h1
      rw [ContinuousWithinAt, show hLog u = 0 by dsimp [hLog]; rw [ite_eq_right (by linarith)], Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hlim_log ε hε)
      refine Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds u hδ)) ?_
      rintro w ⟨⟨hw_cb, hw_re⟩, hw_ball⟩
      by_cases hw0 : 0 < w.re
      · dsimp [hLog]; rw [ite_eq_left hw0]
        exact hδ_ball ⟨hw_ball, ⟨hw_cb, hw0⟩⟩
      · dsimp [hLog]; rw [ite_eq_right hw0, dist_self]; exact hε
    · have hu_pos : 0 < u.re := lt_of_le_of_ne hu_re (Ne.symm hre0)
      have hu_δ₀ : u ∈ Metric.ball (0 : ℂ) δ₀ ∩ {w : ℂ | 0 < w.re} :=
        ⟨Metric.closedBall_subset_ball hη_lt_δ₀ hu_cb, hu_pos⟩
      have hopen : IsOpen (Metric.ball (0 : ℂ) δ₀ ∩ {w : ℂ | 0 < w.re}) :=
        Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
      have hg_cont : ContinuousAt g u := (hg_diff.differentiableAt (hopen.mem_nhds hu_δ₀)).continuousAt
      have hgu_ne : ‖g u‖ ≠ 0 := ne_of_gt (lt_trans (by norm_num) (hg_gt_half u hu_cb hu_pos))
      have hcont_at : ContinuousAt (fun w => -Real.log ‖g w‖) u :=
        (ContinuousAt.comp (g := Real.log) (f := fun w => ‖g w‖) (Real.continuousAt_log hgu_ne) hg_cont.norm).neg
      have hev : hLog =ᶠ[𝓝 u] fun w => -Real.log ‖g w‖ := by
        have hu_rhp : u ∈ rightHalfPlane := hu_pos
        filter_upwards [isOpen_rightHalfPlane.mem_nhds hu_rhp] with w hw
        dsimp [hLog]
        rw [ite_eq_left (show 0 < w.re from hw)]
      exact (hcont_at.congr hev.symm).continuousWithinAt
  have hhLog_pos : ∀ u ∈ Metric.closedBall (0 : ℂ) η, 0 < u.re → 0 < hLog u := by
    intro u hu hre
    dsimp [hLog]; rw [ite_eq_left hre]
    have hlt1 := hg_lt1 u (Metric.closedBall_subset_closedBall (le_of_lt hη_lt_δ₀) hu) hre
    have hpos := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (hg_gt_half u hu hre)
    have : Real.log ‖g u‖ < 0 := Real.log_neg hpos hlt1
    linarith
  have hhLog_zero : ∀ y : ℝ, |y| ≤ η → hLog ((y : ℂ) * Complex.I) = 0 := by
    intro y _; dsimp [hLog]; rw [ite_eq_right (by simp)]
  obtain ⟨G, α, hα_pos, hG_diff, hG0, hG_deriv0, hG_re⟩ :=
    odd_reflection_holomorphic_extension hη_pos hhLog_harm hhLog_cont hhLog_pos hhLog_zero
  -- Step 5: On `H_η := ball 0 η ∩ {Re > 0}`, `g u * exp (G u)` has constant modulus `1`, hence equals `e₀`!
  set Hη : Set ℂ := Metric.ball (0 : ℂ) η ∩ {u : ℂ | 0 < u.re}
  have hHη_open : IsOpen Hη := Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hHη_conn : IsPreconnected Hη := by
    have hrhp_conv : Convex ℝ {u : ℂ | 0 < u.re} := by
      intro x hx y hy a b ha hb hab
      change 0 < (a • x + b • y).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith [show 0 < y.re from hy]
      · nlinarith [show 0 < x.re from hx, show 0 < y.re from hy]
    exact ((convex_ball (0 : ℂ) η).inter hrhp_conv).isPreconnected
  have hnorm_geG : ∀ u ∈ Hη, ‖g u * Complex.exp (G u)‖ = 1 := by
    intro u ⟨hu1, hu2⟩
    rw [norm_mul, Complex.norm_exp, hG_re u hu1 hu2]
    dsimp [hLog]; rw [ite_eq_left (show 0 < u.re from hu2), Real.exp_neg, Real.exp_log (lt_trans (by norm_num) (hg_gt_half u (Metric.ball_subset_closedBall hu1) hu2))]
    exact mul_inv_cancel₀ (ne_of_gt (lt_trans (by norm_num) (hg_gt_half u (Metric.ball_subset_closedBall hu1) hu2)))
  have hu₀_mem : ((η / 2 : ℝ) : ℂ) ∈ Hη := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    · simp; linarith
  set e₀ : ℂ := g ((η / 2 : ℝ) : ℂ) * Complex.exp (G ((η / 2 : ℝ) : ℂ))
  have he₀_norm : ‖e₀‖ = 1 := hnorm_geG _ hu₀_mem
  have he₀_ne : e₀ ≠ 0 := norm_pos_iff.mp (by rw [he₀_norm]; exact one_pos)
  have hg_eq_exp : ∀ u ∈ Hη, g u = e₀ * Complex.exp (-G u) := by
    have hdiff_prod : DifferentiableOn ℂ (fun u => g u * Complex.exp (G u)) Hη :=
      (hg_diff.mono (inter_subset_inter_left _ (Metric.ball_subset_ball (le_of_lt hη_lt_δ₀)))).mul
        (hG_diff.mono inter_subset_left).cexp
    have hmax : IsMaxOn (fun u => ‖g u * Complex.exp (G u)‖) Hη ((η / 2 : ℝ) : ℂ) := by
      intro u hu
      change ‖g u * Complex.exp (G u)‖ ≤ ‖g ((η / 2 : ℝ) : ℂ) * Complex.exp (G ((η / 2 : ℝ) : ℂ))‖
      rw [hnorm_geG u hu, hnorm_geG _ hu₀_mem]
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hHη_conn hHη_open hdiff_prod hu₀_mem hmax
    intro u hu
    have h1 : g u * Complex.exp (G u) = e₀ := hconst hu
    calc g u = (g u * Complex.exp (G u)) * Complex.exp (-G u) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      _ = e₀ * Complex.exp (-G u) := by rw [h1]
  -- Step 6: Define `ξ z := ((α / 4 : ℝ) : ℂ) * (e₀ + φ z) / (e₀ - φ z)` and verify all properties!
  let ξ : ℂ → ℂ := fun z => ((α / 4 : ℝ) : ℂ) * (e₀ + φ z) / (e₀ - φ z)
  have hden_ne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, e₀ - ζ ≠ 0 := by
    intro ζ hζ h0
    have h1 : ζ = e₀ := (sub_eq_zero.mp h0).symm
    rw [h1, Metric.mem_ball, dist_zero_right, he₀_norm] at hζ
    exact lt_irrefl 1 hζ
  have hξ_diff : DifferentiableOn ℂ ξ Us := by
    intro z hz
    have hφz := hφ_bij.mapsTo hz
    exact ((differentiableWithinAt_const _).mul ((differentiableWithinAt_const e₀).add (hφ_diff z hz))).div
      ((differentiableWithinAt_const e₀).sub (hφ_diff z hz)) (hden_ne (φ z) hφz)
  have hξ_bij : BijOn ξ Us rightHalfPlane := by
    have hre_pos : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 0 < (((α / 4 : ℝ) : ℂ) * (e₀ + ζ) / (e₀ - ζ)).re := by
      intro ζ hζ
      have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
      have hne := hden_ne ζ hζ
      have hre_cay : ((e₀ + ζ) / (e₀ - ζ)).re = (1 - ‖ζ‖ ^ 2) / ‖e₀ - ζ‖ ^ 2 := by
        rw [Complex.div_re, Complex.normSq_eq_norm_sq]
        have hnum : (e₀ + ζ).re * (e₀ - ζ).re + (e₀ + ζ).im * (e₀ - ζ).im = 1 - ‖ζ‖ ^ 2 := by
          have he1 : e₀.re ^ 2 + e₀.im ^ 2 = 1 := by
            have := Complex.normSq_eq_norm_sq e₀
            rw [he₀_norm, one_pow, Complex.normSq_apply] at this; linarith
          have hζ2 : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by
            have := Complex.normSq_eq_norm_sq ζ
            rw [Complex.normSq_apply] at this; linarith
          simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
          linarith
        rw [← add_div, hnum]
      rw [mul_div_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre_cay]
      exact mul_pos (by linarith) (div_pos (by nlinarith [norm_nonneg ζ]) (sq_pos_of_pos (norm_pos_iff.mpr hne)))
    refine ⟨fun z hz => hre_pos (φ z) (hφ_bij.mapsTo hz), ?_, ?_⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      have h1 := hden_ne (φ z₁) (hφ_bij.mapsTo hz₁)
      have h2 := hden_ne (φ z₂) (hφ_bij.mapsTo hz₂)
      have hαc : ((α / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      dsimp [ξ] at heq
      have hdiv : (e₀ + φ z₁) / (e₀ - φ z₁) = (e₀ + φ z₂) / (e₀ - φ z₂) := by
        rw [mul_div_assoc, mul_div_assoc] at heq
        exact mul_left_cancel₀ hαc heq
      have hcross : (e₀ + φ z₁) * (e₀ - φ z₂) = (e₀ + φ z₂) * (e₀ - φ z₁) :=
        (div_eq_div_iff h1 h2).mp hdiv
      have hφeq : φ z₁ = φ z₂ := by
        have h3 : 2 * e₀ * (φ z₁ - φ z₂) = 0 := by linear_combination hcross
        exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (mul_ne_zero two_ne_zero he₀_ne))
      exact hφ_bij.injOn hz₁ hz₂ hφeq
    · intro w hw
      have hw_re : 0 < w.re := hw
      have hden : w + ((α / 4 : ℝ) : ℂ) ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
        linarith
      let ζ : ℂ := e₀ * (w - ((α / 4 : ℝ) : ℂ)) / (w + ((α / 4 : ℝ) : ℂ))
      have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        dsimp [ζ]
        rw [norm_div, norm_mul, he₀_norm, one_mul, div_lt_one (norm_pos_iff.mpr hden)]
        have hdiff : ‖w + ((α / 4 : ℝ) : ℂ)‖ ^ 2 - ‖w - ((α / 4 : ℝ) : ℂ)‖ ^ 2 = α * w.re := by
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
            Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.ofReal_re, Complex.ofReal_im]
          ring
        have hpos : 0 < α * w.re := mul_pos hα_pos hw_re
        nlinarith [norm_nonneg (w + ((α / 4 : ℝ) : ℂ)), norm_nonneg (w - ((α / 4 : ℝ) : ℂ))]
      refine ⟨ψ ζ, hψ_bij.mapsTo hζ_ball, ?_⟩
      dsimp [ξ]
      rw [hφψ ζ hζ_ball]
      have hne_sub : e₀ - ζ ≠ 0 := hden_ne ζ hζ_ball
      have h1 : e₀ + ζ = 2 * e₀ * w / (w + ((α / 4 : ℝ) : ℂ)) := by
        dsimp [ζ]; field_simp [hden]; ring
      have h2 : e₀ - ζ = 2 * e₀ * ((α / 4 : ℝ) : ℂ) / (w + ((α / 4 : ℝ) : ℂ)) := by
        dsimp [ζ]; field_simp [hden]; ring
      rw [h1, h2]
      have hαc : ((α / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      field_simp [hden, he₀_ne, hαc]
  -- Step 7: Asymptotics near `u = 0` via `dslope`!
  let E : ℂ → ℂ := fun u => 1 - Complex.exp (-G u)
  have hE_diff : DifferentiableOn ℂ E (Metric.ball 0 η) :=
    (differentiableOn_const 1).sub hG_diff.neg.cexp
  have hE0 : E 0 = 0 := by simp [E, hG0]
  have hE_deriv0 : HasDerivAt E (α : ℂ) 0 := by
    have hG_at : HasDerivAt G (α : ℂ) 0 := by
      have h1 := (hG_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos))).hasDerivAt
      rwa [hG_deriv0] at h1
    have hG_neg : HasDerivAt (fun u => -G u) (-(α : ℂ)) 0 := hG_at.neg
    have h1 := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub hG_neg.cexp
    have h2 : (0 : ℂ) - Complex.exp (-G 0) * -(α : ℂ) = (α : ℂ) := by rw [hG0]; simp
    rw [h2] at h1; exact h1
  let q₁ : ℂ → ℂ := dslope E 0
  have hq₁_diff : DifferentiableOn ℂ q₁ (Metric.ball 0 η) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos))).mpr hE_diff
  have hq₁0 : q₁ 0 = (α : ℂ) := by
    dsimp [q₁]; rw [dslope_same, hE_deriv0.deriv]
  have hE_eq : ∀ u : ℂ, u * q₁ u = E u := fun u => by
    simpa [q₁, hE0, smul_eq_mul] using sub_smul_dslope E 0 u
  let N : ℂ → ℂ := fun u => ((α / 4 : ℝ) : ℂ) * (1 + Complex.exp (-G u)) - q₁ u / 2
  have hN_diff : DifferentiableOn ℂ N (Metric.ball 0 η) :=
    ((differentiableOn_const _).mul ((differentiableOn_const 1).add hG_diff.neg.cexp)).sub (hq₁_diff.div_const 2)
  have hN0 : N 0 = 0 := by
    dsimp [N]; rw [hG0, hq₁0, neg_zero, Complex.exp_zero]; push_cast; ring
  let q₂ : ℂ → ℂ := dslope N 0
  have hq₂_diff : DifferentiableOn ℂ q₂ (Metric.ball 0 η) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos))).mpr hN_diff
  have hN_eq : ∀ u : ℂ, u * q₂ u = N u := fun u => by
    simpa [q₂, hN0, smul_eq_mul] using sub_smul_dslope N 0 u
  have hq₁_cont0 : ContinuousAt q₁ 0 :=
    (hq₁_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos))).continuousAt
  have hq₂_cont0 : ContinuousAt q₂ 0 :=
    (hq₂_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos))).continuousAt
  have hαc_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hα_pos)
  have hdiff_cont0 : ContinuousAt (fun u => q₂ u / q₁ u) 0 :=
    hq₂_cont0.div hq₁_cont0 (by rwa [hq₁0])
  obtain ⟨η₁, hη₁_pos, hη₁_lt, hη₁_bd⟩ :
      ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ < η ∧ ∃ C : ℝ, ∀ u ∈ Metric.ball (0 : ℂ) η₁, ‖q₂ u / q₁ u‖ ≤ C ∧ q₁ u ≠ 0 := by
    obtain ⟨r₁, hr₁, hr₁_bd⟩ := Metric.continuousAt_iff.mp hdiff_cont0 1 zero_lt_one
    obtain ⟨r₂, hr₂, hr₂_ne⟩ := Metric.mem_nhds_iff.mp (hq₁_cont0.eventually_ne (by rwa [hq₁0]))
    refine ⟨min (min r₁ r₂) (η / 2), lt_min (lt_min hr₁ hr₂) (half_pos hη_pos),
      lt_of_le_of_lt (min_le_right _ _) (by linarith), ‖q₂ 0 / q₁ 0‖ + 1, fun u hu => ?_⟩
    have hu1 : dist u 0 < r₁ := lt_of_lt_of_le (by simpa [Metric.mem_ball] using hu)
      (le_trans (min_le_left _ _) (min_le_left _ _))
    have hu2 : u ∈ Metric.ball (0 : ℂ) r₂ := Metric.ball_subset_ball
      (le_trans (min_le_left _ _) (min_le_right _ _)) hu
    have hd := hr₁_bd hu1
    rw [dist_eq_norm] at hd
    refine ⟨?_, hr₂_ne hu2⟩
    have htri := norm_sub_norm_le (q₂ u / q₁ u) (q₂ 0 / q₁ 0)
    linarith
  rcases hη₁_bd with ⟨C_asymp, hC_asymp⟩
  -- Key identity on `Hη`: `ξ (f (wMap u)) - 1 / (2 * u) = q₂ u / q₁ u`!
  have hξ_diff_eq : ∀ u ∈ Hη, u ∈ Metric.ball (0 : ℂ) η₁ →
      ξ (f (wMap u)) - 1 / (2 * u) = q₂ u / q₁ u := by
    intro u hu hu1
    have hu_ne : u ≠ 0 := fun h0 => by have hu2 : 0 < u.re := hu.2; rw [h0, Complex.zero_re] at hu2; linarith
    have hq1_ne : q₁ u ≠ 0 := (hC_asymp u hu1).2
    have hφ_eq : φ (f (wMap u)) = e₀ * Complex.exp (-G u) := hg_eq_exp u hu
    have hξ_val : ξ (f (wMap u)) = ((α / 4 : ℝ) : ℂ) * (1 + Complex.exp (-G u)) / (u * q₁ u) := by
      dsimp [ξ]
      rw [hφ_eq]
      have h1 : e₀ + e₀ * Complex.exp (-G u) = e₀ * (1 + Complex.exp (-G u)) := by ring
      have h2 : e₀ - e₀ * Complex.exp (-G u) = e₀ * (u * q₁ u) := by rw [hE_eq u]; dsimp [E]; ring
      rw [h1, h2]
      field_simp [he₀_ne, hu_ne, hq1_ne]
    rw [hξ_val]
    have hN_val := hN_eq u
    dsimp [N] at hN_val
    have hN_val' : ((α / 4 : ℝ) : ℂ) * (1 + Complex.exp (-G u)) = q₁ u / 2 + u * q₂ u := by
      linear_combination -hN_val
    rw [hN_val']
    field_simp [hu_ne, hq1_ne]
    ring
  -- Deduce `O(1)` bound in the `W`-coordinate for `‖W‖ ≥ R₀`!
  have hW_asymp : ∃ (R₀ C : ℝ), 0 < R₀ ∧ ∀ W : ℂ, 0 < W.re → s < ‖W + (1 / 2 : ℂ)‖ → R₀ ≤ ‖W‖ →
      ‖ξ (f ((s : ℂ) * v / (W + (1 / 2 : ℂ)))) - W‖ ≤ C := by
    refine ⟨1 / η₁, C_asymp, by positivity, fun W hWre hWs hWR => ?_⟩
    have hW_ne : W ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hWre; linarith
    have hW12_ne : W + (1 / 2 : ℂ) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [Complex.add_re, show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num, Complex.zero_re] at this
      linarith
    let u : ℂ := 1 / (2 * W)
    have hu_re : 0 < u.re := by
      dsimp [u]; rw [one_div, Complex.inv_re]
      exact div_pos (by simp; linarith) (Complex.normSq_pos.mpr (mul_ne_zero two_ne_zero hW_ne))
    have hu_norm : ‖u‖ < η₁ := by
      dsimp [u]
      rw [one_div, norm_inv, norm_mul, norm_ofNat]
      have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW_ne
      have h1 : 2 / η₁ ≤ 2 * ‖W‖ := by
        have := mul_le_mul_of_nonneg_left hWR (by norm_num : (0 : ℝ) ≤ 2)
        linarith [show 2 * (1 / η₁) = 2 / η₁ by ring]
      rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
      have : 2 * ‖W‖ * η₁ ≥ 2 := by
        have := mul_le_mul_of_nonneg_right h1 (le_of_lt hη₁_pos)
        rwa [div_mul_cancel₀ _ (ne_of_gt hη₁_pos)] at this
      linarith
    have hu_ball1 : u ∈ Metric.ball (0 : ℂ) η₁ := mem_ball_zero_iff.mpr hu_norm
    have hu_Hη : u ∈ Hη := ⟨Metric.ball_subset_ball (le_of_lt hη₁_lt) hu_ball1, hu_re⟩
    have hw_eq : wMap u = (s : ℂ) * v / (W + (1 / 2 : ℂ)) := by
      dsimp [wMap, u]
      have h1 : (1 : ℂ) / (2 * W) + 1 = (2 * W + 1) / (2 * W) := by field_simp [hW_ne]; ring
      have h2 : 2 * W + 1 ≠ 0 := by
        intro h0; apply hW12_ne; linear_combination h0 / 2
      rw [h1]
      field_simp [hW_ne, hW12_ne, h2]
    have h12u : 1 / (2 * u) = W := by dsimp [u]; field_simp [hW_ne]
    rw [← hw_eq, ← h12u, hξ_diff_eq u hu_Hη hu_ball1]
    exact (hC_asymp u hu_ball1).1
  -- Step 8: Verify `((s v / P z - 1/2) / ξ z) → 1` as `z → 0` within `Us`, then apply `cor_2_2_kernel_secant_bound`!
  have hξ_asymp : Tendsto (fun z => ((s : ℂ) * v / P.eval z - (1 / 2 : ℂ)) / ξ z) (𝓝[Us] 0) (𝓝 1) := by
    -- Near `0`, `P` is a local diffeomorphism with `f (P z) = z`!
    have hP_an : AnalyticAt ℂ (fun z : ℂ => P.eval z) 0 :=
      (P.differentiable.differentiableOn.analyticOnNhd isOpen_univ) 0 (Set.mem_univ 0)
    have hP'_ne : deriv (fun z : ℂ => P.eval z) 0 ≠ 0 := by
      rw [(P.hasDerivAt 0).deriv, hP.2.2]; exact one_ne_zero
    set loc : ℂ → ℂ := hP_an.hasStrictDerivAt.localInverse _ _ _ hP'_ne
    have hloc_left : ∀ᶠ z in 𝓝 (0 : ℂ), loc (P.eval z) = z :=
      hP_an.hasStrictDerivAt.eventually_left_inverse hP'_ne
    have hf_eq_loc : f =ᶠ[𝓝 (0 : ℂ)] loc := by
      have hf_cont0 : ContinuousAt f 0 :=
        (hinv.2.1.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))).continuousAt
      have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), loc (P.eval (f w)) = f w :=
        hf_cont0.eventually (by rwa [hinv.2.2.1])
      filter_upwards [h1, Metric.ball_mem_nhds (0 : ℂ) hρ] with w hw1 hwB
      rw [hinv.2.2.2.1 w hwB] at hw1
      exact hw1.symm
    have hP_cont0 : ContinuousAt (fun z : ℂ => P.eval z) 0 := P.continuous.continuousAt
    have hfP_ev : ∀ᶠ z in 𝓝 (0 : ℂ), f (P.eval z) = z := by
      have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), f (P.eval z) = loc (P.eval z) :=
        hP_cont0.eventually (by rwa [show (fun z => P.eval z) 0 = 0 from hP.2.1])
      filter_upwards [h1, hloc_left] with z hz1 hz2
      exact hz1.trans hz2
    -- Map `z ↦ u(z) := P z / (2 s v - P z)` tends to `0` as `z → 0`!
    let uOfZ : ℂ → ℂ := fun z => P.eval z / (2 * (s : ℂ) * v - P.eval z)
    have h2sv_ne : 2 * (s : ℂ) * v ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos))) hv_ne
    have huOfZ_lim : Tendsto uOfZ (𝓝[Us] 0) (𝓝 0) := by
      have h1 : Tendsto uOfZ (𝓝 0) (𝓝 0) := by
        have hc : ContinuousAt uOfZ 0 :=
          hP_cont0.div (continuousAt_const.sub hP_cont0) (by simpa [hP.2.1] using h2sv_ne)
        simpa [uOfZ, hP.2.1] using hc.tendsto
      exact h1.mono_left nhdsWithin_le_nhds
    -- On `Hη`, `(1 / (2 u)) / ξ(f(wMap u)) = (2 / α) * q₁ u / (1 + exp (-G u)) → 1`!
    have hquot_lim : Tendsto (fun u => ((2 / α : ℝ) : ℂ) * q₁ u / (1 + Complex.exp (-G u))) (𝓝 0) (𝓝 1) := by
      have hG_cont0 : ContinuousAt G 0 :=
        (hG_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos))).continuousAt
      have hden_cont : ContinuousAt (fun u => 1 + Complex.exp (-G u)) 0 :=
        continuousAt_const.add hG_cont0.neg.cexp
      have hden0 : 1 + Complex.exp (-G 0) = 2 := by rw [hG0]; norm_num
      have hc : ContinuousAt (fun u => ((2 / α : ℝ) : ℂ) * q₁ u / (1 + Complex.exp (-G u))) 0 :=
        (continuousAt_const.mul hq₁_cont0).div hden_cont (by rw [hden0]; exact two_ne_zero)
      have hval : ((2 / α : ℝ) : ℂ) * q₁ 0 / (1 + Complex.exp (-G 0)) = 1 := by
        rw [hq₁0, hden0]; push_cast; field_simp [hαc_ne]
      have ht := hc.tendsto; rwa [hval] at ht
    refine (hquot_lim.comp huOfZ_lim).congr' ?_
    have hu_small : ∀ᶠ z in 𝓝[Us] 0, uOfZ z ∈ Metric.ball (0 : ℂ) η₁ :=
      huOfZ_lim.eventually (Metric.ball_mem_nhds 0 hη₁_pos)
    have hP_small : ∀ᶠ z in 𝓝[Us] 0, ‖P.eval z‖ < s * ‖v‖ := by
      have h1 : Tendsto (fun z => ‖P.eval z‖) (𝓝 0) (𝓝 0) := by
        simpa [hP.2.1] using hP_cont0.norm.tendsto
      exact (h1.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds (mul_pos hs_pos hv_pos))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hfP_ev, hu_small, hP_small] with z hzUs hfz hu1 hPs
    have hPz_Δ : P.eval z ∈ tangentDisc v s := connectedComponentIn_subset (P.eval ⁻¹' tangentDisc v s) c₁ hzUs
    have hPz_ne : P.eval z ≠ 0 := by
      intro h0
      have h1 : ‖P.eval z - (s : ℂ) * v‖ < s * ‖v‖ := hPz_Δ
      rw [h0, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at h1
      exact lt_irrefl _ h1
    have hden_ne' : 2 * (s : ℂ) * v - P.eval z ≠ 0 := by
      intro h0
      have heq : P.eval z = 2 * (s : ℂ) * v := (sub_eq_zero.mp h0).symm
      rw [heq, norm_mul, norm_mul, norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at hPs
      linarith [mul_pos hs_pos hv_pos]
    set u := uOfZ z
    have hu_ne : u ≠ 0 := div_ne_zero hPz_ne hden_ne'
    have hu_p1_ne : u + 1 ≠ 0 := by
      have h1 : u + 1 = 2 * (s : ℂ) * v / (2 * (s : ℂ) * v - P.eval z) := by
        dsimp [u, uOfZ]; field_simp [hden_ne']; ring
      rw [h1]; exact div_ne_zero h2sv_ne hden_ne'
    have hw_u : wMap u = P.eval z := by
      dsimp [wMap, u, uOfZ]
      have h1 : P.eval z / (2 * (s : ℂ) * v - P.eval z) + 1 = 2 * (s : ℂ) * v / (2 * (s : ℂ) * v - P.eval z) := by
        field_simp [hden_ne']; ring
      have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
      rw [h1]; field_simp [hden_ne', h2sv_ne, hsc]
    have hW_u : (s : ℂ) * v / P.eval z - (1 / 2 : ℂ) = 1 / (2 * u) := by
      rw [← hw_u]; exact hwMap_W u hu_ne hu_p1_ne
    have hu_re : 0 < u.re := by
      have hW_re : 0 < ((s : ℂ) * v / P.eval z - (1 / 2 : ℂ)).re :=
        (mem_tangentDisc_iff_re_pos hs_pos hPz_ne).mp hPz_Δ
      rw [hW_u, one_div, Complex.inv_re] at hW_re
      have h2u_pos : 0 < Complex.normSq (2 * u) := Complex.normSq_pos.mpr (mul_ne_zero two_ne_zero hu_ne)
      have : 0 < (2 * u).re := (div_pos_iff_of_pos_right h2u_pos).mp hW_re
      simpa using this
    have hu_Hη : u ∈ Hη := ⟨Metric.ball_subset_ball (le_of_lt hη₁_lt) hu1, hu_re⟩
    have hφ_eq : φ z = e₀ * Complex.exp (-G u) := by
      have h1 := hg_eq_exp u hu_Hη
      dsimp [g] at h1
      rwa [hw_u, hfz] at h1
    have hq1_ne : q₁ u ≠ 0 := (hC_asymp u hu1).2
    have h1pe_ne : 1 + Complex.exp (-G u) ≠ 0 := by
      intro h0
      have hφ_neg : φ z = -e₀ := by rw [hφ_eq]; linear_combination e₀ * h0
      have hnorm := congrArg norm hφ_neg
      rw [norm_neg, he₀_norm] at hnorm
      have hlt := mem_ball_zero_iff.mp (hφ_bij.mapsTo hzUs)
      linarith
    have hξ_val : ξ z = ((α / 4 : ℝ) : ℂ) * (1 + Complex.exp (-G u)) / (u * q₁ u) := by
      dsimp [ξ]
      rw [hφ_eq]
      have h1 : e₀ + e₀ * Complex.exp (-G u) = e₀ * (1 + Complex.exp (-G u)) := by ring
      have h2 : e₀ - e₀ * Complex.exp (-G u) = e₀ * (u * q₁ u) := by rw [hE_eq u]; dsimp [E]; ring
      rw [h1, h2]
      field_simp [he₀_ne, hu_ne, hq1_ne]
    change ((2 / α : ℝ) : ℂ) * q₁ u / (1 + Complex.exp (-G u)) = ((s : ℂ) * v / P.eval z - (1 / 2 : ℂ)) / ξ z
    rw [hW_u, hξ_val]
    have hα4_ne : ((α / 4 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    push_cast
    field_simp [hu_ne, hq1_ne, h1pe_ne, hαc_ne, hα4_ne]
    ring
  -- Step 9: Apply `cor_2_2_kernel_secant_bound`!
  have hcor : ∀ z ∈ Us,
      2 * (ξ z).re / ((d : ℝ) * s ^ 2) ≤ ‖v‖ ^ 2 / ‖z‖ ^ 2 ∧
      (2 * (ξ z).re / (d : ℝ)) * (‖P.eval z‖ / (s * ‖v‖)) ^ 2 ≤ ‖P.eval z / z‖ ^ 2 := by
    intro z hz
    exact cor_2_2_kernel_secant_bound hd hP hv_pos hs ⟨c₁, hc₁_mem, rfl⟩
      ⟨f, ρ, hρ, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, fun t ht0 htρ _ =>
        hrad_Us t ht0 (by rw [hv_norm] at htρ; exact (mul_lt_iff_lt_one_left hρ).mp htρ)⟩
      hξ_diff hξ_bij hξ_asymp hz
  exact ⟨hUs_noHoles, hc₁_Us, hf_inter_Us, hrad_Us, ξ, hξ_diff, hξ_bij, hW_asymp, hcor⟩

lemma s2_poly_bounded_preimage {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hdeg : P.natDegree = d)
    (R : ℝ) : ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, ‖P.eval z‖ ≤ R → ‖z‖ ≤ M := by
  have hlead_ne : P.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega)
  have hlead_pos : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr hlead_ne
  set B : ℝ := ∑ j ∈ Finset.range d, ‖P.coeff j‖
  set M : ℝ := max 1 (max (2 * B / ‖P.leadingCoeff‖) (2 * max R 0 / ‖P.leadingCoeff‖ + 1))
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun w hw => ?_⟩
  by_contra hgt; push Not at hgt
  have hw1 : 1 ≤ ‖w‖ := le_trans (le_max_left _ _) (le_of_lt hgt)
  have hsum : P.eval w = ∑ j ∈ Finset.range (d + 1), P.coeff j * w ^ j :=
    Polynomial.eval_eq_sum_range' (p := P) (by omega) w
  have htail : ‖P.eval w - P.leadingCoeff * w ^ d‖ ≤ B * ‖w‖ ^ (d - 1) := by
    rw [hsum, Finset.sum_range_succ, ← hdeg, ← Polynomial.leadingCoeff, hdeg, add_sub_cancel_right]
    calc
      ‖∑ j ∈ Finset.range d, P.coeff j * w ^ j‖ ≤ ∑ j ∈ Finset.range d, ‖P.coeff j * w ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range d, ‖P.coeff j‖ * ‖w‖ ^ (d - 1) :=
            Finset.sum_le_sum (fun j hj => by
              rw [norm_mul, norm_pow]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw1 (by have := Finset.mem_range.mp hj; omega)) (norm_nonneg _))
      _ = B * ‖w‖ ^ (d - 1) := (Finset.sum_mul _ _ _).symm
  have htri : ‖P.leadingCoeff‖ * ‖w‖ ^ d - B * ‖w‖ ^ (d - 1) ≤ ‖P.eval w‖ := by
    have h1 := norm_sub_norm_le (P.leadingCoeff * w ^ d) (P.leadingCoeff * w ^ d - P.eval w)
    rw [sub_sub_cancel, norm_mul, norm_pow, norm_sub_rev] at h1; linarith
  have h1 : 2 * B ≤ ‖P.leadingCoeff‖ * ‖w‖ := by
    have := (div_lt_iff₀ hlead_pos).mp (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hgt)
    linarith
  have h2 : 2 * max R 0 < ‖P.leadingCoeff‖ * ‖w‖ := by
    have hgt2 : 2 * max R 0 / ‖P.leadingCoeff‖ < ‖w‖ := by
      linarith [lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hgt]
    have hmul := (div_lt_iff₀ hlead_pos).mp hgt2; linarith
  have hpow : ‖w‖ ^ d = ‖w‖ ^ (d - 1) * ‖w‖ := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
  have hpow_ge1 : 1 ≤ ‖w‖ ^ (d - 1) := one_le_pow₀ hw1
  have h3 : (‖P.leadingCoeff‖ / 2) * ‖w‖ ≤ ‖P.eval w‖ := by
    have ha : (‖P.leadingCoeff‖ / 2) * ‖w‖ * ‖w‖ ^ (d - 1) ≤ ‖P.leadingCoeff‖ * ‖w‖ ^ d - B * ‖w‖ ^ (d - 1) := by
      rw [hpow]; nlinarith [pow_nonneg (norm_nonneg w) (d - 1)]
    have hb : (‖P.leadingCoeff‖ / 2) * ‖w‖ ≤ (‖P.leadingCoeff‖ / 2) * ‖w‖ * ‖w‖ ^ (d - 1) := by
      nlinarith [mul_pos (half_pos hlead_pos) (lt_of_lt_of_le zero_lt_one hw1)]
    linarith
  linarith [le_max_left R 0]

lemma proper_of_component_riemann_map {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {D : Set ℂ} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {c₀ : ℂ} (hc₀ : P.eval c₀ ∈ D)
    {φ ψ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (connectedComponentIn (P.eval ⁻¹' D) c₀))
    (hψ_bij : BijOn ψ (Metric.ball 0 1) (connectedComponentIn (P.eval ⁻¹' D) c₀))
    (hφψ : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, φ (ψ ζ) = ζ)
    {μ μ_inv : ℂ → ℂ}
    (_hμ_bij : BijOn μ D (Metric.ball 0 1))
    (hμ_inv_cont : ContinuousOn μ_inv (Metric.ball 0 1))
    (hμ_inv_mem : ∀ w ∈ Metric.ball (0 : ℂ) 1, μ_inv w ∈ D)
    (hμ_left : ∀ z ∈ D, μ_inv (μ z) = z) :
    ∀ ε > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ Metric.ball (0 : ℂ) 1, r ≤ ‖ζ‖ → 1 - ε < ‖μ (P.eval (ψ ζ))‖ := by
  set V : Set ℂ := connectedComponentIn (P.eval ⁻¹' D) c₀
  have hV_open : IsOpen V := (hD_open.preimage P.continuous).connectedComponentIn
  -- `V` is bounded since `D` is bounded and `deg P = d ≥ 2`!
  obtain ⟨R_D, hR_D⟩ := hD_bdd.subset_closedBall (0 : ℂ)
  obtain ⟨M, _, hM_bdd⟩ := s2_poly_bounded_preimage hd hP.1 (max R_D 1)
  have hV_bdd : ∀ z ∈ V, z ∈ Metric.closedBall (0 : ℂ) M := by
    intro z hz
    have hPz : P.eval z ∈ D := connectedComponentIn_subset (P.eval ⁻¹' D) c₀ hz
    have hle : ‖P.eval z‖ ≤ max R_D 1 :=
      le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hR_D hPz) (le_max_left _ _)
    exact mem_closedBall_zero_iff.mpr (hM_bdd z hle)
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hex_seq : ∀ n : ℕ, ∃ ζ ∈ Metric.ball (0 : ℂ) 1,
      1 - 1 / ((n : ℝ) + 2) ≤ ‖ζ‖ ∧ ‖μ (P.eval (ψ ζ))‖ ≤ 1 - ε := by
    intro n
    have hr_mem : 1 - 1 / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 := by
      have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      exact ⟨by linarith, by linarith⟩
    exact hnot (1 - 1 / ((n : ℝ) + 2)) hr_mem
  choose ζ hζ_ball hζ_norm hB_le using hex_seq
  have hV_mem : ∀ n, ψ (ζ n) ∈ Metric.closedBall (0 : ℂ) M := fun n =>
    hV_bdd (ψ (ζ n)) (hψ_bij.mapsTo (hζ_ball n))
  obtain ⟨z_lim, _, s₁, hs₁_mono, hz_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) M).tendsto_subseq hV_mem
  have hB_cb : ∀ k, μ (P.eval (ψ (ζ (s₁ k)))) ∈ Metric.closedBall (0 : ℂ) (1 - min ε (1 / 2)) := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    have : min ε (1 / 2) ≤ ε := min_le_left _ _
    linarith [hB_le (s₁ k)]
  obtain ⟨w_lim, hw_cb, s₂, hs₂_mono, hw_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) (1 - min ε (1 / 2))).tendsto_subseq hB_cb
  have hw_ball : w_lim ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hw_cb
    rw [Metric.mem_ball, dist_zero_right]
    have : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
    linarith
  have hP_lim1 : Tendsto (fun j => P.eval (ψ (ζ (s₁ (s₂ j))))) atTop (𝓝 (P.eval z_lim)) :=
    P.continuous.continuousAt.tendsto.comp (hz_lim.comp hs₂_mono.tendsto_atTop)
  have hP_lim2 : Tendsto (fun j => P.eval (ψ (ζ (s₁ (s₂ j))))) atTop (𝓝 (μ_inv w_lim)) := by
    have hcont := (hμ_inv_cont w_lim hw_ball).continuousAt (Metric.isOpen_ball.mem_nhds hw_ball)
    refine (hcont.tendsto.comp hw_lim).congr (fun j => ?_)
    exact hμ_left _ (connectedComponentIn_subset (P.eval ⁻¹' D) c₀ (hψ_bij.mapsTo (hζ_ball (s₁ (s₂ j)))))
  have hPz_eq : P.eval z_lim = μ_inv w_lim := tendsto_nhds_unique hP_lim1 hP_lim2
  have hPz_D : P.eval z_lim ∈ D := hPz_eq ▸ hμ_inv_mem w_lim hw_ball
  -- Since `z_lim ∈ closure V` and `P.eval z_lim ∈ D`, we get `z_lim ∈ V`!
  have hz_clV : z_lim ∈ closure V :=
    mem_closure_of_tendsto (hz_lim.comp hs₂_mono.tendsto_atTop)
      (Eventually.of_forall fun j => hψ_bij.mapsTo (hζ_ball (s₁ (s₂ j))))
  have hz_V : z_lim ∈ V := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((hD_open.preimage P.continuous).mem_nhds hPz_D)
    obtain ⟨w, hwV, hw_ball'⟩ := Metric.mem_closure_iff.mp hz_clV r hr
    have hw_in : w ∈ Metric.ball z_lim r := Metric.mem_ball.mpr (by rwa [dist_comm])
    have hconn : IsPreconnected (V ∪ Metric.ball z_lim r) :=
      isPreconnected_connectedComponentIn.union w hwV hw_in (convex_ball z_lim r).isPreconnected
    have hc₀_V : c₀ ∈ V := mem_connectedComponentIn hc₀
    exact hconn.subset_connectedComponentIn (Or.inl hc₀_V)
      (union_subset (connectedComponentIn_subset _ c₀) hball) (Or.inr (Metric.mem_ball_self hr))
  -- Now `ζ (s₁ (s₂ j)) = φ (ψ (ζ (s₁ (s₂ j)))) → φ z_lim ∈ ball 0 1`, contradicting `‖ζ n‖ → 1`!
  have hφ_cont : ContinuousAt φ z_lim := (hφ_diff.differentiableAt (hV_open.mem_nhds hz_V)).continuousAt
  have hζ_lim : Tendsto (fun j => ‖ζ (s₁ (s₂ j))‖) atTop (𝓝 ‖φ z_lim‖) := by
    have h1 := hφ_cont.norm.tendsto.comp (hz_lim.comp hs₂_mono.tendsto_atTop)
    refine h1.congr (fun j => ?_)
    dsimp only [Function.comp_def]
    rw [hφψ _ (hζ_ball (s₁ (s₂ j)))]
  have hζ_to1 : Tendsto (fun j => ‖ζ (s₁ (s₂ j))‖) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
      (Eventually.of_forall fun j => hζ_norm (s₁ (s₂ j)))
      (Eventually.of_forall fun j => le_of_lt (mem_ball_zero_iff.mp (hζ_ball (s₁ (s₂ j)))))
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have hinv0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hinv0
    exact h0.comp (hs₁_mono.comp hs₂_mono).tendsto_atTop
  have hnorm1 : ‖φ z_lim‖ = 1 := tendsto_nhds_unique hζ_lim hζ_to1
  have hlt1 : ‖φ z_lim‖ < 1 := by
    have h1 : φ z_lim ∈ Metric.ball (0 : ℂ) 1 := by
      obtain ⟨ζ₀, hζ₀, hψζ₀⟩ := hψ_bij.surjOn hz_V
      rw [← hψζ₀, hφψ ζ₀ hζ₀]; exact hζ₀
    exact mem_ball_zero_iff.mp h1
  linarith

lemma multiset_count_ofFn {m : ℕ} (u : Fin m → ℂ) (ζ : ℂ) :
    ((List.ofFn u : List ℂ) : Multiset ℂ).count ζ = (Finset.univ.filter (fun j : Fin m => u j = ζ)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ]
    change (u 0 ::ₘ ((List.ofFn (fun j : Fin m => u j.succ) : List ℂ) : Multiset ℂ)).count ζ = _
    rw [Multiset.count_cons, ih (fun j : Fin m => u j.succ)]
    have hcard : (Finset.univ.filter (fun j : Fin (m + 1) => u j = ζ)).card =
        (if u 0 = ζ then 1 else 0) + (Finset.univ.filter (fun j : Fin m => u j.succ = ζ)).card := by
      rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
    rw [hcard]; by_cases h : u 0 = ζ
    · rw [ite_eq_left h, ite_eq_left h.symm]; ring
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; ring

set_option maxHeartbeats 1000000 in
lemma analyticOrderAt_blaschke_crit_fac {m : ℕ} {u : Fin m → ℂ} {q : ℂ → ℂ}
    (hu : ∀ j, ‖u j‖ < 1) (hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1))
    (hq_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z ≠ 0) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    analyticOrderAt (fun z => (∏ j : Fin m, (z - u j) / (1 - star (u j) * z)) * q z) ζ =
      ((((List.ofFn u : List ℂ) : Multiset ℂ).count ζ : ℕ) : ℕ∞) := by
  have hq_an : AnalyticAt ℂ q ζ := hq_diff.analyticAt (Metric.isOpen_ball.mem_nhds hζ)
  have hq_ord : analyticOrderAt q ζ = 0 := hq_an.analyticOrderAt_eq_zero.mpr (hq_ne ζ hζ)
  have hmb_an : ∀ j : Fin m, AnalyticAt ℂ (fun z => (z - u j) / (1 - star (u j) * z)) ζ := fun j =>
    (differentiableOn_mobiusDisk (hu j)).analyticAt (Metric.isOpen_ball.mem_nhds hζ)
  have hmb_ord : ∀ j : Fin m,
      analyticOrderAt (fun z => (z - u j) / (1 - star (u j) * z)) ζ = if u j = ζ then 1 else 0 := by
    intro j
    by_cases hju : u j = ζ
    · subst hju
      rw [ite_eq_left rfl]
      exact (hmb_an j).analyticOrderAt_eq_natCast.mpr
        ⟨fun w => (1 - star (u j) * w)⁻¹,
          (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv
            (mobiusDisk_denom_ne_zero (hu j) (le_of_lt (mem_ball_zero_iff.mp hζ))),
          inv_ne_zero (mobiusDisk_denom_ne_zero (hu j) (le_of_lt (mem_ball_zero_iff.mp hζ))),
          Eventually.of_forall fun w => by simp [div_eq_mul_inv, smul_eq_mul]⟩
    · rw [ite_eq_right hju]
      refine (hmb_an j).analyticOrderAt_eq_zero.mpr (fun h0 => ?_)
      have hd := mobiusDisk_denom_ne_zero (hu j) (le_of_lt (mem_ball_zero_iff.mp hζ))
      exact hju (sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hd)).symm
  have hprod_an : ∀ S : Finset (Fin m),
      AnalyticAt ℂ (fun z => ∏ j ∈ S, (z - u j) / (1 - star (u j) * z)) ζ := by
    intro S; induction S using Finset.induction_on with
    | empty => simpa using analyticAt_const
    | insert a S ha ih =>
      have heq : (fun z => ∏ j ∈ insert a S, (z - u j) / (1 - star (u j) * z)) =
          (fun z => ((z - u a) / (1 - star (u a) * z)) * ∏ j ∈ S, (z - u j) / (1 - star (u j) * z)) := by
        ext z; exact Finset.prod_insert ha
      rw [heq]; exact (hmb_an a).mul ih
  have hprod_ord : ∀ S : Finset (Fin m),
      analyticOrderAt (fun z => ∏ j ∈ S, (z - u j) / (1 - star (u j) * z)) ζ =
        ∑ j ∈ S, (if u j = ζ then (1 : ℕ∞) else 0) := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero
    | insert a S ha ih =>
      have heq : (fun z => ∏ j ∈ insert a S, (z - u j) / (1 - star (u j) * z)) =
          (fun z => ((z - u a) / (1 - star (u a) * z)) * ∏ j ∈ S, (z - u j) / (1 - star (u j) * z)) := by
        ext z; exact Finset.prod_insert ha
      rw [heq]
      change analyticOrderAt ((fun z => (z - u a) / (1 - star (u a) * z)) * (fun z => ∏ j ∈ S, (z - u j) / (1 - star (u j) * z))) ζ = _
      rw [analyticOrderAt_mul (hmb_an a) (hprod_an S), hmb_ord a, ih, Finset.sum_insert ha]
  change analyticOrderAt ((fun z => ∏ j : Fin m, (z - u j) / (1 - star (u j) * z)) * q) ζ = _
  rw [analyticOrderAt_mul (hprod_an Finset.univ) hq_an, hq_ord, add_zero, hprod_ord Finset.univ]
  have hcount : (((List.ofFn u : List ℂ) : Multiset ℂ).count ζ) =
      (Finset.univ.filter (fun j : Fin m => u j = ζ)).card := multiset_count_ofFn u ζ
  rw [hcount]
  have hsum_nat : (∑ j : Fin m, (if u j = ζ then (1 : ℕ∞) else 0)) =
      (((∑ j : Fin m, if u j = ζ then (1 : ℕ) else 0) : ℕ) : ℕ∞) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)
  rw [hsum_nat, Finset.sum_boole]
  simp

lemma analyticOrderAt_poly_comp_bihol {Q : ℂ[X]} (hQ : Q ≠ 0) {ψ : ℂ → ℂ} {ζ : ℂ}
    (hψ_an : AnalyticAt ℂ ψ ζ) (hψ'_ne : deriv ψ ζ ≠ 0) :
    analyticOrderAt (fun w => Q.eval (ψ w)) ζ = ((Q.roots.count (ψ ζ) : ℕ) : ℕ∞) := by
  set c : ℂ := ψ ζ
  set k : ℕ := Q.rootMultiplicity c
  have hk_eq : Q.roots.count c = k := Polynomial.count_roots Q
  obtain ⟨R, hQR⟩ := Polynomial.pow_rootMultiplicity_dvd Q c
  have hRc_ne : R.eval c ≠ 0 := by
    intro h0
    obtain ⟨S, hRS⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    have hdvd : (X - C c) ^ (k + 1) ∣ Q := by
      refine ⟨S, ?_⟩
      rw [hQR, hRS, pow_succ]; ring
    have hle := (Polynomial.le_rootMultiplicity_iff hQ).mpr hdvd
    omega
  have hR_an : AnalyticAt ℂ (fun w => R.eval (ψ w)) ζ :=
    AnalyticAt.comp (g := fun y => R.eval y) (f := ψ)
      ((R.differentiable.differentiableOn.analyticOnNhd isOpen_univ) c (Set.mem_univ c)) hψ_an
  have hR_ord : analyticOrderAt (fun w => R.eval (ψ w)) ζ = 0 :=
    hR_an.analyticOrderAt_eq_zero.mpr hRc_ne
  have hsub_an : AnalyticAt ℂ (fun w => ψ w - c) ζ := hψ_an.sub analyticAt_const
  have hsub_ord : analyticOrderAt (fun w => ψ w - c) ζ = 1 := by
    refine hsub_an.analyticOrderAt_eq_natCast.mpr ⟨dslope ψ ζ, ?_, ?_, ?_⟩
    · obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hψ_an.eventually_analyticAt
      exact ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds ζ hr)).mpr
        (fun w hw => (hball w hw).differentiableAt.differentiableWithinAt)).analyticAt (Metric.ball_mem_nhds ζ hr)
    · rw [dslope_same]; exact hψ'_ne
    · exact Eventually.of_forall fun w => by
        simpa [c, smul_eq_mul] using (sub_smul_dslope ψ ζ w).symm
  have hpow_an : ∀ n : ℕ, AnalyticAt ℂ (fun w => (ψ w - c) ^ n) ζ := fun n => hsub_an.pow n
  have hpow_ord : ∀ n : ℕ, analyticOrderAt (fun w => (ψ w - c) ^ n) ζ = (n : ℕ∞) := by
    intro n; induction n with
    | zero =>
      simp
    | succ n ih =>
      have heq : (fun w => (ψ w - c) ^ (n + 1)) = (fun w => (ψ w - c) ^ n * (ψ w - c)) := by
        ext w; rw [pow_succ]
      rw [heq]
      change analyticOrderAt ((fun w => (ψ w - c) ^ n) * (fun w => ψ w - c)) ζ = _
      rw [analyticOrderAt_mul (hpow_an n) hsub_an, ih, hsub_ord]
      push_cast; rfl
  have hQR' : Q = (X - C c) ^ k * R := hQR
  have heq_fn : (fun w => Q.eval (ψ w)) = (fun w => (ψ w - c) ^ k * R.eval (ψ w)) := by
    ext w; rw [hQR']; simp
  rw [hk_eq, heq_fn]
  change analyticOrderAt ((fun w => (ψ w - c) ^ k) * (fun w => R.eval (ψ w))) ζ = _
  rw [analyticOrderAt_mul (hpow_an k) hR_an, hpow_ord k, hR_ord, add_zero]

lemma component_blaschke_critical_bound {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {D : Set ℂ} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {c₁ zstar : ℂ} (hc₁_D : P.eval c₁ ∈ D) (hc₁_crit : P.derivative.eval c₁ = 0)
    (hV_noHoles : HasNoHoles (connectedComponentIn (P.eval ⁻¹' D) c₁))
    (hV_ne_univ : connectedComponentIn (P.eval ⁻¹' D) c₁ ≠ univ)
    (hzstar_V : zstar ∈ connectedComponentIn (P.eval ⁻¹' D) c₁)
    {μ μ_inv : ℂ → ℂ}
    (hμ_diff : DifferentiableOn ℂ μ D)
    (hμ_bij : BijOn μ D (Metric.ball 0 1))
    (hμ_inv_cont : ContinuousOn μ_inv (Metric.ball 0 1))
    (hμ_inv_mem : ∀ w ∈ Metric.ball (0 : ℂ) 1, μ_inv w ∈ D)
    (hμ_left : ∀ z ∈ D, μ_inv (μ z) = z)
    (hμ_zstar : μ (P.eval zstar) = 0)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {γ₀ : ℝ → ℂ}
    (hγ₀_cont : ContinuousOn γ₀ (Ico 0 1))
    (hγ₀_V : ∀ τ ∈ Ico (0 : ℝ) 1, γ₀ τ ∈ connectedComponentIn (P.eval ⁻¹' D) c₁)
    (hγ₀_0 : γ₀ 0 = zstar)
    (hγ₀_val : ∀ τ ∈ Ico (0 : ℝ) 1, μ (P.eval (γ₀ τ)) = (τ : ℂ) * (σ : ℂ))
    (hγ₀_lim : Tendsto γ₀ (𝓝[<] 1) (𝓝 c₁))
    {ξ : ℂ → ℂ}
    (hξ_diff : DifferentiableOn ℂ ξ (connectedComponentIn (P.eval ⁻¹' D) c₁))
    (hξ_rhp : ∀ z ∈ connectedComponentIn (P.eval ⁻¹' D) c₁, 0 < (ξ z).re) :
    let V := connectedComponentIn (P.eval ⁻¹' D) c₁
    ∃ (m : ℕ) (pts : Fin m → ℂ) (u : Fin m → ℝ),
      ((List.ofFn pts : List ℂ) : Multiset ℂ) = (criticalCopies P).filter (fun c => c ∈ V) ∧
      (∀ j, 0 ≤ u j) ∧
      (∀ j, |(ξ zstar).re - (ξ (pts j)).re| / ((ξ zstar).re + (ξ (pts j)).re) ≤ u j) ∧
      (∏ j : Fin m, u j) ≤ Real.sqrt σ := by
  intro V
  have hV_open : IsOpen V := hV_noHoles.1
  have hc₁_V : c₁ ∈ V := mem_connectedComponentIn hc₁_D
  -- Step 1: Riemann map `φ_V : V ≃ 𝔻` with `φ_V zstar = 0` (`ψ_V 0 = zstar`)
  obtain ⟨φ_V, ψ_V, hφ_diff, hψ_diff, hφ_bij, hψ_bij, hψφ, hφψ, hφ0, _, _⟩ :=
    riemann_mapping_of_hasSqrt (isAnalyticallySimplyConnected_of_hasNoHoles hV_noHoles) hV_ne_univ hzstar_V
  have hψ0 : ψ_V 0 = zstar := by calc ψ_V 0 = ψ_V (φ_V zstar) := by rw [hφ0]
    _ = zstar := hψφ zstar hzstar_V
  -- Step 2: `B := μ ∘ P ∘ ψ_V : 𝔻 → 𝔻` is a proper holomorphic self-map of `𝔻`, hence a finite Blaschke product!
  let B : ℂ → ℂ := fun ζ => μ (P.eval (ψ_V ζ))
  have hB_diff : DifferentiableOn ℂ B (Metric.ball 0 1) := by
    intro ζ hζ
    have hψ_at : DifferentiableAt ℂ ψ_V ζ := hψ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ)
    have hP_at : DifferentiableAt ℂ (fun z => P.eval z) (ψ_V ζ) := P.differentiableAt
    have hPz_D : P.eval (ψ_V ζ) ∈ D := connectedComponentIn_subset (P.eval ⁻¹' D) c₁ (hψ_bij.mapsTo hζ)
    have hμ_at : DifferentiableAt ℂ μ (P.eval (ψ_V ζ)) := hμ_diff.differentiableAt (hD_open.mem_nhds hPz_D)
    exact ((hμ_at.comp (ψ_V ζ) hP_at).comp ζ hψ_at).differentiableWithinAt
  have hB_maps : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖B ζ‖ < 1 := fun ζ hζ =>
    mem_ball_zero_iff.mp (hμ_bij.mapsTo (connectedComponentIn_subset (P.eval ⁻¹' D) c₁ (hψ_bij.mapsTo hζ)))
  have hB_prop := proper_of_component_riemann_map hd hP hD_open hD_bdd hc₁_D
    hφ_diff hψ_bij hφψ hμ_bij hμ_inv_cont hμ_inv_mem hμ_left
  obtain ⟨k, lam, a, hlam, ha_lt, hB_blaschke⟩ :=
    proper_holomorphic_disk_is_blaschke hB_diff hB_maps hB_prop
  have hB0 : B 0 = 0 := by dsimp [B]; rw [hψ0, hμ_zstar]
  have hk_pos : 0 < k := by
    by_contra hk0
    have hkeq : k = 0 := Nat.eq_zero_of_not_pos hk0
    subst hkeq
    have h1 := hB_blaschke 0 (Metric.mem_ball_self zero_lt_one)
    rw [hB0] at h1
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h1
    have h2 := congrArg norm h1
    rw [norm_zero, hlam] at h2
    norm_num at h2
  have hS_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
  let B_bl : ℂ → ℂ := fun ζ => lam * ∏ j : Fin k, (ζ - a j) / (1 - star (a j) * ζ)
  have hB_eq_bl : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, B ζ = B_bl ζ := fun ζ hζ => by
    simpa [B_bl, mobiusDisk] using hB_blaschke ζ hζ
  -- Step 3: Apply `lemma_2_3_blaschke_critical_product` along `γ := φ_V ∘ γ₀` to `φ_V c₁`!
  let γ : ℝ → ℂ := fun τ => φ_V (γ₀ τ)
  have hγ_cont : ContinuousOn γ (Ico 0 1) := hφ_diff.continuousOn.comp hγ₀_cont hγ₀_V
  have hγ_ball : ∀ τ ∈ Ico (0 : ℝ) 1, γ τ ∈ Metric.ball (0 : ℂ) 1 := fun τ hτ =>
    hφ_bij.mapsTo (hγ₀_V τ hτ)
  have hγ0 : γ 0 = 0 := by dsimp [γ]; rw [hγ₀_0, hφ0]
  have hγ_val : ∀ τ ∈ Ico (0 : ℝ) 1, B_bl (γ τ) = (τ : ℂ) * (σ : ℂ) := by
    intro τ hτ
    rw [← hB_eq_bl (γ τ) (hγ_ball τ hτ)]
    dsimp [B, γ]
    rw [hψφ _ (hγ₀_V τ hτ), hγ₀_val τ hτ]
  have hc₁_ball : φ_V c₁ ∈ Metric.ball (0 : ℂ) 1 := hφ_bij.mapsTo hc₁_V
  have hγ_lim : Tendsto γ (𝓝[<] 1) (𝓝 (φ_V c₁)) :=
    (hφ_diff.differentiableAt (hV_open.mem_nhds hc₁_V)).continuousAt.tendsto.comp hγ₀_lim
  have hB_deriv_eq : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      deriv B_bl ζ = deriv μ (P.eval (ψ_V ζ)) * P.derivative.eval (ψ_V ζ) * deriv ψ_V ζ := by
    intro ζ hζ
    have hev : B_bl =ᶠ[𝓝 ζ] B :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hζ) (fun w hw => (hB_eq_bl w hw).symm)
    rw [hev.deriv_eq]
    have hψ_at : HasDerivAt ψ_V (deriv ψ_V ζ) ζ :=
      (hψ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ)).hasDerivAt
    have hP_at : HasDerivAt (fun z => P.eval z) (P.derivative.eval (ψ_V ζ)) (ψ_V ζ) :=
      P.hasDerivAt (ψ_V ζ)
    have hPz_D : P.eval (ψ_V ζ) ∈ D := connectedComponentIn_subset (P.eval ⁻¹' D) c₁ (hψ_bij.mapsTo hζ)
    have hμ_at : HasDerivAt μ (deriv μ (P.eval (ψ_V ζ))) (P.eval (ψ_V ζ)) :=
      (hμ_diff.differentiableAt (hD_open.mem_nhds hPz_D)).hasDerivAt
    have hcomp := (hμ_at.comp (ψ_V ζ) hP_at).comp ζ hψ_at
    simpa [B, Function.comp_def, mul_assoc] using hcomp.deriv
  have hc₁_B_crit : deriv B_bl (φ_V c₁) = 0 := by
    rw [hB_deriv_eq (φ_V c₁) hc₁_ball, hψφ c₁ hc₁_V, hc₁_crit, mul_zero, zero_mul]
  obtain ⟨m, u_c, q, hu_lt, hq_diff, hq_ne, hfac, _, hprod_le, _⟩ :=
    lemma_2_3_blaschke_critical_product Finset.univ hS_ne lam hlam a (fun j _ => ha_lt j)
      (by change B_bl 0 = 0; rw [← hB_eq_bl 0 (Metric.mem_ball_self zero_lt_one), hB0])
      σ hσ0 hσ1 γ hγ_cont hγ_ball hγ0 hγ_val (φ_V c₁) hc₁_ball hγ_lim hc₁_B_crit
  -- Step 4: Map critical copies `pts j := ψ_V (u_c j)` and verify exact multiset equality!
  let pts : Fin m → ℂ := fun j => ψ_V (u_c j)
  let u_rad : Fin m → ℝ := fun j => ‖u_c j‖
  have hP'_ne : P.derivative ≠ 0 := by
    intro h0; have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [hP.2.2] at this
  have hmultiset : ((List.ofFn pts : List ℂ) : Multiset ℂ) = (criticalCopies P).filter (fun c => c ∈ V) := by
    ext c
    by_cases hcV : c ∈ V
    · rw [Multiset.count_filter_of_pos hcV]
      set ζ : ℂ := φ_V c
      have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := hφ_bij.mapsTo hcV
      have hψζ : ψ_V ζ = c := hψφ c hcV
      have hcnt_pts : ((List.ofFn pts : List ℂ) : Multiset ℂ).count c =
          ((List.ofFn u_c : List ℂ) : Multiset ℂ).count ζ := by
        have h1 : ∀ j : Fin m, pts j = c ↔ u_c j = ζ := fun j => by
          constructor
          · intro heq; exact hψ_bij.injOn (mem_ball_zero_iff.mpr (hu_lt j)) hζ_ball (heq.trans hψζ.symm)
          · intro heq; dsimp [pts]; rw [heq, hψζ]
        rw [multiset_count_ofFn, multiset_count_ofFn]
        congr 1; ext j; simp [h1 j]
      rw [hcnt_pts]
      -- Compare `analyticOrderAt (deriv B_bl) ζ` two ways!
      have hord1 : analyticOrderAt (deriv B_bl) ζ =
          ((((List.ofFn u_c : List ℂ) : Multiset ℂ).count ζ : ℕ) : ℕ∞) := by
        have hev : deriv B_bl =ᶠ[𝓝 ζ] fun z => (∏ j : Fin m, (z - u_c j) / (1 - star (u_c j) * z)) * q z :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hζ_ball) (fun w hw => hfac w hw)
        rw [analyticOrderAt_congr hev]
        exact analyticOrderAt_blaschke_crit_fac hu_lt hq_diff hq_ne hζ_ball
      have hord2 : analyticOrderAt (deriv B_bl) ζ = (((criticalCopies P).count c : ℕ) : ℕ∞) := by
        have hev : deriv B_bl =ᶠ[𝓝 ζ]
            fun w => (deriv μ (P.eval (ψ_V w)) * deriv ψ_V w) * P.derivative.eval (ψ_V w) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hζ_ball] with w hw
          rw [hB_deriv_eq w hw]; ring
        rw [analyticOrderAt_congr hev]
        have hψ_an : AnalyticAt ℂ ψ_V ζ := hψ_diff.analyticAt (Metric.isOpen_ball.mem_nhds hζ_ball)
        have hψ'_an : AnalyticAt ℂ (deriv ψ_V) ζ := hψ_an.deriv
        have hψ'_ne : deriv ψ_V ζ ≠ 0 := deriv_ne_zero_of_injOn Metric.isOpen_ball hψ_diff hψ_bij.injOn ζ hζ_ball
        have hPc_D : P.eval c ∈ D := connectedComponentIn_subset (P.eval ⁻¹' D) c₁ hcV
        have hμ'_an : AnalyticAt ℂ (fun w => deriv μ (P.eval (ψ_V w))) ζ := by
          have h1 : AnalyticAt ℂ (deriv μ) (P.eval c) :=
            (hμ_diff.analyticAt (hD_open.mem_nhds hPc_D)).deriv
          have h2 : AnalyticAt ℂ (fun w => P.eval (ψ_V w)) ζ :=
            AnalyticAt.comp (g := fun y => P.eval y) (f := ψ_V)
              (by rw [hψζ]; exact (P.differentiable.differentiableOn.analyticOnNhd isOpen_univ) c (Set.mem_univ c)) hψ_an
          exact AnalyticAt.comp (g := deriv μ) (f := fun w => P.eval (ψ_V w)) (by rw [hψζ]; exact h1) h2
        have hμ'_ne : deriv μ (P.eval (ψ_V ζ)) ≠ 0 := by
          rw [hψζ]; exact deriv_ne_zero_of_injOn hD_open hμ_diff hμ_bij.injOn (P.eval c) hPc_D
        have hfac_an : AnalyticAt ℂ (fun w => deriv μ (P.eval (ψ_V w)) * deriv ψ_V w) ζ :=
          hμ'_an.mul hψ'_an
        have hfac_ord : analyticOrderAt (fun w => deriv μ (P.eval (ψ_V w)) * deriv ψ_V w) ζ = 0 :=
          hfac_an.analyticOrderAt_eq_zero.mpr (mul_ne_zero hμ'_ne hψ'_ne)
        have hP'_an : AnalyticAt ℂ (fun w => P.derivative.eval (ψ_V w)) ζ :=
          AnalyticAt.comp (g := fun y => P.derivative.eval y) (f := ψ_V)
            (by rw [hψζ]; exact (P.derivative.differentiable.differentiableOn.analyticOnNhd isOpen_univ) c (Set.mem_univ c)) hψ_an
        change analyticOrderAt ((fun w => deriv μ (P.eval (ψ_V w)) * deriv ψ_V w) * (fun w => P.derivative.eval (ψ_V w))) ζ = _
        rw [analyticOrderAt_mul hfac_an hP'_an, hfac_ord, zero_add,
          analyticOrderAt_poly_comp_bihol hP'_ne hψ_an hψ'_ne, hψζ]
        rfl
      have hcast : ((((List.ofFn u_c : List ℂ) : Multiset ℂ).count ζ : ℕ) : ℕ∞) =
          (((criticalCopies P).count c : ℕ) : ℕ∞) := hord1.symm.trans hord2
      exact Nat.cast_injective hcast
    · rw [Multiset.count_filter_of_neg hcV]
      refine Multiset.count_eq_zero.mpr fun hmem => ?_
      rcases List.mem_ofFn.mp (Multiset.mem_coe.mp hmem) with ⟨j, rfl⟩
      exact hcV (hψ_bij.mapsTo (mem_ball_zero_iff.mpr (hu_lt j)))
  -- Step 5: Schwarz–Pick for `ξ ∘ ψ_V : 𝔻 → ℍ`
  have hsp : ∀ j : Fin m, |(ξ zstar).re - (ξ (pts j)).re| / ((ξ zstar).re + (ξ (pts j)).re) ≤ u_rad j := by
    intro j
    have hcomp_diff : DifferentiableOn ℂ (fun ζ => ξ (ψ_V ζ)) (Metric.ball 0 1) :=
      hξ_diff.comp hψ_diff hψ_bij.mapsTo
    have hcomp_rhp : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 0 < (ξ (ψ_V ζ)).re :=
      fun ζ hζ => hξ_rhp (ψ_V ζ) (hψ_bij.mapsTo hζ)
    have h1 := schwarz_pick_disk_to_rhp hcomp_diff hcomp_rhp (mem_ball_zero_iff.mpr (hu_lt j))
    simpa [hψ0, pts, u_rad] using h1
  exact ⟨m, pts, u_rad, hmultiset, fun j => norm_nonneg (u_c j), hsp, hprod_le⟩

end DualSmale.Proofs
end
