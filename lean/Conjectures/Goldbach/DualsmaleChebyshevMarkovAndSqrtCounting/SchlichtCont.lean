import Mathlib
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.BasicCore
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.HomCauchy
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.RiemannMap
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.Schlicht

/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/SchlichtAndKoebe.lean.
This version selects dependencies, reorganizes declarations and updates them for prover version 4.36.
-/

noncomputable section

namespace DualSmale.Proofs
open DualSmale Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Classical

set_option maxHeartbeats 3000000 in
theorem gronwall_area_b1_le_one {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hinj : InjOn (fun ζ : ℂ => ζ⁻¹ + h ζ) (Metric.ball 0 1 \ {0})) :
    ‖deriv h 0‖ ≤ 1 := by
  let g : ℂ → ℂ := fun ζ => ζ⁻¹ + h ζ
  have hne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0}, ζ ≠ 0 := by
    intro ζ hz heq
    exact hz.2 (Set.mem_singleton_iff.mpr heq)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1 \ {0}) :=
    (differentiableOn_id.inv hne).add (hh.mono Set.sdiff_subset)
  have hopen_punct : IsOpen (Metric.ball (0 : ℂ) 1 \ {0}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hg_deriv_ne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0}, deriv g ζ ≠ 0 :=
    deriv_ne_zero_of_injOn hopen_punct hg_diff hinj
  have hg_open_img : ∀ U : Set ℂ, IsOpen U → U ⊆ Metric.ball (0 : ℂ) 1 \ {0} → IsOpen (g '' U) := by
    intro U hU hUsub
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨ζ, hζU, rfl⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hζU)
    have han : AnalyticOnNhd ℂ g (Metric.ball ζ r) :=
      (hg_diff.mono (hball.trans hUsub)).analyticOnNhd Metric.isOpen_ball
    have hnc : ¬ (∃ c : ℂ, ∀ w ∈ Metric.ball ζ r, g w = c) := by
      rintro ⟨c, hc⟩
      have hev : g =ᶠ[𝓝 ζ] fun _ => c := Filter.eventually_of_mem (Metric.ball_mem_nhds ζ hr) hc
      exact hg_deriv_ne ζ (hUsub hζU) (by rw [hev.deriv_eq, deriv_const])
    have hopen_b := (han.is_constant_or_isOpen (convex_ball ζ r).isPreconnected).resolve_left hnc
      (Metric.ball ζ r) Subset.rfl Metric.isOpen_ball
    exact Filter.mem_of_superset (hopen_b.mem_nhds (mem_image_of_mem g (Metric.mem_ball_self hr)))
      (image_mono hball)
  -- Prove `‖deriv h 0‖ ≤ r₁⁻²` for every `r₁ ∈ (0, 1)`, then let `r₁ ↑ 1`!
  suffices hstep : ∀ r₁ : ℝ, 0 < r₁ → r₁ < 1 → ‖deriv h 0‖ ≤ r₁⁻¹ ^ 2 by
    have hlim : Tendsto (fun r₁ : ℝ => r₁⁻¹ ^ 2) (𝓝[<] 1) (𝓝 1) := by
      have hc : ContinuousAt (fun r : ℝ => r⁻¹ ^ 2) 1 := (continuousAt_inv₀ one_ne_zero).pow 2
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun r₁ hr₁ => hstep r₁ hr₁.1 hr₁.2)
  intro r₁ hr₁0 hr₁1
  set r₂ : ℝ := (r₁ + 1) / 2
  have hr₁₂ : r₁ < r₂ := by dsimp [r₂]; linarith
  have hr₂1 : r₂ < 1 := by dsimp [r₂]; linarith
  have hr₂_pos : 0 < r₂ := lt_trans hr₁0 hr₁₂
  -- Uniform bound `M_h` on `‖h ζ‖` over `closedBall 0 r₂`
  obtain ⟨M_h0, hM_h0⟩ :=
    ((isCompact_closedBall (0 : ℂ) r₂).image_of_continuousOn (hh.continuousOn.mono (Metric.closedBall_subset_ball hr₂1))).isBounded.subset_closedBall (0 : ℂ)
  set M_h : ℝ := max M_h0 1
  have hMh_pos : 0 < M_h := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hh_bd : ∀ ζ ∈ Metric.closedBall (0 : ℂ) r₂, ‖h ζ‖ ≤ M_h := fun ζ hζ =>
    le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hM_h0 ⟨ζ, hζ, rfl⟩) (le_max_left _ _)
  -- Step A: Exterior `g '' (ball 0 r₁ \ {0})` contains `{W | M₀ ≤ ‖W‖}` via open mapping on `q(ζ) = ζ / (1 + ζ h ζ)`!
  obtain ⟨M₀, hM₀_pos, hExt⟩ : ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ W : ℂ, M₀ ≤ ‖W‖ → W ∈ g '' (Metric.ball 0 r₁ \ {0}) := by
    let r₀ : ℝ := min (r₁ / 2) (1 / (4 * M_h))
    have hr₀_pos : 0 < r₀ := lt_min (half_pos hr₁0) (by positivity)
    have hr₀_le1 : r₀ ≤ r₁ / 2 := min_le_left _ _
    have hr₀_lt_r₁ : r₀ < r₁ := lt_of_le_of_lt hr₀_le1 (by linarith)
    have hr₀_lt_r₂ : r₀ < r₂ := lt_trans hr₀_lt_r₁ hr₁₂
    have hden_ne : ∀ ζ ∈ Metric.ball (0 : ℂ) r₀, 1 + ζ * h ζ ≠ 0 := by
      intro ζ hζ h0
      have hζn : ‖ζ‖ < r₀ := mem_ball_zero_iff.mp hζ
      have hζcb : ζ ∈ Metric.closedBall (0 : ℂ) r₂ := mem_closedBall_zero_iff.mpr (le_of_lt (lt_trans hζn hr₀_lt_r₂))
      have hprod : ‖ζ * h ζ‖ < 1 / 2 := by
        rw [norm_mul]
        have h1 := hh_bd ζ hζcb
        have h2 : r₀ ≤ 1 / (4 * M_h) := min_le_right _ _
        have h3 : r₀ * M_h ≤ 1 / 4 := by
          have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt hMh_pos)
          have heq : 1 / (4 * M_h) * M_h = 1 / 4 := by field_simp [ne_of_gt hMh_pos]
          linarith
        nlinarith [norm_nonneg ζ, norm_nonneg (h ζ)]
      have hnorm1 : ‖ζ * h ζ‖ = 1 := by
        have : ζ * h ζ = -1 := eq_neg_of_add_eq_zero_right h0
        rw [this, norm_neg, norm_one]
      linarith
    let q : ℂ → ℂ := fun ζ => ζ / (1 + ζ * h ζ)
    have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 r₀) := fun ζ hζ =>
      (differentiableAt_id.div ((differentiableAt_const 1).add (differentiableAt_id.mul
        (hh.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (le_of_lt (lt_trans hr₀_lt_r₂ hr₂1)) hζ)))))
        (hden_ne ζ hζ)).differentiableWithinAt
    have hq_deriv0 : HasDerivAt q 1 0 := by
      have hh0 : DifferentiableAt ℂ h 0 := hh.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      have hden_d : HasDerivAt (fun ζ : ℂ => 1 + ζ * h ζ) (h 0) 0 := by
        simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_add ((hasDerivAt_id' (0 : ℂ)).fun_mul hh0.hasDerivAt)
      have h1 := (hasDerivAt_id' (0 : ℂ)).fun_div hden_d (by simp)
      simpa [q] using h1
    have hq_open : IsOpen (q '' Metric.ball 0 r₀) := by
      have han := hq_diff.analyticOnNhd Metric.isOpen_ball
      have hnc : ¬ (∃ c : ℂ, ∀ ζ ∈ Metric.ball (0 : ℂ) r₀, q ζ = c) := by
        rintro ⟨c, hc⟩
        have hev : q =ᶠ[𝓝 (0 : ℂ)] fun _ => c := Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr₀_pos) hc
        have h0 := hq_deriv0.unique ((hasDerivAt_const (0 : ℂ) c).congr_of_eventuallyEq hev)
        exact one_ne_zero h0
      exact (han.is_constant_or_isOpen (convex_ball 0 r₀).isPreconnected).resolve_left hnc
        (Metric.ball 0 r₀) Subset.rfl Metric.isOpen_ball
    have h0_mem : (0 : ℂ) ∈ q '' Metric.ball 0 r₀ := ⟨0, Metric.mem_ball_self hr₀_pos, by simp [q]⟩
    obtain ⟨ε, hε, hball_ε⟩ := Metric.mem_nhds_iff.mp (hq_open.mem_nhds h0_mem)
    refine ⟨1 / ε + 1, by positivity, fun W hW => ?_⟩
    have hW_ne : W ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hW)
    have hWinv_mem : W⁻¹ ∈ Metric.ball (0 : ℂ) ε := by
      rw [Metric.mem_ball, dist_zero_right, norm_inv]
      have hlt : 1 / ε < ‖W‖ := by linarith
      rw [inv_lt_comm₀ (norm_pos_iff.mpr hW_ne) hε]
      simpa [one_div] using hlt
    obtain ⟨ζ, hζ_ball, hqζ⟩ := hball_ε hWinv_mem
    have hζ_ne : ζ ≠ 0 := fun h0 => by
      subst h0; simp [q] at hqζ; exact hW_ne hqζ.symm
    refine ⟨ζ, ⟨Metric.ball_subset_ball (le_of_lt hr₀_lt_r₁) hζ_ball, hζ_ne⟩, ?_⟩
    have h1 : g ζ = (q ζ)⁻¹ := by
      dsimp [g, q]; field_simp [hζ_ne, hden_ne ζ hζ_ball]
    rw [h1, hqζ, inv_inv]
  -- Step B: Define globally `C¹` cutoff `η : ℂ → ℝ` with `η = 1` on `g(ball 0 r₁ \ {0})`, `η = 0` outside `g(ball 0 r₂ \ {0})`!
  let g_inv : ℂ → ℂ := Function.invFunOn g (Metric.ball 0 1 \ {0})
  let η : ℂ → ℝ := fun W =>
    if W ∈ g '' (Metric.ball 0 r₂ \ {0}) then s6Cutoff r₁ r₂ ‖g_inv W‖ else 0
  have hginv_g : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0}, g_inv (g ζ) = ζ := fun ζ hζ =>
    hinj.leftInvOn_invFunOn hζ
  have hη_g : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0}, η (g ζ) = s6Cutoff r₁ r₂ ‖ζ‖ := by
    intro ζ hζ
    dsimp [η]
    split_ifs with hmem
    · rw [hginv_g ζ hζ]
    · have hge : r₂ ≤ ‖ζ‖ := by
        by_contra hlt; push Not at hlt
        exact hmem ⟨ζ, ⟨mem_ball_zero_iff.mpr hlt, hζ.2⟩, rfl⟩
      simp [s6Cutoff, not_le.mpr (lt_of_lt_of_le hr₁₂ hge), hge]
  have hη_le1 : ∀ W : ℂ, η W ≤ 1 := fun W => by
    dsimp [η]; split_ifs
    · exact (s6Cutoff_bounds hr₁₂ _).2
    · exact zero_le_one
  have hη_eq1 : ∀ W ∈ g '' (Metric.ball 0 r₁ \ {0}), η W = 1 := by
    rintro _ ⟨ζ, ⟨hζ1, hζ0⟩, rfl⟩
    rw [hη_g ζ ⟨Metric.ball_subset_ball (le_of_lt (lt_trans hr₁₂ hr₂1)) hζ1, hζ0⟩]
    simp [s6Cutoff, le_of_lt (mem_ball_zero_iff.mp hζ1)]
  -- `g '' (closedBall 0 r₂ \ {0})` is closed in `ℂ`!
  have hclosed_img : IsClosed (g '' (Metric.closedBall 0 r₂ \ {0})) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u W hu hlim
    have hmem : ∀ n, ∃ ζ ∈ Metric.closedBall (0 : ℂ) r₂ \ {0}, g ζ = u n := fun n => hu n
    choose ζ hζ hu_eq using hmem
    obtain ⟨ζ_lim, hζ_cb, φ, hφ_mono, hζ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) r₂).tendsto_subseq (fun n => (hζ n).1)
    have hζ_ne0 : ζ_lim ≠ 0 := by
      intro h0; subst h0
      have hu_bdd : ∃ B : ℝ, ∀ k, ‖u (φ k)‖ ≤ B := by
        obtain ⟨B, hB⟩ := (hlim.comp hφ_mono.tendsto_atTop).norm.isBoundedUnder_le
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hB
        let S := Finset.range (N + 1)
        refine ⟨max B (S.sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun k => ‖u (φ k)‖)), fun k => ?_⟩
        by_cases hk : N ≤ k
        · exact (hN k hk).trans (le_max_left _ _)
        · exact (Finset.le_sup' (f := fun j => ‖u (φ j)‖) (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
      rcases hu_bdd with ⟨B, hB⟩
      have hsmall : ∀ᶠ k in atTop, ‖ζ (φ k)‖ < 1 / (max B 0 + M_h + 1) := by
        have h1 := Metric.tendsto_atTop.mp hζ_lim (1 / (max B 0 + M_h + 1)) (by positivity)
        filter_upwards [Filter.eventually_ge_atTop h1.choose] with k hk
        simpa [dist_zero_right] using h1.choose_spec k hk
      obtain ⟨k, hk⟩ := hsmall.exists
      have hζ_pos : 0 < ‖ζ (φ k)‖ := norm_pos_iff.mpr (hζ (φ k)).2
      have hinv_gt : max B 0 + M_h + 1 < ‖(ζ (φ k))⁻¹‖ := by
        rw [norm_inv, lt_inv_comm₀ (by positivity) hζ_pos]; simpa [one_div] using hk
      have htri := norm_sub_norm_le (ζ (φ k))⁻¹ (-h (ζ (φ k)))
      rw [sub_neg_eq_add, norm_neg] at htri
      have hle_B : ‖(ζ (φ k))⁻¹ + h (ζ (φ k))‖ ≤ B := by simpa [g, hu_eq (φ k)] using hB k
      have hh_le := hh_bd (ζ (φ k)) (hζ (φ k)).1
      linarith [le_max_left B 0]
    have hg_cont : ContinuousAt g ζ_lim :=
      (hg_diff.differentiableAt (hopen_punct.mem_nhds ⟨Metric.closedBall_subset_ball hr₂1 hζ_cb, hζ_ne0⟩)).continuousAt
    have hlim2 : Tendsto (fun k => u (φ k)) atTop (𝓝 (g ζ_lim)) := by
      refine (hg_cont.tendsto.comp hζ_lim).congr (fun k => hu_eq (φ k))
    have heq : g ζ_lim = W := tendsto_nhds_unique hlim2 (hlim.comp hφ_mono.tendsto_atTop)
    exact ⟨ζ_lim, ⟨hζ_cb, hζ_ne0⟩, heq⟩
  -- Compute explicit continuous `fderiv ℝ η W` everywhere on `ℂ`!
  set A_big : Set ℂ := {ζ : ℂ | r₁ / 2 < ‖ζ‖ ∧ ‖ζ‖ < (r₂ + 1) / 2}
  have hAbig_open : IsOpen A_big :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAbig_sub : A_big ⊆ Metric.ball (0 : ℂ) 1 \ {0} := fun ζ hζ =>
    ⟨mem_ball_zero_iff.mpr (lt_trans hζ.2 (by linarith)), norm_pos_iff.mp (lt_trans (half_pos hr₁0) hζ.1)⟩
  have hUann_open : IsOpen (g '' A_big) := hg_open_img A_big hAbig_open hAbig_sub
  have hginv_diff : DifferentiableOn ℂ g_inv (g '' A_big) := by
    have hbij : BijOn g A_big (g '' A_big) := ⟨mapsTo_image g A_big, hinj.mono hAbig_sub, surjOn_image g A_big⟩
    have hinv_A := (differentiableOn_invFunOn_of_bijOn hAbig_open hUann_open (hg_diff.mono hAbig_sub) hbij).1
    refine hinv_A.congr (fun W hW => ?_)
    rcases hW with ⟨ζ, hζ, rfl⟩
    rw [hginv_g ζ (hAbig_sub hζ), hbij.injOn.leftInvOn_invFunOn hζ]
  -- Define explicit radial Fréchet derivative `L_η W : ℂ →L[ℝ] ℝ`
  let L_η : ℂ → (ℂ →L[ℝ] ℝ) := fun W =>
    if W ∈ g '' A_big then
      (s6CutoffDeriv r₁ r₂ ‖g_inv W‖ * ‖g_inv W‖⁻¹) •
        (Complex.reCLM.comp ((star (g_inv W) * (deriv g (g_inv W))⁻¹) • (1 : ℂ →L[ℝ] ℂ)))
    else 0
  have hη_fderiv : ∀ W : ℂ, HasFDerivAt η (L_η W) W := by
    intro W
    by_cases hW1 : W ∈ g '' (Metric.ball 0 r₁ \ {0})
    · have hU1_open : IsOpen (g '' (Metric.ball 0 r₁ \ {0})) :=
        hg_open_img _ (Metric.isOpen_ball.sdiff isClosed_singleton)
          (Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball (le_of_lt (lt_trans hr₁₂ hr₂1))))
      have hev : η =ᶠ[𝓝 W] fun _ => (1 : ℝ) := Filter.eventually_of_mem (hU1_open.mem_nhds hW1) hη_eq1
      have hL0 : L_η W = 0 := by
        dsimp [L_η]; split_ifs with hA
        · rcases hW1 with ⟨ζ, ⟨hζ1, hζ0⟩, rfl⟩
          rw [hginv_g ζ ⟨Metric.ball_subset_ball (le_of_lt (lt_trans hr₁₂ hr₂1)) hζ1, hζ0⟩]
          have hd0 : s6CutoffDeriv r₁ r₂ ‖ζ‖ = 0 := by simp [s6CutoffDeriv, le_of_lt (mem_ball_zero_iff.mp hζ1)]
          rw [hd0, zero_mul, zero_smul]
        · rfl
      rw [hL0]; exact (hasFDerivAt_const (1 : ℝ) W).congr_of_eventuallyEq hev
    · by_cases hW2 : W ∉ g '' (Metric.closedBall 0 r₂ \ {0})
      · have hU2_open : IsOpen (g '' (Metric.closedBall 0 r₂ \ {0}))ᶜ := hclosed_img.isOpen_compl
        have hev : η =ᶠ[𝓝 W] fun _ => (0 : ℝ) := by
          filter_upwards [hU2_open.mem_nhds hW2] with U hU
          dsimp [η]; rw [ite_eq_right fun hmem => hU (image_mono (Set.sdiff_subset_sdiff_left Metric.ball_subset_closedBall) hmem)]
        have hL0 : L_η W = 0 := by
          dsimp [L_η]; split_ifs with hA
          · rcases hA with ⟨ζ, hζA, rfl⟩
            rw [hginv_g ζ (hAbig_sub hζA)]
            have hgt : r₂ < ‖ζ‖ := by
              by_contra hle; push Not at hle
              exact hW2 ⟨ζ, ⟨mem_closedBall_zero_iff.mpr hle, (hAbig_sub hζA).2⟩, rfl⟩
            have hd0 : s6CutoffDeriv r₁ r₂ ‖ζ‖ = 0 := by
              simp [s6CutoffDeriv, not_le.mpr (lt_trans hr₁₂ hgt), le_of_lt hgt]
            rw [hd0, zero_mul, zero_smul]
          · rfl
        rw [hL0]; exact (hasFDerivAt_const (0 : ℝ) W).congr_of_eventuallyEq hev
      · push Not at hW2
        rcases hW2 with ⟨ζ, ⟨hζcb, hζ0⟩, rfl⟩
        have hζ_ge : r₁ ≤ ‖ζ‖ := by
          by_contra hlt; push Not at hlt; exact hW1 ⟨ζ, ⟨mem_ball_zero_iff.mpr hlt, hζ0⟩, rfl⟩
        have hζA : ζ ∈ A_big := ⟨by linarith [hr₁0], lt_of_le_of_lt (mem_closedBall_zero_iff.mp hζcb) (by linarith)⟩
        have hgζ_A : g ζ ∈ g '' A_big := mem_image_of_mem g hζA
        have hev : η =ᶠ[𝓝 (g ζ)] fun U => s6Cutoff r₁ r₂ ‖g_inv U‖ := by
          filter_upwards [hUann_open.mem_nhds hgζ_A] with U hU
          rcases hU with ⟨z, hzA, rfl⟩
          rw [hη_g z (hAbig_sub hzA), hginv_g z (hAbig_sub hzA)]
        have hginv_at : HasDerivAt g_inv (deriv g ζ)⁻¹ (g ζ) := by
          have hg_at : HasDerivAt g (deriv g ζ) ζ :=
            (hg_diff.differentiableAt (hopen_punct.mem_nhds (hAbig_sub hζA))).hasDerivAt
          have hgi_at : HasDerivAt g_inv (deriv g_inv (g ζ)) (g ζ) :=
            (hginv_diff.differentiableAt (hUann_open.mem_nhds hgζ_A)).hasDerivAt
          have hcomp := hgi_at.comp ζ hg_at
          have hid : HasDerivAt (g_inv ∘ g) 1 ζ :=
            (hasDerivAt_id ζ).congr_of_eventuallyEq
              (Filter.eventually_of_mem (hAbig_open.mem_nhds hζA) (fun z hz => hginv_g z (hAbig_sub hz)))
          have hmul : deriv g_inv (g ζ) * deriv g ζ = 1 := hcomp.unique hid
          have heq : deriv g_inv (g ζ) = (deriv g ζ)⁻¹ :=
            eq_inv_of_mul_eq_one_left hmul
          rwa [heq] at hgi_at
        have hnorm_fd : HasFDerivAt (fun z : ℂ => ‖z‖)
            ((‖ζ‖⁻¹ : ℝ) • (Complex.reCLM.comp ((star ζ) • (1 : ℂ →L[ℝ] ℂ)))) (g_inv (g ζ)) := by
          rw [hginv_g ζ (hAbig_sub hζA)]
          exact s6_hasFDerivAt_norm_complex hζ0
        have hcut_fd : HasFDerivAt (fun U : ℂ => s6Cutoff r₁ r₂ ‖g_inv U‖)
            ((s6CutoffDeriv r₁ r₂ ‖ζ‖ * ‖ζ‖⁻¹) •
              (Complex.reCLM.comp ((star ζ * (deriv g ζ)⁻¹) • (1 : ℂ →L[ℝ] ℂ)))) (g ζ) := by
          have hgn := hnorm_fd.comp (g ζ) (hginv_at.hasFDerivAt.restrictScalars ℝ)
          have hcut_at : HasFDerivAt (s6Cutoff r₁ r₂)
              (ContinuousLinearMap.toSpanSingleton ℝ (s6CutoffDeriv r₁ r₂ ‖ζ‖)) ‖g_inv (g ζ)‖ := by
            rw [hginv_g ζ (hAbig_sub hζA)]
            exact (s6Cutoff_hasDerivAt hr₁₂ ‖ζ‖).hasFDerivAt
          have h1 := hcut_at.comp (g ζ) hgn
          refine h1.congr_fderiv ?_
          ext v
          change (‖ζ‖⁻¹ * (star ζ * (v * (deriv g ζ)⁻¹)).re) * s6CutoffDeriv r₁ r₂ ‖ζ‖ =
              (s6CutoffDeriv r₁ r₂ ‖ζ‖ * ‖ζ‖⁻¹) * (star ζ * (deriv g ζ)⁻¹ * v).re
          rw [mul_comm v (deriv g ζ)⁻¹, ← mul_assoc (star ζ)]; ring
        have hL_eq : L_η (g ζ) = (s6CutoffDeriv r₁ r₂ ‖ζ‖ * ‖ζ‖⁻¹) •
            (Complex.reCLM.comp ((star ζ * (deriv g ζ)⁻¹) • (1 : ℂ →L[ℝ] ℂ))) := by
          dsimp [L_η]; rw [ite_eq_left hgζ_A, hginv_g ζ (hAbig_sub hζA)]
        rw [hL_eq]
        exact hcut_fd.congr_of_eventuallyEq hev
  -- Step C: Apply 2D FTC on big square `Q = [-M, M]²`!
  set M : ℝ := max (M₀ + 1) (1 / r₁ + M_h + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM_gt_M₀ : M₀ < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  set Q : Set ℂ := Set.Icc (-M) M ×ℂ Set.Icc (-M) M
  have hbdry_1 : ∀ W : ℂ, M ≤ ‖W‖ → η W = 1 := fun W hW => hη_eq1 W (hExt W (le_trans (le_of_lt hM_gt_M₀) hW))
  have hL_cont : Continuous (fun W : ℂ => L_η W W) := by
    have h1 : ContinuousOn (fun W : ℂ => L_η W W) (g '' A_big) := by
      have hgi_c : ContinuousOn g_inv (g '' A_big) := hginv_diff.continuousOn
      have hgd_c : ContinuousOn (fun W => (deriv g (g_inv W))⁻¹) (g '' A_big) := by
        refine ((hg_diff.deriv hopen_punct).continuousOn.comp hgi_c (fun W hW => by
          rcases hW with ⟨ζ, hζ, rfl⟩; rw [hginv_g ζ (hAbig_sub hζ)]; exact hAbig_sub hζ)).inv₀ (fun W hW => by
          rcases hW with ⟨ζ, hζ, rfl⟩; change deriv g (g_inv (g ζ)) ≠ 0; rw [hginv_g ζ (hAbig_sub hζ)]; exact hg_deriv_ne ζ (hAbig_sub hζ))
      refine ContinuousOn.congr (f := fun W =>
        (s6CutoffDeriv r₁ r₂ ‖g_inv W‖ * ‖g_inv W‖⁻¹) * (star (g_inv W) * (deriv g (g_inv W))⁻¹ * W).re) ?_
        (fun W hW => by dsimp [L_η]; rw [ite_eq_left hW]; simp [smul_eq_mul])
      refine (((s6CutoffDeriv_continuous hr₁₂).continuousOn.comp hgi_c.norm (mapsTo_univ _ _)).mul
        (hgi_c.norm.inv₀ fun W hW => by
          rcases hW with ⟨ζ, hζ, rfl⟩; rw [hginv_g ζ (hAbig_sub hζ)]
          exact norm_ne_zero_iff.mpr (hAbig_sub hζ).2)).mul
        (Complex.continuous_re.continuousOn.comp
          (((Complex.continuous_conj.continuousOn.comp hgi_c (mapsTo_univ _ _)).mul hgd_c).mul continuousOn_id)
          (mapsTo_univ _ _))
    rw [continuous_iff_continuousAt]
    intro W
    by_cases hWA : W ∈ g '' A_big
    · exact h1.continuousAt (hUann_open.mem_nhds hWA)
    · have hzero_nhds : (fun U => L_η U U) =ᶠ[𝓝 W] fun _ => (0 : ℝ) := by
        by_cases hW1 : W ∈ g '' (Metric.ball 0 r₁ \ {0})
        · have hU1 : IsOpen (g '' (Metric.ball 0 r₁ \ {0})) :=
            hg_open_img _ (Metric.isOpen_ball.sdiff isClosed_singleton)
              (Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball (le_of_lt (lt_trans hr₁₂ hr₂1))))
          filter_upwards [hU1.mem_nhds hW1] with U ⟨ζ, ⟨hζ1, hζ0⟩, hUeq⟩
          subst hUeq; dsimp [L_η]
          split_ifs with hA
          · rw [hginv_g ζ ⟨Metric.ball_subset_ball (le_of_lt (lt_trans hr₁₂ hr₂1)) hζ1, hζ0⟩]
            simp [s6CutoffDeriv, le_of_lt (mem_ball_zero_iff.mp hζ1)]
          · simp
        · have hW2 : W ∉ g '' (Metric.closedBall 0 r₂ \ {0}) := by
            rintro ⟨ζ, ⟨hζcb, hζ0⟩, rfl⟩
            have hge : r₁ ≤ ‖ζ‖ := by
              by_contra hlt; push Not at hlt; exact hW1 ⟨ζ, ⟨mem_ball_zero_iff.mpr hlt, hζ0⟩, rfl⟩
            exact hWA ⟨ζ, ⟨by linarith [hr₁0], lt_of_le_of_lt (mem_closedBall_zero_iff.mp hζcb) (by linarith)⟩, rfl⟩
          filter_upwards [hclosed_img.isOpen_compl.mem_nhds hW2] with U hU
          dsimp [L_η]; split_ifs with hA
          · rcases hA with ⟨ζ, hζA, rfl⟩
            rw [hginv_g ζ (hAbig_sub hζA)]
            have hgt : r₂ < ‖ζ‖ := by
              by_contra hle; push Not at hle
              exact hU ⟨ζ, ⟨mem_closedBall_zero_iff.mpr hle, (hAbig_sub hζA).2⟩, rfl⟩
            simp [s6CutoffDeriv, not_le.mpr (lt_trans hr₁₂ hgt), le_of_lt hgt]
          · simp
      exact continuousAt_const.congr hzero_nhds.symm
  have hη_cont : Continuous η := continuous_iff_continuousAt.mpr fun W => (hη_fderiv W).continuousAt
  have hint_Q : IntegrableOn (fun W : ℂ => 2 * η W + L_η W W) Q volume :=
    ((continuous_const.mul hη_cont).add hL_cont).continuousOn.integrableOn_compact
      (isCompact_Icc.reProdIm isCompact_Icc)
  have hQ_eval : ∫ W in Q, (2 * η W + L_η W W) = 8 * M ^ 2 := by
    have hsplit_fn : (fun W : ℂ => 2 * η W + L_η W W) =
        (fun W => (η W + W.re * L_η W 1) + (η W + W.im * L_η W Complex.I)) := by
      ext W
      have hdecomp : W = W.re • (1 : ℂ) + W.im • Complex.I := by
        simp [Complex.real_smul, Complex.re_add_im]
      have hLW : L_η W W = W.re * L_η W 1 + W.im * L_η W Complex.I := by
        conv_lhs => arg 2; rw [hdecomp]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linarith
    have hcont_x : Continuous (fun W : ℂ => η W + W.re * L_η W 1) := by
      have hL1 : Continuous (fun W : ℂ => L_η W 1) := by
        -- Same piecewise continuity argument as `hL_cont` for evaluation at fixed vector `1`!
        rw [continuous_iff_continuousAt]
        intro W
        by_cases hWA : W ∈ g '' A_big
        · have hgi_c : ContinuousOn g_inv (g '' A_big) := hginv_diff.continuousOn
          have hgd_c : ContinuousOn (fun U => (deriv g (g_inv U))⁻¹) (g '' A_big) :=
            ((hg_diff.deriv hopen_punct).continuousOn.comp hgi_c (fun U hU => by
              rcases hU with ⟨ζ, hζ, rfl⟩; rw [hginv_g ζ (hAbig_sub hζ)]; exact hAbig_sub hζ)).inv₀ (fun U hU => by
              rcases hU with ⟨ζ, hζ, rfl⟩; change deriv g (g_inv (g ζ)) ≠ 0; rw [hginv_g ζ (hAbig_sub hζ)]; exact hg_deriv_ne ζ (hAbig_sub hζ))
          have hco : ContinuousOn (fun U => L_η U 1) (g '' A_big) :=
            ContinuousOn.congr (f := fun U =>
              (s6CutoffDeriv r₁ r₂ ‖g_inv U‖ * ‖g_inv U‖⁻¹) * (star (g_inv U) * (deriv g (g_inv U))⁻¹).re)
              ((((s6CutoffDeriv_continuous hr₁₂).continuousOn.comp hgi_c.norm (mapsTo_univ _ _)).mul
                (hgi_c.norm.inv₀ fun U hU => by
                  rcases hU with ⟨ζ, hζ, rfl⟩; rw [hginv_g ζ (hAbig_sub hζ)]; exact norm_ne_zero_iff.mpr (hAbig_sub hζ).2)).mul
                (Complex.continuous_re.continuousOn.comp
                  ((Complex.continuous_conj.continuousOn.comp hgi_c (mapsTo_univ _ _)).mul hgd_c) (mapsTo_univ _ _)))
              (fun U hU => by dsimp [L_η]; rw [ite_eq_left hU]; simp [smul_eq_mul])
          exact hco.continuousAt (hUann_open.mem_nhds hWA)
        · have hzero : (fun U => L_η U 1) =ᶠ[𝓝 W] fun _ => (0 : ℝ) := by
            by_cases hW1 : W ∈ g '' (Metric.ball 0 r₁ \ {0})
            · filter_upwards [(hg_open_img _ (Metric.isOpen_ball.sdiff isClosed_singleton)
                (Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball (le_of_lt (lt_trans hr₁₂ hr₂1))))).mem_nhds hW1] with U ⟨ζ, ⟨hζ1, hζ0⟩, hUeq⟩
              subst hUeq; dsimp [L_η]; split_ifs with hA
              · rw [hginv_g ζ ⟨Metric.ball_subset_ball (le_of_lt (lt_trans hr₁₂ hr₂1)) hζ1, hζ0⟩]
                simp [s6CutoffDeriv, le_of_lt (mem_ball_zero_iff.mp hζ1)]
              · simp
            · have hW2 : W ∉ g '' (Metric.closedBall 0 r₂ \ {0}) := by
                rintro ⟨ζ, ⟨hζcb, hζ0⟩, rfl⟩
                have hge : r₁ ≤ ‖ζ‖ := by
                  by_contra hlt; push Not at hlt; exact hW1 ⟨ζ, ⟨mem_ball_zero_iff.mpr hlt, hζ0⟩, rfl⟩
                exact hWA ⟨ζ, ⟨by linarith [hr₁0], lt_of_le_of_lt (mem_closedBall_zero_iff.mp hζcb) (by linarith)⟩, rfl⟩
              filter_upwards [hclosed_img.isOpen_compl.mem_nhds hW2] with U hU
              dsimp [L_η]; split_ifs with hA
              · rcases hA with ⟨ζ, hζA, rfl⟩
                rw [hginv_g ζ (hAbig_sub hζA)]
                have hgt : r₂ < ‖ζ‖ := by
                  by_contra hle; push Not at hle
                  exact hU ⟨ζ, ⟨mem_closedBall_zero_iff.mpr hle, (hAbig_sub hζA).2⟩, rfl⟩
                simp [s6CutoffDeriv, not_le.mpr (lt_trans hr₁₂ hgt), le_of_lt hgt]
              · simp
          exact continuousAt_const.congr hzero.symm
      exact hη_cont.add (Complex.continuous_re.mul hL1)
    have hcont_y : Continuous (fun W : ℂ => η W + W.im * L_η W Complex.I) := by
      have hLI : Continuous (fun W : ℂ => L_η W Complex.I) := by
        rw [continuous_iff_continuousAt]
        intro W
        by_cases hWA : W ∈ g '' A_big
        · have hgi_c : ContinuousOn g_inv (g '' A_big) := hginv_diff.continuousOn
          have hgd_c : ContinuousOn (fun U => (deriv g (g_inv U))⁻¹) (g '' A_big) :=
            ((hg_diff.deriv hopen_punct).continuousOn.comp hgi_c (fun U hU => by
              rcases hU with ⟨ζ, hζ, rfl⟩; rw [hginv_g ζ (hAbig_sub hζ)]; exact hAbig_sub hζ)).inv₀ (fun U hU => by
              rcases hU with ⟨ζ, hζ, rfl⟩; change deriv g (g_inv (g ζ)) ≠ 0; rw [hginv_g ζ (hAbig_sub hζ)]; exact hg_deriv_ne ζ (hAbig_sub hζ))
          have hco : ContinuousOn (fun U => L_η U Complex.I) (g '' A_big) :=
            ContinuousOn.congr (f := fun U =>
              (s6CutoffDeriv r₁ r₂ ‖g_inv U‖ * ‖g_inv U‖⁻¹) * (star (g_inv U) * (deriv g (g_inv U))⁻¹ * Complex.I).re)
              ((((s6CutoffDeriv_continuous hr₁₂).continuousOn.comp hgi_c.norm (mapsTo_univ _ _)).mul
                (hgi_c.norm.inv₀ fun U hU => by
                  rcases hU with ⟨ζ, hζ, rfl⟩; rw [hginv_g ζ (hAbig_sub hζ)]; exact norm_ne_zero_iff.mpr (hAbig_sub hζ).2)).mul
                (Complex.continuous_re.continuousOn.comp
                  (((Complex.continuous_conj.continuousOn.comp hgi_c (mapsTo_univ _ _)).mul hgd_c).mul continuousOn_const)
                  (mapsTo_univ _ _)))
              (fun U hU => by dsimp [L_η]; rw [ite_eq_left hU]; simp [smul_eq_mul])
          exact hco.continuousAt (hUann_open.mem_nhds hWA)
        · have hzero : (fun U => L_η U Complex.I) =ᶠ[𝓝 W] fun _ => (0 : ℝ) := by
            by_cases hW1 : W ∈ g '' (Metric.ball 0 r₁ \ {0})
            · filter_upwards [(hg_open_img _ (Metric.isOpen_ball.sdiff isClosed_singleton)
                (Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball (le_of_lt (lt_trans hr₁₂ hr₂1))))).mem_nhds hW1] with U ⟨ζ, ⟨hζ1, hζ0⟩, hUeq⟩
              subst hUeq; dsimp [L_η]; split_ifs with hA
              · rw [hginv_g ζ ⟨Metric.ball_subset_ball (le_of_lt (lt_trans hr₁₂ hr₂1)) hζ1, hζ0⟩]
                simp [s6CutoffDeriv, le_of_lt (mem_ball_zero_iff.mp hζ1)]
              · simp
            · have hW2 : W ∉ g '' (Metric.closedBall 0 r₂ \ {0}) := by
                rintro ⟨ζ, ⟨hζcb, hζ0⟩, rfl⟩
                have hge : r₁ ≤ ‖ζ‖ := by
                  by_contra hlt; push Not at hlt; exact hW1 ⟨ζ, ⟨mem_ball_zero_iff.mpr hlt, hζ0⟩, rfl⟩
                exact hWA ⟨ζ, ⟨by linarith [hr₁0], lt_of_le_of_lt (mem_closedBall_zero_iff.mp hζcb) (by linarith)⟩, rfl⟩
              filter_upwards [hclosed_img.isOpen_compl.mem_nhds hW2] with U hU
              dsimp [L_η]; split_ifs with hA
              · rcases hA with ⟨ζ, hζA, rfl⟩
                rw [hginv_g ζ (hAbig_sub hζA)]
                have hgt : r₂ < ‖ζ‖ := by
                  by_contra hle; push Not at hle
                  exact hU ⟨ζ, ⟨mem_closedBall_zero_iff.mpr hle, (hAbig_sub hζA).2⟩, rfl⟩
                simp [s6CutoffDeriv, not_le.mpr (lt_trans hr₁₂ hgt), le_of_lt hgt]
              · simp
          exact continuousAt_const.congr hzero.symm
      exact hη_cont.add (Complex.continuous_im.mul hLI)
    have hint_x : IntegrableOn (fun W : ℂ => η W + W.re * L_η W 1) Q volume :=
      hcont_x.continuousOn.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)
    have hint_y : IntegrableOn (fun W : ℂ => η W + W.im * L_η W Complex.I) Q volume :=
      hcont_y.continuousOn.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)
    rw [hsplit_fn, MeasureTheory.integral_add hint_x hint_y]
    have hIx : ∫ W in Q, (η W + W.re * L_η W 1) = 4 * M ^ 2 := by
      rw [s6_integral_square_swap (-M) M (-M) M (by linarith) (by linarith) _ hint_x]
      have hinner : ∀ y : ℝ, ∫ x in (-M)..M,
          (η ((x : ℂ) + (y : ℂ) * Complex.I) + ((x : ℂ) + (y : ℂ) * Complex.I).re *
            L_η ((x : ℂ) + (y : ℂ) * Complex.I) 1) = 2 * M := fun y => by
        have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t * η ((t : ℂ) + (y : ℂ) * Complex.I))
            (η ((x : ℂ) + (y : ℂ) * Complex.I) + ((x : ℂ) + (y : ℂ) * Complex.I).re *
              L_η ((x : ℂ) + (y : ℂ) * Complex.I) 1) x := fun x => by
          have hpath : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) 1 x := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
          have hηx : HasDerivAt (fun t : ℝ => η ((t : ℂ) + (y : ℂ) * Complex.I))
              (L_η ((x : ℂ) + (y : ℂ) * Complex.I) 1) x :=
            (hη_fderiv _).comp_hasDerivAt x hpath
          have hprod := (hasDerivAt_id' x).fun_mul hηx
          simpa [one_mul] using hprod
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
          ((hcont_x.comp (Complex.continuous_ofReal.add continuous_const)).intervalIntegrable _ _)]
        have h1 : η ((M : ℂ) + (y : ℂ) * Complex.I) = 1 :=
          hbdry_1 _ (le_trans (by simp [abs_of_pos hM_pos]) (Complex.abs_re_le_norm _))
        have h2 : η (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I) = 1 :=
          hbdry_1 _ (le_trans (by simp [abs_of_pos hM_pos]) (Complex.abs_re_le_norm _))
        rw [h1, h2]; ring
      simp_rw [hinner]; rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hIy : ∫ W in Q, (η W + W.im * L_η W Complex.I) = 4 * M ^ 2 := by
      rw [s6_integral_square_eq_iterated (-M) M (-M) M (by linarith) (by linarith) _ hint_y]
      have hinner : ∀ x : ℝ, ∫ y in (-M)..M,
          (η ((x : ℂ) + (y : ℂ) * Complex.I) + ((x : ℂ) + (y : ℂ) * Complex.I).im *
            L_η ((x : ℂ) + (y : ℂ) * Complex.I) Complex.I) = 2 * M := fun x => by
        have hd : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t * η ((x : ℂ) + (t : ℂ) * Complex.I))
            (η ((x : ℂ) + (y : ℂ) * Complex.I) + ((x : ℂ) + (y : ℂ) * Complex.I).im *
              L_η ((x : ℂ) + (y : ℂ) * Complex.I) Complex.I) y := fun y => by
          have hpath : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
          have hηy : HasDerivAt (fun t : ℝ => η ((x : ℂ) + (t : ℂ) * Complex.I))
              (L_η ((x : ℂ) + (y : ℂ) * Complex.I) Complex.I) y :=
            (hη_fderiv _).comp_hasDerivAt y hpath
          have hprod := (hasDerivAt_id' y).fun_mul hηy
          simpa [one_mul] using hprod
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
          ((hcont_y.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _)]
        have h1 : η ((x : ℂ) + (M : ℂ) * Complex.I) = 1 :=
          hbdry_1 _ (le_trans (by simp [abs_of_pos hM_pos]) (Complex.abs_im_le_norm _))
        have h2 : η ((x : ℂ) + ((-M : ℝ) : ℂ) * Complex.I) = 1 :=
          hbdry_1 _ (le_trans (by simp [abs_of_pos hM_pos]) (Complex.abs_im_le_norm _))
        rw [h1, h2]; ring
      simp_rw [hinner]; rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith
  have hQ_const : ∫ _ in Q, (2 : ℝ) = 8 * M ^ 2 := by
    rw [s6_integral_square_eq_iterated (-M) M (-M) M (by linarith) (by linarith) _
      (continuousOn_const.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc))]
    simp [intervalIntegral.integral_const]; ring
  have hL_nonneg : 0 ≤ ∫ W in Q, L_η W W := by
    have h1 : ∫ W in Q, (2 * (1 - η W)) = ∫ W in Q, L_η W W := by
      have hint1 : IntegrableOn (fun W : ℂ => 2 * η W) Q volume :=
        (continuous_const.mul hη_cont).continuousOn.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)
      have hint2 : IntegrableOn (fun W : ℂ => L_η W W) Q volume :=
        hL_cont.continuousOn.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)
      have hintc : IntegrableOn (fun _ : ℂ => (2 : ℝ)) Q volume :=
        (continuousOn_const (c := (2 : ℝ))).integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)
      rw [MeasureTheory.integral_add hint1 hint2] at hQ_eval
      have hsub : ∫ W in Q, (2 * (1 - η W)) = (∫ _ in Q, (2 : ℝ)) - ∫ W in Q, (2 * η W) := by
        rw [← MeasureTheory.integral_sub hintc hint1]
        refine MeasureTheory.setIntegral_congr_fun (isClosed_Icc.reProdIm isClosed_Icc).measurableSet (fun W _ => by ring)
      linarith
    rw [← h1]
    exact MeasureTheory.setIntegral_nonneg (isClosed_Icc.reProdIm isClosed_Icc).measurableSet
      (fun W _ => by linarith [hη_le1 W])
  -- Step D: Restrict `∫_Q L_η W W` to `g '' A(r₁, r₂)`, pull back to `A(r₁, r₂)`, and integrate in polar coordinates!
  set A : Set ℂ := {ζ : ℂ | r₁ < ‖ζ‖ ∧ ‖ζ‖ < r₂}
  have hA_open : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hA_sub_Abig : A ⊆ A_big := fun ζ hζ => ⟨by linarith [hζ.1, hr₁0], by linarith [hζ.2, hr₂1]⟩
  have hA_sub_punct : A ⊆ Metric.ball (0 : ℂ) 1 \ {0} := hA_sub_Abig.trans hAbig_sub
  have hgA_sub_Q : g '' A ⊆ Q := by
    rintro _ ⟨ζ, hζ, rfl⟩
    have hζ_cb : ζ ∈ Metric.closedBall (0 : ℂ) r₂ := mem_closedBall_zero_iff.mpr (le_of_lt hζ.2)
    have hgn : ‖g ζ‖ < M := by
      calc ‖g ζ‖ = ‖ζ⁻¹ + h ζ‖ := rfl
        _ ≤ ‖ζ⁻¹‖ + ‖h ζ‖ := norm_add_le _ _
        _ = ‖ζ‖⁻¹ + ‖h ζ‖ := by rw [norm_inv]
        _ ≤ r₁⁻¹ + M_h := add_le_add ((inv_le_inv₀ (lt_trans hr₁0 hζ.1) hr₁0).mpr (le_of_lt hζ.1)) (hh_bd ζ hζ_cb)
        _ < M := by dsimp [M]; rw [one_div]; linarith [le_max_right (M₀ + 1) (r₁⁻¹ + M_h + 1)]
    exact ⟨⟨by linarith [(abs_le.mp (le_trans (Complex.abs_re_le_norm _) (le_of_lt hgn))).1],
            by linarith [(abs_le.mp (le_trans (Complex.abs_re_le_norm _) (le_of_lt hgn))).2]⟩,
           ⟨by linarith [(abs_le.mp (le_trans (Complex.abs_im_le_norm _) (le_of_lt hgn))).1],
            by linarith [(abs_le.mp (le_trans (Complex.abs_im_le_norm _) (le_of_lt hgn))).2]⟩⟩
  have hL_eq_gA : ∫ W in Q, L_η W W = ∫ W in g '' A, L_η W W := by
    have hzero : ∀ W ∈ Q \ (g '' A), L_η W W = 0 := by
      rintro W ⟨_, hnotA⟩
      dsimp [L_η]; split_ifs with hAb
      · rcases hAb with ⟨ζ, hζAb, rfl⟩
        rw [hginv_g ζ (hAbig_sub hζAb)]
        have hnot : ¬ (r₁ < ‖ζ‖ ∧ ‖ζ‖ < r₂) := fun h => hnotA ⟨ζ, h, rfl⟩
        have hd0 : s6CutoffDeriv r₁ r₂ ‖ζ‖ = 0 := by
          by_cases h1 : ‖ζ‖ ≤ r₁
          · simp [s6CutoffDeriv, h1]
          · have h2 : r₂ ≤ ‖ζ‖ := not_lt.mp (fun hlt => hnot ⟨not_le.mp h1, hlt⟩)
            simp [s6CutoffDeriv, h1, h2]
        rw [hd0, zero_mul, zero_smul, zero_apply]
      · rfl
    have hgA_meas : MeasurableSet (g '' A) := (hg_open_img A hA_open hA_sub_punct).measurableSet
    have hQ_meas : MeasurableSet Q := (isClosed_Icc.reProdIm isClosed_Icc).measurableSet
    have hint_Q' : IntegrableOn (fun W => L_η W W) Q volume :=
      hL_cont.continuousOn.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)
    have h1 := MeasureTheory.setIntegral_union (s := g '' A) (t := Q \ (g '' A))
      disjoint_sdiff_self_right (hQ_meas.diff hgA_meas)
      (hint_Q'.mono_set hgA_sub_Q) (hint_Q'.mono_set Set.sdiff_subset)
    rw [Set.union_sdiff_cancel hgA_sub_Q] at h1
    have h2 : ∫ W in Q \ (g '' A), L_η W W = 0 :=
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero hzero
    linarith
  rw [hL_eq_gA, s6_integral_image_holomorphic hA_open (hg_diff.mono hA_sub_punct) (hinj.mono hA_sub_punct)] at hL_nonneg
  -- Simplify integrand on `A`: `‖g' ζ‖² * L_η (g ζ) (g ζ) = (s6CutoffDeriv r₁ r₂ ‖ζ‖ / ‖ζ‖) * Re (star (g ζ) * ζ * deriv g ζ)`!
  have hrew_A : (∫ ζ in A, ‖deriv g ζ‖ ^ 2 * L_η (g ζ) (g ζ)) =
      ∫ ζ in A, (s6CutoffDeriv r₁ r₂ ‖ζ‖ * ‖ζ‖⁻¹) * (star (g ζ) * ζ * deriv g ζ).re := by
    refine MeasureTheory.setIntegral_congr_fun hA_open.measurableSet (fun ζ hζ => ?_)
    have hgζ_Ab : g ζ ∈ g '' A_big := mem_image_of_mem g (hA_sub_Abig hζ)
    dsimp [L_η]
    rw [ite_eq_left hgζ_Ab, hginv_g ζ (hA_sub_punct hζ)]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      one_apply_eq_self, smul_eq_mul]
    have hgd_ne : deriv g ζ ≠ 0 := hg_deriv_ne ζ (hA_sub_punct hζ)
    have hnorm_sq : ((‖deriv g ζ‖ ^ 2 : ℝ) : ℂ) * (deriv g ζ)⁻¹ = star (deriv g ζ) := by
      have h1 : star (deriv g ζ) * deriv g ζ = ((‖deriv g ζ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [← h1, mul_assoc, mul_inv_cancel₀ hgd_ne, mul_one]
    have hre_eq : ‖deriv g ζ‖ ^ 2 * (star ζ * (deriv g ζ)⁻¹ * g ζ).re = (star (g ζ) * ζ * deriv g ζ).re := by
      have h1 : (((‖deriv g ζ‖ ^ 2 : ℝ) : ℂ) * (star ζ * (deriv g ζ)⁻¹ * g ζ)).re =
          ‖deriv g ζ‖ ^ 2 * (star ζ * (deriv g ζ)⁻¹ * g ζ).re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [← h1]
      have h2 : ((‖deriv g ζ‖ ^ 2 : ℝ) : ℂ) * (star ζ * (deriv g ζ)⁻¹ * g ζ) =
          star (star (g ζ) * ζ * deriv g ζ) := by
        calc ((‖deriv g ζ‖ ^ 2 : ℝ) : ℂ) * (star ζ * (deriv g ζ)⁻¹ * g ζ)
            = star ζ * (((‖deriv g ζ‖ ^ 2 : ℝ) : ℂ) * (deriv g ζ)⁻¹) * g ζ := by ring
          _ = star ζ * star (deriv g ζ) * g ζ := by rw [hnorm_sq]
          _ = star (star (g ζ) * ζ * deriv g ζ) := by simp [star_mul']; ring
      rw [h2, Complex.star_def, Complex.conj_re]
    calc ‖deriv g ζ‖ ^ 2 * (s6CutoffDeriv r₁ r₂ ‖ζ‖ * ‖ζ‖⁻¹ * (star ζ * (deriv g ζ)⁻¹ * g ζ).re)
        = (s6CutoffDeriv r₁ r₂ ‖ζ‖ * ‖ζ‖⁻¹) * (‖deriv g ζ‖ ^ 2 * (star ζ * (deriv g ζ)⁻¹ * g ζ).re) := by ring
      _ = (s6CutoffDeriv r₁ r₂ ‖ζ‖ * ‖ζ‖⁻¹) * (star (g ζ) * ζ * deriv g ζ).re := by rw [hre_eq]
  rw [hrew_A] at hL_nonneg
  have hA_cont : ContinuousOn (fun ζ : ℂ => (s6CutoffDeriv r₁ r₂ ‖ζ‖ * ‖ζ‖⁻¹) * (star (g ζ) * ζ * deriv g ζ).re)
      {ζ : ℂ | r₁ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ r₂} := by
    have hsub : {ζ : ℂ | r₁ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ r₂} ⊆ Metric.ball (0 : ℂ) 1 \ {0} := fun ζ hζ =>
      ⟨mem_ball_zero_iff.mpr (lt_of_le_of_lt hζ.2 hr₂1), norm_pos_iff.mp (lt_of_lt_of_le hr₁0 hζ.1)⟩
    refine (((s6CutoffDeriv_continuous hr₁₂).continuousOn.comp continuous_norm.continuousOn (mapsTo_univ _ _)).mul
      (continuous_norm.continuousOn.inv₀ fun ζ hζ => norm_ne_zero_iff.mpr (hsub hζ).2)).mul
      (Complex.continuous_re.continuousOn.comp
        (((Complex.continuous_conj.continuousOn.comp (hg_diff.continuousOn.mono hsub) (mapsTo_univ _ _)).mul
          continuousOn_id).mul ((hg_diff.deriv hopen_punct).continuousOn.mono hsub)) (mapsTo_univ _ _))
  rw [s6_integral_annulus_polar hr₁0 hr₁₂ _ hA_cont] at hL_nonneg
  -- Step E: Evaluate the inner `θ`-integral for each `ρ ∈ [r₁, r₂]`!
  have hinner_ge : ∀ ρ ∈ Icc r₁ r₂,
      2 * Real.pi * (-ρ⁻¹ ^ 2 + ‖deriv h 0‖ ^ 2 * ρ ^ 2) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (star (g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            deriv g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := by
    intro ρ hρ
    have hρ0 : 0 < ρ := lt_of_lt_of_le hr₁0 hρ.1
    have hρ1 : ρ < 1 := lt_of_le_of_lt hρ.2 hr₂1
    have hh'_diff : DifferentiableOn ℂ (deriv h) (Metric.ball 0 1) := hh.deriv Metric.isOpen_ball
    have hg_deriv : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0}, deriv g ζ = -(ζ ^ 2)⁻¹ + deriv h ζ := by
      intro ζ hζ
      have h1 : HasDerivAt (fun w : ℂ => w⁻¹) (-(ζ ^ 2)⁻¹) ζ := hasDerivAt_inv hζ.2
      have h2 : HasDerivAt h (deriv h ζ) ζ := (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hζ.1)).hasDerivAt
      exact (h1.add h2).deriv
    have hcross1 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (star (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) *
          (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).re) = 0 := by
      -- Notice `star ((ρ e^{iθ})⁻¹) * (ρ e^{iθ}) * h'(ρ e^{iθ}) = e^{2 i θ} h'(ρ e^{iθ}) = (1 / (i ρ²)) * z h'(z) * dz/dθ`!
      have hci : (∮ z in C(0, ρ), z * deriv h z) = 0 := by
        have hdiff_cl : DiffContOnCl ℂ (fun z => z * deriv h z) (Metric.ball 0 ρ) :=
          ⟨(differentiableOn_id.mul hh'_diff).mono (Metric.ball_subset_ball hρ1.le),
           (differentiableOn_id.mul hh'_diff).continuousOn.mono
             (closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hρ1))⟩
        exact hdiff_cl.circleIntegral_eq_zero hρ0.le
      have hci_eq : (∮ z in C(0, ρ), z * deriv h z) =
          Complex.I * (ρ : ℂ) ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            star (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) *
              (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
        simp only [circleIntegral, deriv_circleMap, circleMap, zero_add, smul_eq_mul]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun θ _ => ?_)
        have hstar_inv : star (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) =
            (ρ : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [mul_inv, star_mul', Complex.star_def, map_inv₀, map_inv₀, Complex.conj_ofReal,
            ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
            Complex.exp_neg, inv_inv, mul_comm]
        rw [hstar_inv]
        have hrc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ0)
        field_simp [hrc]
      rw [hci_eq] at hci
      have hcoeff_ne : Complex.I * (ρ : ℂ) ^ 2 ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt hρ0)))
      have hint0 := (mul_eq_zero.mp hci).resolve_left hcoeff_ne
      have hz_c : Continuous (fun θ : ℝ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
      have hz_m : ∀ θ : ℝ, (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := fun θ => by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hρ0), Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ1
      have hcont_c : Continuous (fun θ : ℝ =>
          star (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) *
            (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) :=
        (Complex.continuous_conj.comp (hz_c.inv₀ fun θ => mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hρ0))
          (Complex.exp_ne_zero _))).mul (hz_c.mul (hh'_diff.continuousOn.comp_continuous hz_c hz_m))
      have hre := Complex.reCLM.intervalIntegral_comp_comm (μ := volume) (hcont_c.intervalIntegrable 0 (2 * Real.pi))
      simpa only [Complex.reCLM_apply] using hre.trans (by rw [hint0, map_zero])
    have hcross2 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (star (h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          (-((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)).re) = 0 := by
      have hci : (∮ z in C(0, ρ), h z) = 0 := by
        have hdiff_cl : DiffContOnCl ℂ h (Metric.ball 0 ρ) :=
          ⟨hh.mono (Metric.ball_subset_ball hρ1.le),
           hh.continuousOn.mono (closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hρ1))⟩
        exact hdiff_cl.circleIntegral_eq_zero hρ0.le
      have hci_eq : (∮ z in C(0, ρ), h z) =
          Complex.I * (ρ : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp ((θ : ℂ) * Complex.I) * h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        simp only [circleIntegral, deriv_circleMap, circleMap, zero_add, smul_eq_mul]
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr (fun θ _ => by ring)
      rw [hci_eq] at hci
      have hcoeff_ne : Complex.I * (ρ : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hρ0))
      have hint0 := (mul_eq_zero.mp hci).resolve_left hcoeff_ne
      have hz_c : Continuous (fun θ : ℝ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
      have hz_m : ∀ θ : ℝ, (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := fun θ => by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hρ0), Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ1
      have hcont_c : Continuous (fun θ : ℝ =>
          Complex.exp ((θ : ℂ) * Complex.I) * h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
          (hh.continuousOn.comp_continuous hz_c hz_m)
      have hre0 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Complex.exp ((θ : ℂ) * Complex.I) * h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re) = 0 := by
        have hre := Complex.reCLM.intervalIntegral_comp_comm (μ := volume) (hcont_c.intervalIntegrable 0 (2 * Real.pi))
        simpa only [Complex.reCLM_apply] using hre.trans (by rw [hint0, map_zero])
      have hrew_pt : ∀ θ : ℝ,
          (star (h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (-((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)).re =
          -ρ⁻¹ * (Complex.exp ((θ : ℂ) * Complex.I) * h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := fun θ => by
        have hexp_conj : starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) = (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
          rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.exp_neg]
        have h1 : star (star (h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (-((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)) =
            ((-ρ⁻¹ : ℝ) : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
          rw [star_mul', star_star, star_neg, mul_inv, star_mul', Complex.star_def, map_inv₀, map_inv₀,
            Complex.conj_ofReal, hexp_conj, inv_inv]
          push_cast; ring
        rw [← Complex.conj_re, ← Complex.star_def, h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      simp_rw [hrew_pt]; rw [intervalIntegral.integral_const_mul, hre0, mul_zero]
    have hz_c : Continuous (fun θ : ℝ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    have hz_m : ∀ θ : ℝ, (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := fun θ => by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hρ0), Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ1
    have hsplit : ∀ θ : ℝ,
        (star (g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          deriv g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re =
        (-(ρ⁻¹ ^ 2)) +
        (star (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) *
          (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).re +
        (star (h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          (-((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)).re +
        (star (h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := by
      intro θ
      set z : ℂ := (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hz_ne : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hρ0)) (Complex.exp_ne_zero _)
      have hzd : deriv g z = -(z ^ 2)⁻¹ + deriv h z := hg_deriv z ⟨hz_m θ, hz_ne⟩
      have hz_mul_d : z * deriv g z = -z⁻¹ + z * deriv h z := by rw [hzd]; field_simp [hz_ne]
      have hlead : (star z⁻¹ * (-z⁻¹)).re = -(ρ⁻¹ ^ 2) := by
        rw [mul_neg, Complex.neg_re, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re, norm_inv, show ‖z‖ = ρ by
            dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ0),
              Complex.norm_exp_ofReal_mul_I, mul_one]]
      have hexp : star (g z) * z * deriv g z =
          star z⁻¹ * (-z⁻¹) + star z⁻¹ * (z * deriv h z) + star (h z) * (-z⁻¹) + star (h z) * z * deriv h z := by
        have hzg : star (g z) * z * deriv g z = star (g z) * (z * deriv g z) := by ring
        rw [hzg, hz_mul_d]
        dsimp only [g]; rw [star_add]; ring
      rw [hexp, Complex.add_re, Complex.add_re, Complex.add_re, hlead]
    have hcont1 : Continuous (fun _ : ℝ => -(ρ⁻¹ ^ 2)) := continuous_const
    have hcont2 : Continuous (fun θ : ℝ =>
        (star (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) *
          (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).re) :=
      Complex.continuous_re.comp ((Complex.continuous_conj.comp (hz_c.inv₀ fun θ =>
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hρ0)) (Complex.exp_ne_zero _))).mul
        (hz_c.mul (hh'_diff.continuousOn.comp_continuous hz_c hz_m)))
    have hcont3 : Continuous (fun θ : ℝ =>
        (star (h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          (-((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)).re) :=
      Complex.continuous_re.comp ((Complex.continuous_conj.comp (hh.continuousOn.comp_continuous hz_c hz_m)).mul
        (hz_c.inv₀ fun θ => mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hρ0)) (Complex.exp_ne_zero _)).neg)
    have hcont4 : Continuous (fun θ : ℝ =>
        (star (h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re) :=
      Complex.continuous_re.comp (((Complex.continuous_conj.comp (hh.continuousOn.comp_continuous hz_c hz_m)).mul hz_c).mul
        (hh'_diff.continuousOn.comp_continuous hz_c hz_m))
    have hi1 : IntervalIntegrable (fun _ : ℝ => -(ρ⁻¹ ^ 2)) volume 0 (2 * Real.pi) := hcont1.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ : ℝ =>
        (star (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) *
          (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).re) volume 0 (2 * Real.pi) :=
      hcont2.intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun θ : ℝ =>
        (star (h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          (-((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)).re) volume 0 (2 * Real.pi) :=
      hcont3.intervalIntegrable _ _
    have hi4 : IntervalIntegrable (fun θ : ℝ =>
        (star (h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re) volume 0 (2 * Real.pi) :=
      hcont4.intervalIntegrable _ _
    simp_rw [hsplit]
    rw [intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
      intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, hcross1, hcross2, add_zero, add_zero]
    have hge4 := circle_re_star_mul_z_deriv_ge hh hρ0 hρ1
    linarith
  -- Step F: Since `s6CutoffDeriv r₁ r₂ ρ ≤ 0`, multiply `hinner_ge` by `s6CutoffDeriv r₁ r₂ ρ` and integrate `ρ ∈ [r₁, r₂]`!
  have houter_le : (∫ ρ in r₁..r₂, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ρ * ((s6CutoffDeriv r₁ r₂ ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ *
        ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖⁻¹) *
        (star (g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          deriv g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re)) ≤
      2 * Real.pi * (r₁⁻¹ ^ 2 - ‖deriv h 0‖ ^ 2 * r₁ ^ 2) := by
    have hpt_le : ∀ ρ ∈ Icc r₁ r₂,
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ρ * ((s6CutoffDeriv r₁ r₂ ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ *
            ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖⁻¹) *
            (star (g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
              ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              deriv g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re)) ≤
        (-s6CutoffDeriv r₁ r₂ ρ) * (2 * Real.pi * (r₁⁻¹ ^ 2 - ‖deriv h 0‖ ^ 2 * r₁ ^ 2)) := by
      intro ρ hρ
      have hρ0 : 0 < ρ := lt_of_lt_of_le hr₁0 hρ.1
      have hnorm_ρ : ∀ θ : ℝ, ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = ρ := fun θ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ0), Complex.norm_exp_ofReal_mul_I, mul_one]
      have hsimp : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ρ * ((s6CutoffDeriv r₁ r₂ ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ *
            ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖⁻¹) *
            (star (g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
              ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              deriv g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re)) =
          s6CutoffDeriv r₁ r₂ ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (star (g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
              ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              deriv g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun θ _ => ?_)
        rw [hnorm_ρ θ]
        have : ρ * (s6CutoffDeriv r₁ r₂ ρ * ρ⁻¹) = s6CutoffDeriv r₁ r₂ ρ := by field_simp [ne_of_gt hρ0]
        rw [← mul_assoc, this]
      rw [hsimp]
      have hnonpos := s6CutoffDeriv_nonpos hr₁₂ ρ
      have hmono_val : 2 * Real.pi * (-r₁⁻¹ ^ 2 + ‖deriv h 0‖ ^ 2 * r₁ ^ 2) ≤
          2 * Real.pi * (-ρ⁻¹ ^ 2 + ‖deriv h 0‖ ^ 2 * ρ ^ 2) := by
        have h1 : ρ⁻¹ ^ 2 ≤ r₁⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt hρ0))
          ((inv_le_inv₀ hρ0 hr₁0).mpr hρ.1) 2
        have h2 : r₁ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (le_of_lt hr₁0) hρ.1 2
        have h3 : ‖deriv h 0‖ ^ 2 * r₁ ^ 2 ≤ ‖deriv h 0‖ ^ 2 * ρ ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        nlinarith [Real.pi_pos]
      have hge := le_trans hmono_val (hinner_ge ρ hρ)
      have hmul := mul_le_mul_of_nonpos_left hge hnonpos
      linarith
    have hrhs_int : (∫ ρ in r₁..r₂, (-s6CutoffDeriv r₁ r₂ ρ) * (2 * Real.pi * (r₁⁻¹ ^ 2 - ‖deriv h 0‖ ^ 2 * r₁ ^ 2))) =
        2 * Real.pi * (r₁⁻¹ ^ 2 - ‖deriv h 0‖ ^ 2 * r₁ ^ 2) := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ => s6Cutoff_hasDerivAt hr₁₂ ρ)
          ((s6CutoffDeriv_continuous hr₁₂).intervalIntegrable _ _)]
      simp [s6Cutoff, not_le.mpr hr₁₂]
    rw [← hrhs_int]
    let K_pol : ℝ → ℝ → ℝ := fun ρ θ =>
      ρ * ((s6CutoffDeriv r₁ r₂ ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ *
        ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖⁻¹) *
        (star (g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          deriv g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re)
    have hK_cont : ContinuousOn (fun p : ℝ × ℝ => K_pol p.1 p.2) (Icc r₁ r₂ ×ˢ Icc 0 (2 * Real.pi)) := by
      refine continuousOn_fst.mul (hA_cont.comp
        ((Complex.continuous_ofReal.comp continuous_fst).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).continuousOn ?_)
      rintro ⟨ρ, θ⟩ ⟨hρ, _⟩
      have hρ0 : 0 < ρ := lt_of_lt_of_le hr₁0 hρ.1
      simp only [mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ0),
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ
    have hL_cont_outer : ContinuousOn (fun ρ : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), K_pol ρ θ) (Icc r₁ r₂) := by
      have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hK_cont
      rw [Metric.continuousOn_iff]
      intro t ht η hη
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (η / (2 * Real.pi + 1)) (by positivity)
      refine ⟨δ, hδ, fun s hs hst => ?_⟩
      have hi_s : IntervalIntegrable (fun θ => K_pol s θ) volume 0 (2 * Real.pi) :=
        (hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun θ hθ => ⟨hs, hθ⟩)).intervalIntegrable_of_Icc (by positivity)
      have hi_t : IntervalIntegrable (fun θ => K_pol t θ) volume 0 (2 * Real.pi) :=
        (hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun θ hθ => ⟨ht, hθ⟩)).intervalIntegrable_of_Icc (by positivity)
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hi_s hi_t]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
        (f := fun θ => K_pol s θ - K_pol t θ) (C := η / (2 * Real.pi + 1)) (fun θ hθ => by
          rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
          have hθ_cc : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨le_of_lt hθ.1, hθ.2⟩
          have hdist_p : dist (s, θ) (t, θ) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hst
          have h1 := hδ_uc (s, θ) ⟨hs, hθ_cc⟩ (t, θ) ⟨ht, hθ_cc⟩ hdist_p
          simpa [Real.dist_eq] using h1.le)
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hbd
      have hlt : η / (2 * Real.pi + 1) * (2 * Real.pi) < η := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
      linarith
    exact intervalIntegral.integral_mono_on (le_of_lt hr₁₂)
      (hL_cont_outer.intervalIntegrable_of_Icc (le_of_lt hr₁₂))
      (((s6CutoffDeriv_continuous hr₁₂).neg.mul continuous_const).intervalIntegrable _ _) hpt_le
  have hdiff_nn : 0 ≤ r₁⁻¹ ^ 2 - ‖deriv h 0‖ ^ 2 * r₁ ^ 2 := by
    nlinarith [Real.pi_pos, hL_nonneg, houter_le]
  have hsq : ‖deriv h 0‖ ^ 2 ≤ (r₁⁻¹ ^ 2) ^ 2 := by
    have hr12_pos : 0 < r₁ ^ 2 := sq_pos_of_pos hr₁0
    have hmul := mul_le_mul_of_nonneg_right hdiff_nn (inv_nonneg.mpr (le_of_lt hr12_pos))
    have h1 : (r₁⁻¹ ^ 2 - ‖deriv h 0‖ ^ 2 * r₁ ^ 2) * (r₁ ^ 2)⁻¹ = (r₁⁻¹ ^ 2) ^ 2 - ‖deriv h 0‖ ^ 2 := by
      field_simp [ne_of_gt hr₁0]
    linarith
  nlinarith [norm_nonneg (deriv h 0), sq_nonneg r₁⁻¹]

theorem bieberbach_a2_le_two {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinj : InjOn f (Metric.ball 0 1))
    (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1) :
    ‖deriv (deriv f) 0‖ ≤ 4 := by
  -- Write `f(z) = z * q(z)` where `q = dslope f 0` is holomorphic and nonvanishing on `𝔻` with `q 0 = 1`!
  let q : ℂ → ℂ := dslope f 0
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).mpr hf
  have hq0 : q 0 = 1 := by dsimp [q]; rw [dslope_same, hf'0]
  have hf_eq_zq : ∀ z : ℂ, z * q z = f z := fun z => by
    simpa [q, hf0, smul_eq_mul] using sub_smul_dslope f 0 z
  have hq_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z ≠ 0 := by
    intro z hz h0
    by_cases hz0 : z = 0
    · subst hz0; rw [hq0] at h0; exact one_ne_zero h0
    · have hfz : f z = 0 := by rw [← hf_eq_zq z, h0, mul_zero]
      exact hz0 (hinj hz (Metric.mem_ball_self zero_lt_one) (hfz.trans hf0.symm))
  -- Take holomorphic square root `s` of `q` on simply connected `𝔻` with `s 0 = 1`!
  have hD_sc : IsAnalyticallySimplyConnected (Metric.ball (0 : ℂ) 1) := by
    have hno : HasNoHoles (Metric.ball (0 : ℂ) 1) := by
      have heq : Metric.ball (0 : ℂ) 1 = connectedComponentIn {z : ℂ | ‖(X : ℂ[X]).eval z - 0‖ < 1} 0 := by
        have hS : {z : ℂ | ‖(X : ℂ[X]).eval z - 0‖ < 1} = Metric.ball (0 : ℂ) 1 := by
          ext z; simp [Metric.mem_ball, dist_zero_right]
        rw [hS, ((convex_ball (0 : ℂ) 1).isPreconnected.connectedComponentIn (Metric.mem_ball_self zero_lt_one))]
      rw [heq]
      exact hasNoHoles_polySublevel_component X 0 1 (by simp) (by simp)
    exact isAnalyticallySimplyConnected_of_hasNoHoles hno
  obtain ⟨s₀, hs₀_diff, hs₀_sq⟩ := hD_sc.2.2 q hq_diff hq_ne
  have hs₀0_sq : s₀ 0 ^ 2 = 1 := by rw [hs₀_sq 0 (Metric.mem_ball_self zero_lt_one), hq0]
  let s : ℂ → ℂ := fun z => if s₀ 0 = 1 then s₀ z else -s₀ z
  have hs_diff : DifferentiableOn ℂ s (Metric.ball 0 1) := by
    dsimp [s]; split_ifs
    · exact hs₀_diff
    · exact hs₀_diff.neg
  have hs_sq : ∀ z ∈ Metric.ball (0 : ℂ) 1, s z ^ 2 = q z := fun z hz => by
    dsimp [s]; split_ifs
    · exact hs₀_sq z hz
    · rw [neg_sq]; exact hs₀_sq z hz
  have hs0 : s 0 = 1 := by
    dsimp [s]; split_ifs with h1
    · exact h1
    · rcases sq_eq_one_iff.mp hs₀0_sq with h | h
      · exact (h1 h).elim
      · rw [h]; norm_num
  have hs_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, s z ≠ 0 := fun z hz h0 =>
    hq_ne z hz (by rw [← hs_sq z hz, h0]; simp)
  -- Odd univalent transform `F(ζ) = ζ * s(ζ²)` and inverse `g(ζ) = 1 / F(ζ) = ζ⁻¹ + h(ζ)`!
  let F : ℂ → ℂ := fun ζ => ζ * s (ζ ^ 2)
  have hF_inj : InjOn F (Metric.ball 0 1) := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ heq
    have hsq1 : ζ₁ ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_pow]
      nlinarith [mem_ball_zero_iff.mp hζ₁, norm_nonneg ζ₁]
    have hsq2 : ζ₂ ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_pow]
      nlinarith [mem_ball_zero_iff.mp hζ₂, norm_nonneg ζ₂]
    have hf_eq : f (ζ₁ ^ 2) = f (ζ₂ ^ 2) := by
      calc f (ζ₁ ^ 2) = ζ₁ ^ 2 * q (ζ₁ ^ 2) := (hf_eq_zq _).symm
        _ = F ζ₁ ^ 2 := by dsimp [F]; rw [mul_pow, hs_sq _ hsq1]
        _ = F ζ₂ ^ 2 := by rw [heq]
        _ = ζ₂ ^ 2 * q (ζ₂ ^ 2) := by dsimp [F]; rw [mul_pow, hs_sq _ hsq2]
        _ = f (ζ₂ ^ 2) := hf_eq_zq _
    have hsq_eq : ζ₁ ^ 2 = ζ₂ ^ 2 := hinj hsq1 hsq2 hf_eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h1 | h2
    · exact h1
    · have hF_neg : F ζ₁ = -F ζ₂ := by dsimp [F]; rw [h2, neg_sq]; ring
      have hF2_0 : F ζ₂ = 0 := by
        have h2f : (2 : ℂ) * F ζ₂ = 0 := by linear_combination hF_neg - heq
        exact (mul_eq_zero.mp h2f).resolve_left two_ne_zero
      have hζ2_0 : ζ₂ = 0 := (mul_eq_zero.mp hF2_0).resolve_right (hs_ne _ hsq2)
      rw [h2, hζ2_0, neg_zero]
  let r : ℂ → ℂ := dslope (fun z => (s z)⁻¹) 0
  have hr_diff : DifferentiableOn ℂ r (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).mpr
      (hs_diff.inv hs_ne)
  have hsinv_eq : ∀ z : ℂ, z * r z = (s z)⁻¹ - 1 := fun z => by
    have h0 : (s 0)⁻¹ = 1 := by rw [hs0, inv_one]
    simpa [r, h0, smul_eq_mul] using sub_smul_dslope (fun w => (s w)⁻¹) 0 z
  let h : ℂ → ℂ := fun ζ => ζ * r (ζ ^ 2)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) := by
    intro ζ hζ
    have hsq : ζ ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_pow]; nlinarith [mem_ball_zero_iff.mp hζ, norm_nonneg ζ]
    have hpow : DifferentiableAt ℂ (fun z : ℂ => z ^ 2) ζ := differentiableAt_id.pow 2
    have hcomp : DifferentiableAt ℂ (fun z : ℂ => r (z ^ 2)) ζ :=
      DifferentiableAt.comp (g := r) (f := fun z : ℂ => z ^ 2) ζ
        (hr_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hsq)) hpow
    exact (differentiableAt_id.mul hcomp).differentiableWithinAt
  have hg_eq_Finv : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0}, ζ⁻¹ + h ζ = (F ζ)⁻¹ := by
    intro ζ ⟨_, hζ0⟩
    have h1 := hsinv_eq (ζ ^ 2)
    dsimp [h, F]
    rw [mul_inv]
    have h2 : ζ * r (ζ ^ 2) = ζ⁻¹ * (ζ ^ 2 * r (ζ ^ 2)) := by field_simp [hζ0]
    rw [h2, h1]; ring
  have hg_inj : InjOn (fun ζ : ℂ => ζ⁻¹ + h ζ) (Metric.ball 0 1 \ {0}) := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ heq
    dsimp only at heq
    rw [hg_eq_Finv ζ₁ hζ₁, hg_eq_Finv ζ₂ hζ₂] at heq
    exact hF_inj hζ₁.1 hζ₂.1 (inv_injective heq)
  have hb1 : ‖deriv h 0‖ ≤ 1 := gronwall_area_b1_le_one hh_diff hg_inj
  -- Compute `deriv h 0 = r 0 = -deriv s 0 = -(1/2) * deriv q 0 = -(1/4) * deriv (deriv f) 0`!
  have hh_d0 : deriv h 0 = r 0 := by
    have hpow : DifferentiableAt ℂ (fun z : ℂ => z ^ 2) (0 : ℂ) := differentiableAt_id.pow 2
    have hr0 : DifferentiableAt ℂ (fun ζ => r (ζ ^ 2)) 0 :=
      DifferentiableAt.comp (g := r) (f := fun z : ℂ => z ^ 2) (0 : ℂ)
        (hr_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp : (0 : ℂ) ^ 2 ∈ Metric.ball 0 1))) hpow
    simpa [h] using ((hasDerivAt_id' (0 : ℂ)).fun_mul hr0.hasDerivAt).deriv
  have hr0_eq : r 0 = -deriv s 0 := by
    dsimp [r]; rw [dslope_same]
    have hs_at : HasDerivAt s (deriv s 0) 0 :=
      (hs_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
    have h1 := hs_at.fun_inv (by rw [hs0]; exact one_ne_zero)
    simpa [hs0] using h1.deriv
  have hq'_eq : deriv q 0 = 2 * deriv s 0 := by
    have hs_at : HasDerivAt s (deriv s 0) 0 :=
      (hs_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
    have hev : q =ᶠ[𝓝 (0 : ℂ)] fun z => s z ^ 2 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) (fun z hz => (hs_sq z hz).symm)
    rw [hev.deriv_eq]
    simpa [hs0] using (hs_at.fun_pow 2).deriv
  have hf''_eq : deriv (deriv f) 0 = 2 * deriv q 0 := by
    have hq_at : DifferentiableOn ℂ q (Metric.ball 0 1) := hq_diff
    have hf'_ev : deriv f =ᶠ[𝓝 (0 : ℂ)] fun z => q z + z * deriv q z := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
      have hq_z : HasDerivAt q (deriv q z) z := (hq_at.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
      have hev : f =ᶠ[𝓝 z] fun w => w * q w := Eventually.of_forall (fun w => (hf_eq_zq w).symm)
      rw [hev.deriv_eq]
      simpa [one_mul] using ((hasDerivAt_id' z).fun_mul hq_z).deriv
    rw [hf'_ev.deriv_eq]
    have hq'_at : DifferentiableAt ℂ (deriv q) 0 :=
      (hq_diff.deriv Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    have hq0_at : HasDerivAt q (deriv q 0) 0 :=
      (hq_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
    have hd := hq0_at.fun_add ((hasDerivAt_id' (0 : ℂ)).fun_mul hq'_at.hasDerivAt)
    simpa [two_mul] using hd.deriv
  have hrel : deriv (deriv f) 0 = -4 * deriv h 0 := by
    rw [hf''_eq, hq'_eq, hh_d0, hr0_eq]; ring
  rw [hrel, norm_mul, norm_neg, norm_ofNat]
  linarith

theorem koebe_quarter {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinj : InjOn f (Metric.ball 0 1))
    (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1)
    {w₀ : ℂ} (hw₀ : w₀ ∉ f '' Metric.ball 0 1) :
    1 / 4 ≤ ‖w₀‖ := by
  have hw₀_ne : w₀ ≠ 0 := fun h0 => hw₀ ⟨0, Metric.mem_ball_self zero_lt_one, hf0.trans h0.symm⟩
  have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, w₀ - f z ≠ 0 := fun z hz h0 =>
    hw₀ ⟨z, hz, (sub_eq_zero.mp h0).symm⟩
  let f₁ : ℂ → ℂ := fun z => w₀ * f z / (w₀ - f z)
  have hf₁_diff : DifferentiableOn ℂ f₁ (Metric.ball 0 1) :=
    ((differentiableOn_const w₀).mul hf).div ((differentiableOn_const w₀).sub hf) hden_ne
  have hf₁_inj : InjOn f₁ (Metric.ball 0 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 := hden_ne z₁ hz₁
    have h2 := hden_ne z₂ hz₂
    have hcross : w₀ * f z₁ * (w₀ - f z₂) = w₀ * f z₂ * (w₀ - f z₁) := (div_eq_div_iff h1 h2).mp heq
    have h3 : w₀ ^ 2 * (f z₁ - f z₂) = 0 := by linear_combination hcross
    exact hinj hz₁ hz₂ (sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 hw₀_ne)))
  have hf₁0 : f₁ 0 = 0 := by simp [f₁, hf0]
  have hf₁_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv f₁ z = w₀ ^ 2 * deriv f z / (w₀ - f z) ^ 2 := by
    intro z hz
    have hf_z : HasDerivAt f (deriv f z) z := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
    have hd := (hf_z.const_mul w₀).fun_div ((hasDerivAt_const z w₀).fun_sub hf_z) (hden_ne z hz)
    dsimp only [f₁]; rw [hd.deriv]; ring
  have hf₁'0 : deriv f₁ 0 = 1 := by
    rw [hf₁_deriv 0 (Metric.mem_ball_self zero_lt_one), hf'0, hf0, sub_zero, mul_one, div_self (pow_ne_zero 2 hw₀_ne)]
  have hf₁''0 : deriv (deriv f₁) 0 = deriv (deriv f) 0 + 2 * w₀⁻¹ := by
    have hev : deriv f₁ =ᶠ[𝓝 (0 : ℂ)] fun z => w₀ ^ 2 * deriv f z / (w₀ - f z) ^ 2 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) hf₁_deriv
    rw [hev.deriv_eq]
    have hf_0 : HasDerivAt f 1 0 := by
      simpa [hf'0] using (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
    have hf'_0 : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
      ((hf.deriv Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
    have hnum := hf'_0.const_mul (w₀ ^ 2)
    have hden := ((hasDerivAt_const (0 : ℂ) w₀).fun_sub hf_0).fun_pow 2
    have hquot := hnum.fun_div hden (by rw [hf0, sub_zero]; exact pow_ne_zero 2 hw₀_ne)
    rw [hquot.deriv, hf0, hf'0]
    field_simp [hw₀_ne]; ring
  have h1 := bieberbach_a2_le_two hf hinj hf0 hf'0
  have h2 := bieberbach_a2_le_two hf₁_diff hf₁_inj hf₁0 hf₁'0
  rw [hf₁''0] at h2
  have htri : ‖2 * w₀⁻¹‖ ≤ 8 := by
    calc ‖2 * w₀⁻¹‖ = ‖(deriv (deriv f) 0 + 2 * w₀⁻¹) - deriv (deriv f) 0‖ := by ring_nf
      _ ≤ ‖deriv (deriv f) 0 + 2 * w₀⁻¹‖ + ‖deriv (deriv f) 0‖ := norm_sub_le _ _
      _ ≤ 8 := by linarith
  rw [norm_mul, norm_ofNat, norm_inv] at htri
  have hpos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  have hinv_le : ‖w₀‖⁻¹ ≤ 4 := by linarith
  rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 4)] at hinv_le
  linarith

theorem first_inverse_crit_ge_quarter {d : ℕ} {P : ℂ[X]} (hP : IsNormalized d P)
    {f : ℂ → ℂ} (hinv : IsFirstInverseBranch P f 1)
    {c : ℂ} (hc : P.derivative.eval c = 0) :
    1 / 4 ≤ ‖c‖ := by
  have hf_inj : InjOn f (Metric.ball 0 1) := fun w₁ hw₁ w₂ hw₂ heq => by
    rw [← hinv.2.2.2.1 w₁ hw₁, ← hinv.2.2.2.1 w₂ hw₂, heq]
  have hf'0 : deriv f 0 = 1 := by
    have hf_at : HasDerivAt f (deriv f 0) 0 :=
      (hinv.2.1.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
    have hcomp : HasDerivAt (fun w => P.eval (f w)) (P.derivative.eval 0 * deriv f 0) 0 := by
      simpa [Function.comp_def, hinv.2.2.1] using (P.hasDerivAt (f 0)).comp 0 hf_at
    have hid : HasDerivAt (fun w => P.eval (f w)) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) (fun w hw => hinv.2.2.2.1 w hw))
    have h1 := hcomp.unique hid
    rwa [hP.2.2, one_mul] at h1
  have hc_not_img : c ∉ f '' Metric.ball 0 1 := by
    rintro ⟨w, hw, rfl⟩
    have hf_at : HasDerivAt f (deriv f w) w :=
      (hinv.2.1.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
    have hcomp : HasDerivAt (fun u => P.eval (f u)) (P.derivative.eval (f w) * deriv f w) w := by
      simpa [Function.comp_def] using (P.hasDerivAt (f w)).comp w hf_at
    have hid : HasDerivAt (fun u => P.eval (f u)) 1 w :=
      (hasDerivAt_id w).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) (fun u hu => hinv.2.2.2.1 u hu))
    have h1 := hcomp.unique hid
    rw [hc, zero_mul] at h1
    exact zero_ne_one h1
  exact koebe_quarter hinv.2.1 hf_inj hinv.2.2.1 hf'0 hc_not_img

end DualSmale.Proofs
end
