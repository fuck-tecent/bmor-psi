import Mathlib
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.ExtDirich
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.RiemannMap

/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/MixedGrunsky.lean.
This adaptation selects dependencies, reorganizes declarations and supports version 4.36.
-/

noncomputable section

namespace DualSmale.Proofs
open DualSmale Polynomial Filter Set MeasureTheory
open scoped Topology BigOperators Classical

set_option maxHeartbeats 1500000 in
lemma exterior_dirichlet_le_boundary_integral
    {φ : ℂ → ℂ} {ξ : ℂ} (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_inj : InjOn φ (Metric.ball 0 1)) (hφ0 : φ 0 = ξ)
    {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F ({ξ}ᶜ))
    (hF_decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ W : ℂ, 1 ≤ ‖W - ξ‖ →
      ‖F W‖ ≤ C / ‖W - ξ‖ ∧ ‖deriv F W‖ ≤ C / ‖W - ξ‖ ^ 2)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {V : Set ℂ} (_hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hV_disj : Disjoint V (φ '' Metric.closedBall 0 t)) :
    ∫ W in V, ‖deriv F W‖ ^ 2 ≤
      (-(1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          star (F (φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) *
          deriv (fun ζ => F (φ ζ)) ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).re := by
  set s : ℝ := (t + 1) / 2
  have hts : t < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  set t₁ : ℝ := t + (s - t) / 3
  set t₂ : ℝ := t + 2 * (s - t) / 3
  have ht_t₁ : t < t₁ := by dsimp [t₁]; linarith
  have ht₁_t₂ : t₁ < t₂ := by dsimp [t₁, t₂]; linarith
  have ht₂_s : t₂ < s := by dsimp [t₂]; linarith
  -- Open collar `Collar := φ '' {t/2 < ‖ζ‖ < s}` and holomorphic inverse `φinv` on `φ '' ball 0 1`
  have hφ_open : IsOpen (φ '' Metric.ball 0 1) := by
    have hnot_const : ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c := by
      rintro ⟨c, hc⟩
      have h1 : φ 0 = φ (1 / 2) := (hc 0 (Metric.mem_ball_self zero_lt_one)).trans
        (hc (1 / 2) (by rw [Metric.mem_ball, dist_zero_right]; norm_num)).symm
      have := hφ_inj (Metric.mem_ball_self zero_lt_one)
        (by rw [Metric.mem_ball, dist_zero_right]; norm_num) h1
      norm_num at this
    exact ((hφ_diff.analyticOnNhd Metric.isOpen_ball).is_constant_or_isOpen
      (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left hnot_const
      (Metric.ball 0 1) subset_rfl Metric.isOpen_ball
  have hbij : BijOn φ (Metric.ball 0 1) (φ '' Metric.ball 0 1) :=
    ⟨mapsTo_image φ _, hφ_inj, subset_rfl⟩
  have hinv_props := differentiableOn_invFunOn_of_bijOn Metric.isOpen_ball hφ_open hφ_diff hbij
  set φinv : ℂ → ℂ := Function.invFunOn φ (Metric.ball 0 1)
  have hφinv_diff : DifferentiableOn ℂ φinv (φ '' Metric.ball 0 1) := hinv_props.1
  have hφinv_left : ∀ z ∈ Metric.ball (0 : ℂ) 1, φinv (φ z) = z := hinv_props.2.1
  have hφinv_right : ∀ w ∈ φ '' Metric.ball (0 : ℂ) 1, φ (φinv w) = w := hinv_props.2.2.1
  have hφinv_mem : ∀ w ∈ φ '' Metric.ball (0 : ℂ) 1, φinv w ∈ Metric.ball (0 : ℂ) 1 := hinv_props.2.2.2
  -- Cutoff `η(W) = quinticCutoff t₁ t₂ ‖φinv W‖` on `φ '' ball 0 s`, `0` outside
  let η : ℂ → ℝ := fun W =>
    if W ∈ φ '' Metric.ball (0 : ℂ) s then quinticCutoff t₁ t₂ ‖φinv W‖ else 0
  -- Choose `R` large enough so `V` and `φ '' closedBall 0 s` lie inside `(-R, R) × (-R, R)`
  obtain ⟨MV, hMV⟩ := hV_bdd.subset_closedBall (0 : ℂ)
  have hK_comp : IsCompact (φ '' Metric.closedBall 0 s) :=
    (isCompact_closedBall (0 : ℂ) s).image_of_continuousOn
      (hφ_diff.continuousOn.mono (Metric.closedBall_subset_ball hs1))
  obtain ⟨MK, hMK⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨CF, hCF_nn, hCF⟩ := hF_decay
  -- It suffices to prove the bound up to `O(1/R)` for every sufficiently large `R`
  suffices hR_lim : ∀ R : ℝ, max (max (max MV MK) (‖ξ‖ + 2)) 2 < R →
      ∫ W in V, ‖deriv F W‖ ^ 2 ≤
        (-(1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            star (F (φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) *
            deriv (fun ζ => F (φ ζ)) ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).re +
        8 * CF ^ 2 * R / (R - ‖ξ‖) ^ 3 by
    by_contra hlt
    push Not at hlt
    set δ : ℝ := (∫ W in V, ‖deriv F W‖ ^ 2) -
      (-(1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          star (F (φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) *
          deriv (fun ζ => F (φ ζ)) ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).re
    have hδ : 0 < δ := sub_pos.mpr hlt
    set R₀ : ℝ := max (max (max (max MV MK) (‖ξ‖ + 2)) 2)
      (max (2 * ‖ξ‖ + 1) (64 * (CF ^ 2 + 1) / δ + 1))
    have hR0_gt : max (max (max MV MK) (‖ξ‖ + 2)) 2 < R₀ + 1 := by
      linarith [le_max_left (max (max (max MV MK) (‖ξ‖ + 2)) 2)
        (max (2 * ‖ξ‖ + 1) (64 * (CF ^ 2 + 1) / δ + 1))]
    have h1 := hR_lim (R₀ + 1) hR0_gt
    have hR0_2 : (2 : ℝ) ≤ R₀ := le_trans (le_max_right _ _) (le_max_left _ _)
    have hR_ge : 2 * ‖ξ‖ ≤ R₀ + 1 := by
      have h2ξ : 2 * ‖ξ‖ + 1 ≤ R₀ := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have hR_pos : 0 < R₀ + 1 := by linarith
    have hR_sub : (R₀ + 1) / 2 ≤ (R₀ + 1) - ‖ξ‖ := by linarith
    have hR_big : 64 * (CF ^ 2 + 1) / δ < R₀ + 1 := by
      have h64 : 64 * (CF ^ 2 + 1) / δ + 1 ≤ R₀ := le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have hsmall : 8 * CF ^ 2 * (R₀ + 1) / ((R₀ + 1) - ‖ξ‖) ^ 3 < δ := by
      have hden_ge : ((R₀ + 1) / 2) ^ 3 ≤ ((R₀ + 1) - ‖ξ‖) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hR_sub 3
      have hstep1 : 8 * CF ^ 2 * (R₀ + 1) / ((R₀ + 1) - ‖ξ‖) ^ 3 ≤
          8 * CF ^ 2 * (R₀ + 1) / ((R₀ + 1) / 2) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      have hstep2 : 8 * CF ^ 2 * (R₀ + 1) / ((R₀ + 1) / 2) ^ 3 =
          64 * CF ^ 2 / (R₀ + 1) ^ 2 := by
        field_simp [ne_of_gt hR_pos]
        ring
      have hstep3 : 64 * CF ^ 2 / (R₀ + 1) ^ 2 ≤ 64 * (CF ^ 2 + 1) / (R₀ + 1) := by
        have hR1 : 1 ≤ R₀ + 1 := by linarith
        rw [div_le_div_iff₀ (sq_pos_of_pos hR_pos) hR_pos]
        nlinarith [sq_nonneg CF, hR_pos, mul_le_mul_of_nonneg_left hR1 (by positivity : 0 ≤ 64 * CF ^ 2)]
      have hstep4 : 64 * (CF ^ 2 + 1) / (R₀ + 1) < δ := by
        rw [div_lt_iff₀ hR_pos]
        have := (div_lt_iff₀ hδ).mp hR_big
        linarith
      linarith
    dsimp [δ] at hsmall
    simp only [Complex.star_def] at h1 hsmall
    linarith
  -- Prove the bound for fixed large `R`
  intro R hR_big
  have hR_pos : 0 < R := by
    have := le_max_right (max (max MV MK) (‖ξ‖ + 2)) 2
    linarith
  have hR_ξ : ‖ξ‖ + 2 < R :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hR_big
  have hR_MV : MV < R :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hR_big
  have hR_MK : MK < R :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hR_big
  set Q : Set ℂ := Set.Icc (-R) R ×ℂ Set.Icc (-R) R
  set K_t : Set ℂ := φ '' Metric.closedBall 0 t
  set D : Set ℂ := Q \ K_t
  have hV_sub_D : V ⊆ D := by
    intro W hW
    refine ⟨?_, Set.disjoint_left.mp hV_disj hW⟩
    have hnorm : ‖W‖ ≤ MV := by simpa [Metric.mem_closedBall, dist_zero_right] using hMV hW
    have hre : |W.re| ≤ R := le_trans (Complex.abs_re_le_norm W) (le_trans hnorm (le_of_lt hR_MV))
    have him : |W.im| ≤ R := le_trans (Complex.abs_im_le_norm W) (le_trans hnorm (le_of_lt hR_MV))
    exact ⟨abs_le.mp hre, abs_le.mp him⟩
  have hK_t_sub_intQ : K_t ⊆ Set.Ioo (-R) R ×ℂ Set.Ioo (-R) R := by
    rintro _ ⟨ζ, hζ, rfl⟩
    have hnorm : ‖φ ζ‖ ≤ MK := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hMK ⟨ζ, Metric.closedBall_subset_closedBall (le_of_lt hts) hζ, rfl⟩
    have hre : |(φ ζ).re| < R := lt_of_le_of_lt (le_trans (Complex.abs_re_le_norm _) hnorm) hR_MK
    have him : |(φ ζ).im| < R := lt_of_le_of_lt (le_trans (Complex.abs_im_le_norm _) hnorm) hR_MK
    exact ⟨abs_lt.mp hre, abs_lt.mp him⟩
  have hφs_sub_intQ : φ '' Metric.closedBall 0 s ⊆ Set.Ioo (-R) R ×ℂ Set.Ioo (-R) R := by
    rintro _ ⟨ζ, hζ, rfl⟩
    have hnorm : ‖φ ζ‖ ≤ MK := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hMK ⟨ζ, hζ, rfl⟩
    have hre : |(φ ζ).re| < R := lt_of_le_of_lt (le_trans (Complex.abs_re_le_norm _) hnorm) hR_MK
    have him : |(φ ζ).im| < R := lt_of_le_of_lt (le_trans (Complex.abs_im_le_norm _) hnorm) hR_MK
    exact ⟨abs_lt.mp hre, abs_lt.mp him⟩
  -- `A(W) = star(F W) * deriv F W` on `ℂ \ {ξ}`, decomposed as `A₁ = η * A` and `A₂ = (1 - η) * A`
  let A : ℂ → ℂ := fun W => star (F W) * deriv F W
  let A₁ : ℂ → ℂ := fun W => (η W : ℂ) * A W
  let A₂ : ℂ → ℂ := fun W => if W ∈ φ '' Metric.ball (0 : ℂ) t₁ then 0 else ((1 - η W : ℝ) : ℂ) * A W
  -- Step A: `∫_V ‖F'‖² ≤ ∫_D ‖F'‖²`
  have hD_meas : MeasurableSet D :=
    (isClosed_Icc.reProdIm isClosed_Icc).measurableSet.diff
      ((isCompact_closedBall (0 : ℂ) t).image_of_continuousOn
        (hφ_diff.continuousOn.mono (Metric.closedBall_subset_ball ht1))).isClosed.measurableSet
  have hF_an : AnalyticOnNhd ℂ F ({ξ}ᶜ) := hF_diff.analyticOnNhd isClosed_singleton.isOpen_compl
  have hF'_cont_D : ContinuousOn (fun W => ‖deriv F W‖ ^ 2) (closure D) := by
    have hξ_notin : ξ ∉ closure D := by
      have hopen_t : IsOpen (φ '' Metric.ball 0 t) := by
        have hnot_const : ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c := by
          rintro ⟨c, hc⟩
          have h1 := (hc 0 (Metric.mem_ball_self zero_lt_one)).trans
            (hc (1 / 2) (by rw [Metric.mem_ball, dist_zero_right]; norm_num)).symm
          have := hφ_inj (Metric.mem_ball_self zero_lt_one)
            (by rw [Metric.mem_ball, dist_zero_right]; norm_num) h1
          norm_num at this
        exact ((hφ_diff.analyticOnNhd Metric.isOpen_ball).is_constant_or_isOpen
          (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left hnot_const
          (Metric.ball 0 t) (Metric.ball_subset_ball (le_of_lt ht1)) Metric.isOpen_ball
      have hξ_in : ξ ∈ φ '' Metric.ball 0 t := ⟨0, Metric.mem_ball_self ht0, hφ0⟩
      intro hcl
      rcases mem_closure_iff_nhds.mp hcl (φ '' Metric.ball 0 t) (hopen_t.mem_nhds hξ_in) with ⟨w, hw1, hw2⟩
      exact hw2.2 (Set.image_mono Metric.ball_subset_closedBall hw1)
    have hsub_compl : closure D ⊆ {ξ}ᶜ := fun w hw h0 => hξ_notin (by rwa [← h0])
    exact ((hF_an.deriv.continuousOn.mono hsub_compl).norm.pow 2)
  have hint_D : IntegrableOn (fun W => ‖deriv F W‖ ^ 2) D volume :=
    (hF'_cont_D.integrableOn_compact
      ((isCompact_Icc.reProdIm isCompact_Icc).of_isClosed_subset
        isClosed_closure (closure_minimal Set.sdiff_subset (isClosed_Icc.reProdIm isClosed_Icc)))).mono_set
      subset_closure
  have hV_le_D : ∫ W in V, ‖deriv F W‖ ^ 2 ≤ ∫ W in D, ‖deriv F W‖ ^ 2 :=
    MeasureTheory.setIntegral_mono_set hint_D
      (Filter.Eventually.of_forall (fun W => sq_nonneg _))
      (Filter.Eventually.of_forall hV_sub_D)
  -- Step B: Compute `2 * ∫_D ‖F'‖²` by splitting `D(A) = D(A₁) + D(A₂)`!
  -- Define local derivatives of `η` on `ℂ \ K_t`
  have hη_fderiv : ∀ W ∈ ({ξ}ᶜ : Set ℂ), W ∉ φ '' Metric.closedBall 0 (t / 2) →
      ∃ (ηx ηy : ℝ),
        HasFDerivAt η (ηx • Complex.reCLM + ηy • Complex.imCLM) W ∧
        (W ∈ φ '' Metric.ball 0 t₁ → ηx = 0 ∧ ηy = 0) ∧
        (W ∉ φ '' Metric.closedBall 0 t₂ → ηx = 0 ∧ ηy = 0) := by
    intro W hWξ hW_out
    by_cases hW_in : W ∈ φ '' Metric.ball 0 s
    · have hφinv_ne : φinv W ≠ 0 := by
        intro h0
        have hWξ' : W = ξ := by rw [← hφinv_right W (Set.image_mono (Metric.ball_subset_ball (le_of_lt hs1)) hW_in), h0, hφ0]
        exact hWξ hWξ'
      have hopen_s : IsOpen (φ '' Metric.ball 0 s) := by
        have hnot_const : ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c := by
          rintro ⟨c, hc⟩
          have h1 := (hc 0 (Metric.mem_ball_self zero_lt_one)).trans
            (hc (1 / 2) (by rw [Metric.mem_ball, dist_zero_right]; norm_num)).symm
          have := hφ_inj (Metric.mem_ball_self zero_lt_one)
            (by rw [Metric.mem_ball, dist_zero_right]; norm_num) h1
          norm_num at this
        exact ((hφ_diff.analyticOnNhd Metric.isOpen_ball).is_constant_or_isOpen
          (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left hnot_const
          (Metric.ball 0 s) (Metric.ball_subset_ball (le_of_lt hs1)) Metric.isOpen_ball
      have hφinv_at : HasFDerivAt φinv ((deriv φinv W) • (1 : ℂ →L[ℝ] ℂ)) W :=
        (hφinv_diff.differentiableAt (hφ_open.mem_nhds
          (Set.image_mono (Metric.ball_subset_ball (le_of_lt hs1)) hW_in))).hasDerivAt.complexToReal_fderiv
      have hnorm_at : HasFDerivAt (fun z : ℂ => ‖z‖)
          (((φinv W).re / ‖φinv W‖) • Complex.reCLM + ((φinv W).im / ‖φinv W‖) • Complex.imCLM) (φinv W) :=
        hasFDerivAt_complex_norm (φinv W) hφinv_ne
      have hcomp := ((quinticCutoff_hasDerivAt ht₁_t₂ ‖φinv W‖).comp_hasFDerivAt W
        (hnorm_at.comp W hφinv_at))
      have hev : η =ᶠ[𝓝 W] fun w => quinticCutoff t₁ t₂ ‖φinv w‖ :=
        Filter.eventually_of_mem (hopen_s.mem_nhds hW_in) (fun w hw => by dsimp [η]; rw [ite_eq_left hw])
      have hη_at := hcomp.congr_of_eventuallyEq hev
      set L := (quinticCutoffDeriv t₁ t₂ ‖φinv W‖) •
        ((((φinv W).re / ‖φinv W‖) • Complex.reCLM + ((φinv W).im / ‖φinv W‖) • Complex.imCLM).comp
          ((deriv φinv W) • (1 : ℂ →L[ℝ] ℂ)))
      refine ⟨L 1, L Complex.I, ?_, ?_, ?_⟩
      · refine hη_at.congr_fderiv ?_
        ext v
        have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
          apply Complex.ext <;> simp
        have hLv : L v = L (v.re • (1 : ℂ) + v.im • Complex.I) := congr_arg L hv
        rw [hLv, map_add, map_smul, map_smul]
        simp only [add_apply, smul_apply,
          Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
        ring
      · intro hWt₁
        rcases hWt₁ with ⟨ζ, hζ, rfl⟩
        have hζ1 : ζ ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (le_of_lt (lt_trans ht₁_t₂ (lt_trans ht₂_s hs1))) hζ
        have hle : ‖φinv (φ ζ)‖ ≤ t₁ := by
          rw [hφinv_left ζ hζ1]; exact le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hζ)
        have h0 : quinticCutoffDeriv t₁ t₂ ‖φinv (φ ζ)‖ = 0 := by simp [quinticCutoffDeriv, hle]
        simp [L, h0]
      · intro hWnot
        have hgt : t₂ < ‖φinv W‖ := by
          by_contra hle
          push Not at hle
          exact hWnot ⟨φinv W, by simpa [Metric.mem_closedBall, dist_zero_right] using hle,
            hφinv_right W (Set.image_mono (Metric.ball_subset_ball (le_of_lt hs1)) hW_in)⟩
        have h0 : quinticCutoffDeriv t₁ t₂ ‖φinv W‖ = 0 := by
          simp [quinticCutoffDeriv, not_le.mpr (lt_trans ht₁_t₂ hgt), le_of_lt hgt]
        simp [L, h0]
    · have hclosed_t₂ : IsClosed (φ '' Metric.closedBall 0 t₂) :=
        ((isCompact_closedBall (0 : ℂ) t₂).image_of_continuousOn
          (hφ_diff.continuousOn.mono (Metric.closedBall_subset_ball (lt_trans ht₂_s hs1)))).isClosed
      have hW_notin_t₂ : W ∉ φ '' Metric.closedBall 0 t₂ := fun hmem =>
        hW_in (Set.image_mono (Metric.closedBall_subset_ball ht₂_s) hmem)
      have hev : η =ᶠ[𝓝 W] fun _ => 0 := by
        refine Filter.eventually_of_mem (hclosed_t₂.isOpen_compl.mem_nhds hW_notin_t₂) (fun w hw => ?_)
        dsimp [η]
        split_ifs with hws
        · have hgt : t₂ < ‖φinv w‖ := by
            by_contra hle
            push Not at hle
            exact hw ⟨φinv w, by simpa [Metric.mem_closedBall, dist_zero_right] using hle,
              hφinv_right w (Set.image_mono (Metric.ball_subset_ball (le_of_lt hs1)) hws)⟩
          simp [quinticCutoff, not_le.mpr (lt_trans ht₁_t₂ hgt), le_of_lt hgt]
        · rfl
      refine ⟨0, 0, ?_, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
      simpa using (hasFDerivAt_const (0 : ℝ) W).congr_of_eventuallyEq hev
  -- Exact local derivatives of `A`, `A₁`, `A₂`
  let ηx : ℂ → ℝ := fun W => (fderiv ℝ η W) 1
  let ηy : ℂ → ℝ := fun W => (fderiv ℝ η W) Complex.I
  let Ax : ℂ → ℂ := fun W => star (deriv F W) * deriv F W + star (F W) * deriv (deriv F) W
  let Ay : ℂ → ℂ := fun W => -Complex.I * (star (deriv F W) * deriv F W) +
    Complex.I * (star (F W) * deriv (deriv F) W)
  have hA_div : ∀ W : ℂ, Ax W + Complex.I * Ay W = (((2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ) := fun W => by
    have hnorm : star (deriv F W) * deriv F W = ((‖deriv F W‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm]
      have h1 := Complex.mul_conj (deriv F W)
      rw [Complex.normSq_eq_norm_sq] at h1
      exact h1
    have h1 : Ax W + Complex.I * Ay W = 2 * (star (deriv F W) * deriv F W) := by
      dsimp [Ax, Ay]; ring_nf; simp [Complex.I_sq]; ring
    rw [h1, hnorm, Complex.ofReal_mul, Complex.ofReal_ofNat]
  let A₂x : ℂ → ℂ := fun W => if W ∈ φ '' Metric.ball (0 : ℂ) t₁ then 0 else
    ((-(ηx W) : ℝ) : ℂ) * A W + ((1 - η W : ℝ) : ℂ) * Ax W
  let A₂y : ℂ → ℂ := fun W => if W ∈ φ '' Metric.ball (0 : ℂ) t₁ then 0 else
    ((-(ηy W) : ℝ) : ℂ) * A W + ((1 - η W : ℝ) : ℂ) * Ay W
  let B : ℂ → ℂ := fun ζ => ((quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) *
    (star (F (φ ζ)) * deriv (fun u => F (φ u)) ζ)
  -- Check `A₁` divergence pulled back to `ζ`-annulus `{t < ‖ζ‖ < s}` equals `B_x + I * B_y`!
  let Bx : ℂ → ℂ := fun ζ =>
    (((quinticCutoffDeriv t₁ t₂ ‖ζ‖ * (ζ.re / ‖ζ‖) : ℝ)) : ℂ) *
      (star (F (φ ζ)) * deriv (fun u => F (φ u)) ζ) +
    ((quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) *
      (star (deriv (fun u => F (φ u)) ζ) * deriv (fun u => F (φ u)) ζ +
        star (F (φ ζ)) * deriv (deriv (fun u => F (φ u))) ζ)
  let By : ℂ → ℂ := fun ζ =>
    (((quinticCutoffDeriv t₁ t₂ ‖ζ‖ * (ζ.im / ‖ζ‖) : ℝ)) : ℂ) *
      (star (F (φ ζ)) * deriv (fun u => F (φ u)) ζ) +
    ((quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) *
      (-Complex.I * (star (deriv (fun u => F (φ u)) ζ) * deriv (fun u => F (φ u)) ζ) +
        Complex.I * (star (F (φ ζ)) * deriv (deriv (fun u => F (φ u))) ζ))
  -- Apply `green_rectangle_div` to `A₂` on `Q`
  have hA₂_green :
      (ContinuousOn A₂x Q ∧ ContinuousOn A₂y Q) ∧
      ∫ W in Q, (A₂x W + Complex.I * A₂y W) =
        (∫ y in (-R)..R, (A ((R : ℂ) + (y : ℂ) * Complex.I) - A ((-R : ℂ) + (y : ℂ) * Complex.I))) +
        Complex.I * (∫ x in (-R)..R,
          (A ((x : ℂ) + (R : ℂ) * Complex.I) - A ((x : ℂ) + (-R : ℂ) * Complex.I))) := by
    have hA₂_bdry : ∀ W : ℂ, (W.re = R ∨ W.re = -R ∨ W.im = R ∨ W.im = -R) → A₂ W = A W := by
      intro W hbd
      have hW_notin_s : W ∉ φ '' Metric.ball (0 : ℂ) s := by
        intro hmem
        have hintQ := hφs_sub_intQ (Set.image_mono Metric.ball_subset_closedBall hmem)
        rcases hbd with h | h | h | h <;> linarith [hintQ.1.1, hintQ.1.2, hintQ.2.1, hintQ.2.2]
      have hW_notin_t₁ : W ∉ φ '' Metric.ball (0 : ℂ) t₁ := fun hmem =>
        hW_notin_s (Set.image_mono (Metric.ball_subset_ball (le_of_lt (lt_trans ht₁_t₂ ht₂_s))) hmem)
      have hη0 : η W = 0 := by dsimp [η]; rw [ite_eq_right hW_notin_s]
      dsimp [A₂]
      rw [ite_eq_right hW_notin_t₁, hη0, sub_zero, Complex.ofReal_one, one_mul]
    have hA₂_fderiv : ∀ W ∈ Q,
        HasFDerivAt A₂ (Complex.reCLM.smulRight (A₂x W) + Complex.imCLM.smulRight (A₂y W)) W := by
      intro W _
      by_cases hWt₁ : W ∈ φ '' Metric.ball (0 : ℂ) t₁
      · have hopen_t₁ : IsOpen (φ '' Metric.ball 0 t₁) := by
          have hnot_const : ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c := by
            rintro ⟨c, hc⟩
            have h1 := (hc 0 (Metric.mem_ball_self zero_lt_one)).trans
              (hc (1 / 2) (by rw [Metric.mem_ball, dist_zero_right]; norm_num)).symm
            have := hφ_inj (Metric.mem_ball_self zero_lt_one)
              (by rw [Metric.mem_ball, dist_zero_right]; norm_num) h1
            norm_num at this
          exact ((hφ_diff.analyticOnNhd Metric.isOpen_ball).is_constant_or_isOpen
            (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left hnot_const
            (Metric.ball 0 t₁) (Metric.ball_subset_ball (le_of_lt (lt_trans ht₁_t₂ (lt_trans ht₂_s hs1))))
            Metric.isOpen_ball
        have hev : A₂ =ᶠ[𝓝 W] fun _ => 0 :=
          Filter.eventually_of_mem (hopen_t₁.mem_nhds hWt₁) (fun w hw => by dsimp [A₂]; rw [ite_eq_left hw])
        have hx0 : A₂x W = 0 := by dsimp [A₂x]; rw [ite_eq_left hWt₁]
        have hy0 : A₂y W = 0 := by dsimp [A₂y]; rw [ite_eq_left hWt₁]
        rw [hx0, hy0]
        simpa using (hasFDerivAt_const (0 : ℂ) W).congr_of_eventuallyEq hev
      · have hW_out_half : W ∉ φ '' Metric.closedBall 0 (t / 2) := fun hmem =>
          hWt₁ (Set.image_mono (Metric.closedBall_subset_ball (by linarith)) hmem)
        have hWξ : W ∈ ({ξ}ᶜ : Set ℂ) := fun h0 =>
          hW_out_half ⟨0, Metric.mem_closedBall_self (by linarith), by rw [hφ0, h0]⟩
        obtain ⟨ex, ey, hη_fd, _, _⟩ := hη_fderiv W hWξ hW_out_half
        have hηx_eq : ηx W = ex := by simp [ηx, hη_fd.fderiv]
        have hηy_eq : ηy W = ey := by simp [ηy, hη_fd.fderiv]
        have h1m_fd : HasFDerivAt (fun w => ((1 - η w : ℝ) : ℂ))
            (Complex.reCLM.smulRight (((-(ηx W) : ℝ) : ℂ)) +
              Complex.imCLM.smulRight (((-(ηy W) : ℝ) : ℂ))) W := by
          have h1 : HasFDerivAt (fun w => ((1 - η w : ℝ) : ℂ)) _ W :=
            Complex.ofRealCLM.hasFDerivAt.comp W (hη_fd.const_sub 1)
          refine h1.congr_fderiv ?_
          ext v
          simp [hηx_eq, hηy_eq, Complex.real_smul]
          ring
        have hF_at : AnalyticAt ℂ F W := hF_an W hWξ
        have hF_fd : HasFDerivAt (fun w => star (F w))
            (Complex.reCLM.smulRight (star (deriv F W)) +
              Complex.imCLM.smulRight (-Complex.I * star (deriv F W))) W := by
          have h1 : HasFDerivAt (fun w => star (F w)) _ W :=
            Complex.conjCLE.hasFDerivAt.comp W hF_at.differentiableAt.hasDerivAt.complexToReal_fderiv
          refine h1.congr_fderiv ?_
          ext v
          simp only [ContinuousLinearMap.comp_apply, smul_apply,
            one_apply_eq_self, add_apply,
            ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply,
            Complex.imCLM_apply, Complex.star_def, smul_eq_mul, Complex.real_smul]
          change (starRingEnd ℂ) (deriv F W * v) =
            (v.re : ℂ) * (starRingEnd ℂ) (deriv F W) + (v.im : ℂ) * (-Complex.I * (starRingEnd ℂ) (deriv F W))
          have hv : v = (v.re : ℂ) + (v.im : ℂ) * Complex.I := (Complex.re_add_im v).symm
          conv_lhs => rw [hv]
          rw [map_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
          ring
        have hF'_fd : HasFDerivAt (deriv F)
            (Complex.reCLM.smulRight (deriv (deriv F) W) +
              Complex.imCLM.smulRight (Complex.I * deriv (deriv F) W)) W := by
          have h1 := hF_at.deriv.differentiableAt.hasDerivAt.complexToReal_fderiv
          refine h1.congr_fderiv ?_
          ext v
          simp only [smul_apply, one_apply_eq_self,
            ContinuousLinearMap.smulRight_apply, add_apply,
            Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, Complex.real_smul]
          have hv : v = (v.re : ℂ) + (v.im : ℂ) * Complex.I := (Complex.re_add_im v).symm
          conv_lhs => rw [hv]
          ring
        have hA_fd : HasFDerivAt A
            (Complex.reCLM.smulRight (Ax W) + Complex.imCLM.smulRight (Ay W)) W := by
          have hmul : HasFDerivAt A _ W := hF_fd.mul hF'_fd
          refine hmul.congr_fderiv ?_
          ext v
          simp [Ax, Ay, Complex.real_smul]
          ring
        have hprod := h1m_fd.mul hA_fd
        have hclosed_t : IsClosed (φ '' Metric.closedBall 0 t) :=
          ((isCompact_closedBall (0 : ℂ) t).image_of_continuousOn
            (hφ_diff.continuousOn.mono (Metric.closedBall_subset_ball ht1))).isClosed
        have hW_notin_t : W ∉ φ '' Metric.closedBall 0 t := fun hmem =>
          hWt₁ (Set.image_mono (Metric.closedBall_subset_ball ht_t₁) hmem)
        have hev : A₂ =ᶠ[𝓝 W] fun w => ((1 - η w : ℝ) : ℂ) * A w := by
          refine Filter.eventually_of_mem (hclosed_t.isOpen_compl.mem_nhds hW_notin_t) (fun w hw => ?_)
          dsimp [A₂]
          split_ifs with hwt₁
          · have hη1 : η w = 1 := by
              have hws : w ∈ φ '' Metric.ball (0 : ℂ) s :=
                Set.image_mono (Metric.ball_subset_ball (le_of_lt (lt_trans ht₁_t₂ ht₂_s))) hwt₁
              rcases hwt₁ with ⟨ζ, hζ, rfl⟩
              dsimp [η]
              rw [ite_eq_left hws, hφinv_left ζ (Metric.ball_subset_ball (le_of_lt (lt_trans ht₁_t₂ (lt_trans ht₂_s hs1))) hζ)]
              simp [quinticCutoff, le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hζ)]
            rw [hη1, sub_self, Complex.ofReal_zero, zero_mul]
          · rfl
        have hfd' := hprod.congr_of_eventuallyEq hev
        convert hfd' using 1
        ext v
        dsimp only [A₂x, A₂y]
        rw [ite_eq_right hWt₁, ite_eq_right hWt₁]
        simp [Complex.real_smul]
        ring
    have hGx_Q : ∀ z ∈ Q, HasDerivAt (fun x : ℝ => A₂ ((x : ℂ) + (z.im : ℂ) * Complex.I)) (A₂x z) z.re := by
      intro z hz
      have hline : HasDerivAt (fun x : ℝ => (x : ℂ) + (z.im : ℂ) * Complex.I) 1 z.re :=
        ((hasDerivAt_id z.re).ofReal_comp).add_const _
      have hfd : HasFDerivAt A₂ (Complex.reCLM.smulRight (A₂x z) + Complex.imCLM.smulRight (A₂y z))
          ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by
        rw [Complex.re_add_im]; exact hA₂_fderiv z hz
      refine (hfd.comp_hasDerivAt z.re hline).congr_deriv ?_
      simp
    have hGy_Q : ∀ z ∈ Q, HasDerivAt (fun y : ℝ => A₂ ((z.re : ℂ) + (y : ℂ) * Complex.I)) (A₂y z) z.im := by
      intro z hz
      have hline : HasDerivAt (fun y : ℝ => (z.re : ℂ) + (y : ℂ) * Complex.I) Complex.I z.im := by
        simpa [one_mul] using (((hasDerivAt_id z.im).ofReal_comp).mul_const Complex.I).const_add (z.re : ℂ)
      have hfd : HasFDerivAt A₂ (Complex.reCLM.smulRight (A₂x z) + Complex.imCLM.smulRight (A₂y z))
          ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by
        rw [Complex.re_add_im]; exact hA₂_fderiv z hz
      refine (hfd.comp_hasDerivAt z.im hline).congr_deriv ?_
      simp
    -- Continuity of `A₂x, A₂y` on `Q`
    have hη_grad_cont : ContinuousOn ηx (Q \ φ '' Metric.ball 0 t) ∧
        ContinuousOn ηy (Q \ φ '' Metric.ball 0 t) ∧
        ContinuousOn η (Q \ φ '' Metric.ball 0 t) := by
      have hopen_s : IsOpen (φ '' Metric.ball 0 s) := by
        have hnot_const : ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c := by
          rintro ⟨c, hc⟩
          have h1 := (hc 0 (Metric.mem_ball_self zero_lt_one)).trans
            (hc (1 / 2) (by rw [Metric.mem_ball, dist_zero_right]; norm_num)).symm
          have := hφ_inj (Metric.mem_ball_self zero_lt_one)
            (by rw [Metric.mem_ball, dist_zero_right]; norm_num) h1
          norm_num at this
        exact ((hφ_diff.analyticOnNhd Metric.isOpen_ball).is_constant_or_isOpen
          (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left hnot_const
          (Metric.ball 0 s) (Metric.ball_subset_ball (le_of_lt hs1)) Metric.isOpen_ball
      have hclosed_t₂ : IsClosed (φ '' Metric.closedBall 0 t₂) :=
        ((isCompact_closedBall (0 : ℂ) t₂).image_of_continuousOn
          (hφ_diff.continuousOn.mono (Metric.closedBall_subset_ball (lt_trans ht₂_s hs1)))).isClosed
      have hcont_at : ∀ W ∈ Q \ φ '' Metric.ball 0 t,
          ContinuousAt ηx W ∧ ContinuousAt ηy W ∧ ContinuousAt η W := by
        intro W hW
        by_cases hWs : W ∈ φ '' Metric.ball 0 s
        · have hW_out : W ∉ φ '' Metric.closedBall 0 (t / 2) := fun hmem =>
            hW.2 (Set.image_mono (Metric.closedBall_subset_ball (by linarith)) hmem)
          have hopen_ann : IsOpen ((φ '' Metric.ball 0 s) \ (φ '' Metric.closedBall 0 (t / 2))) :=
            hopen_s.sdiff ((isCompact_closedBall (0 : ℂ) (t / 2)).image_of_continuousOn
              (hφ_diff.continuousOn.mono (Metric.closedBall_subset_ball (by linarith)))).isClosed
          have hW_ann : W ∈ (φ '' Metric.ball 0 s) \ (φ '' Metric.closedBall 0 (t / 2)) := ⟨hWs, hW_out⟩
          have hφinv_cont_nhds : ContinuousAt (fun w => quinticCutoff t₁ t₂ ‖φinv w‖) W := by
            have h1 := (quinticCutoff_hasDerivAt ht₁_t₂ ‖φinv W‖).continuousAt
            have h2 : ContinuousAt (fun w => ‖φinv w‖) W := (hφinv_diff.differentiableAt (hφ_open.mem_nhds
              (Set.image_mono (Metric.ball_subset_ball (le_of_lt hs1)) hWs))).continuousAt.norm
            exact ContinuousAt.comp (g := quinticCutoff t₁ t₂) (f := fun w => ‖φinv w‖) h1 h2
          have hev_η : η =ᶠ[𝓝 W] fun w => quinticCutoff t₁ t₂ ‖φinv w‖ :=
            Filter.eventually_of_mem (hopen_s.mem_nhds hWs) (fun w hw => by dsimp [η]; rw [ite_eq_left hw])
          have hcont_η : ContinuousAt η W := hφinv_cont_nhds.congr hev_η.symm
          -- Explicit continuous formula for `ηx, ηy` on the open annulus
          have hev_xy : ∀ᶠ w in 𝓝 W,
              ηx w = quinticCutoffDeriv t₁ t₂ ‖φinv w‖ *
                ((φinv w).re * (deriv φinv w).re + (φinv w).im * (deriv φinv w).im) / ‖φinv w‖ ∧
              ηy w = quinticCutoffDeriv t₁ t₂ ‖φinv w‖ *
                ((φinv w).im * (deriv φinv w).re - (φinv w).re * (deriv φinv w).im) / ‖φinv w‖ := by
            refine Filter.eventually_of_mem (hopen_ann.mem_nhds hW_ann) (fun w hw => ?_)
            have hw_ne0 : φinv w ≠ 0 := by
              intro h0
              exact hw.2 ⟨0, Metric.mem_closedBall_self (by linarith), by
                rw [← hφinv_right w (Set.image_mono (Metric.ball_subset_ball (le_of_lt hs1)) hw.1), h0]⟩
            have hφinv_at := (hφinv_diff.differentiableAt (hφ_open.mem_nhds
              (Set.image_mono (Metric.ball_subset_ball (le_of_lt hs1)) hw.1))).hasDerivAt.complexToReal_fderiv
            have hnorm_at : HasFDerivAt (fun z : ℂ => ‖z‖)
                (((φinv w).re / ‖φinv w‖) • Complex.reCLM + ((φinv w).im / ‖φinv w‖) • Complex.imCLM) (φinv w) :=
              hasFDerivAt_complex_norm (φinv w) hw_ne0
            have hev_w : η =ᶠ[𝓝 w] fun u => quinticCutoff t₁ t₂ ‖φinv u‖ :=
              Filter.eventually_of_mem (hopen_s.mem_nhds hw.1) (fun u hu => by dsimp [η]; rw [ite_eq_left hu])
            have hfd := ((quinticCutoff_hasDerivAt ht₁_t₂ ‖φinv w‖).comp_hasFDerivAt w
              (hnorm_at.comp w hφinv_at)).congr_of_eventuallyEq hev_w
            constructor
            · dsimp [ηx]; rw [hfd.fderiv]; simp [smul_eq_mul]; ring
            · dsimp [ηy]; rw [hfd.fderiv]; simp [smul_eq_mul, Complex.mul_re, Complex.mul_im]; ring
          have hφinv_ne : φinv W ≠ 0 := by
            intro h0
            exact hW_out ⟨0, Metric.mem_closedBall_self (by linarith), by
              rw [← hφinv_right W (Set.image_mono (Metric.ball_subset_ball (le_of_lt hs1)) hWs), h0]⟩
          have hφinv_an := (hφinv_diff.analyticOnNhd hφ_open) W
            (Set.image_mono (Metric.ball_subset_ball (le_of_lt hs1)) hWs)
          have hcx : ContinuousAt (fun w => quinticCutoffDeriv t₁ t₂ ‖φinv w‖ *
              ((φinv w).re * (deriv φinv w).re + (φinv w).im * (deriv φinv w).im) / ‖φinv w‖) W := by
            have h1 := (quinticCutoffDeriv_continuous ht₁_t₂).continuousAt.comp hφinv_an.continuousAt.norm
            have h2 := ((Complex.continuous_re.continuousAt.comp hφinv_an.continuousAt).mul
              (Complex.continuous_re.continuousAt.comp hφinv_an.deriv.continuousAt)).add
              ((Complex.continuous_im.continuousAt.comp hφinv_an.continuousAt).mul
                (Complex.continuous_im.continuousAt.comp hφinv_an.deriv.continuousAt))
            exact (h1.mul h2).div hφinv_an.continuousAt.norm (norm_ne_zero_iff.mpr hφinv_ne)
          have hcy : ContinuousAt (fun w => quinticCutoffDeriv t₁ t₂ ‖φinv w‖ *
              ((φinv w).im * (deriv φinv w).re - (φinv w).re * (deriv φinv w).im) / ‖φinv w‖) W := by
            have h1 := (quinticCutoffDeriv_continuous ht₁_t₂).continuousAt.comp hφinv_an.continuousAt.norm
            have h2 := ((Complex.continuous_im.continuousAt.comp hφinv_an.continuousAt).mul
              (Complex.continuous_re.continuousAt.comp hφinv_an.deriv.continuousAt)).sub
              ((Complex.continuous_re.continuousAt.comp hφinv_an.continuousAt).mul
                (Complex.continuous_im.continuousAt.comp hφinv_an.deriv.continuousAt))
            exact (h1.mul h2).div hφinv_an.continuousAt.norm (norm_ne_zero_iff.mpr hφinv_ne)
          exact ⟨hcx.congr (hev_xy.mono (fun _ h => h.1.symm)),
            hcy.congr (hev_xy.mono (fun _ h => h.2.symm)), hcont_η⟩
        · have hW_notin_t₂ : W ∉ φ '' Metric.closedBall 0 t₂ := fun hmem =>
            hWs (Set.image_mono (Metric.closedBall_subset_ball ht₂_s) hmem)
          have hev0 : ∀ᶠ w in 𝓝 W, η w = 0 := by
            refine Filter.eventually_of_mem (hclosed_t₂.isOpen_compl.mem_nhds hW_notin_t₂) (fun w hw => ?_)
            dsimp [η]; split_ifs with hws
            · have hgt : t₂ < ‖φinv w‖ := by
                by_contra hle; push Not at hle
                exact hw ⟨φinv w, by simpa [Metric.mem_closedBall, dist_zero_right] using hle,
                  hφinv_right w (Set.image_mono (Metric.ball_subset_ball (le_of_lt hs1)) hws)⟩
              simp [quinticCutoff, not_le.mpr (lt_trans ht₁_t₂ hgt), le_of_lt hgt]
            · rfl
          have hev_fd : ∀ᶠ w in 𝓝 W, fderiv ℝ η w = 0 := by
            filter_upwards [hev0.eventually_nhds] with w hw
            exact ((hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq hw).fderiv
          exact ⟨(continuousAt_const (y := (0 : ℝ))).congr (hev_fd.mono (fun w hw => by simp [ηx, hw])),
            (continuousAt_const (y := (0 : ℝ))).congr (hev_fd.mono (fun w hw => by simp [ηy, hw])),
            (continuousAt_const (y := (0 : ℝ))).congr (hev0.mono (fun _ h => h.symm))⟩
      exact ⟨fun W hW => (hcont_at W hW).1.continuousWithinAt,
        fun W hW => (hcont_at W hW).2.1.continuousWithinAt,
        fun W hW => (hcont_at W hW).2.2.continuousWithinAt⟩
    have hA₂_cont : ContinuousOn A₂x Q ∧ ContinuousOn A₂y Q := by
      have hopen_t₁ : IsOpen (φ '' Metric.ball 0 t₁) := by
        have hnot_const : ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c := by
          rintro ⟨c, hc⟩
          have h1 := (hc 0 (Metric.mem_ball_self zero_lt_one)).trans
            (hc (1 / 2) (by rw [Metric.mem_ball, dist_zero_right]; norm_num)).symm
          have := hφ_inj (Metric.mem_ball_self zero_lt_one)
            (by rw [Metric.mem_ball, dist_zero_right]; norm_num) h1
          norm_num at this
        exact ((hφ_diff.analyticOnNhd Metric.isOpen_ball).is_constant_or_isOpen
          (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left hnot_const
          (Metric.ball 0 t₁) (Metric.ball_subset_ball (le_of_lt (lt_trans ht₁_t₂ (lt_trans ht₂_s hs1))))
          Metric.isOpen_ball
      have hopen_out : IsOpen (φ '' Metric.closedBall 0 t)ᶜ :=
        ((isCompact_closedBall (0 : ℂ) t).image_of_continuousOn
          (hφ_diff.continuousOn.mono (Metric.closedBall_subset_ball ht1))).isClosed.isOpen_compl
      have hA₂_eq_out : ∀ W ∈ (φ '' Metric.closedBall 0 t)ᶜ,
          A₂x W = ((-(ηx W) : ℝ) : ℂ) * A W + ((1 - η W : ℝ) : ℂ) * Ax W ∧
          A₂y W = ((-(ηy W) : ℝ) : ℂ) * A W + ((1 - η W : ℝ) : ℂ) * Ay W := by
        intro W hW
        by_cases hWt₁ : W ∈ φ '' Metric.ball (0 : ℂ) t₁
        · have hW_out : W ∉ φ '' Metric.closedBall 0 (t / 2) := fun hmem =>
            hW (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith)) hmem)
          have hWξ : W ∈ ({ξ}ᶜ : Set ℂ) := fun h0 =>
            hW ⟨0, Metric.mem_closedBall_self (le_of_lt ht0), by rw [hφ0, h0]⟩
          obtain ⟨ex, ey, hfd, ht₁0, _⟩ := hη_fderiv W hWξ hW_out
          have hηx0 : ηx W = 0 := by simp [ηx, hfd.fderiv, (ht₁0 hWt₁).1]
          have hηy0 : ηy W = 0 := by simp [ηy, hfd.fderiv, (ht₁0 hWt₁).2]
          have hη1 : η W = 1 := by
            rcases hWt₁ with ⟨ζ, hζ, rfl⟩
            have hWs : φ ζ ∈ φ '' Metric.ball (0 : ℂ) s :=
              ⟨ζ, Metric.ball_subset_ball (le_of_lt (lt_trans ht₁_t₂ ht₂_s)) hζ, rfl⟩
            dsimp [η]; rw [ite_eq_left hWs, hφinv_left ζ (Metric.ball_subset_ball (le_of_lt (lt_trans ht₁_t₂ (lt_trans ht₂_s hs1))) hζ)]
            simp [quinticCutoff, le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hζ)]
          dsimp only [A₂x, A₂y]
          rw [ite_eq_left hWt₁, ite_eq_left hWt₁]
          simp [hηx0, hηy0, hη1]
        · dsimp only [A₂x, A₂y]
          rw [ite_eq_right hWt₁, ite_eq_right hWt₁]
          exact ⟨rfl, rfl⟩
      constructor <;> intro W hW
      · by_cases hWt₁ : W ∈ φ '' Metric.ball (0 : ℂ) t₁
        · have hev : A₂x =ᶠ[𝓝 W] fun _ => 0 :=
            Filter.eventually_of_mem (hopen_t₁.mem_nhds hWt₁) (fun w hw => by dsimp [A₂x]; rw [ite_eq_left hw])
          exact (continuousAt_const.congr hev.symm).continuousWithinAt
        · have hW_notin_t : W ∈ (φ '' Metric.closedBall 0 t)ᶜ := fun hmem =>
            hWt₁ (Set.image_mono (Metric.closedBall_subset_ball ht_t₁) hmem)
          have hW_mem : W ∈ Q \ φ '' Metric.ball 0 t :=
            ⟨hW, fun hmem => hW_notin_t (Set.image_mono Metric.ball_subset_closedBall hmem)⟩
          have hWξ : W ∈ ({ξ}ᶜ : Set ℂ) := fun h0 =>
            hW_notin_t ⟨0, Metric.mem_closedBall_self (le_of_lt ht0), by rw [hφ0, h0]⟩
          have hcA : ContinuousWithinAt A (Q \ φ '' Metric.ball 0 t) W :=
            ((Complex.continuous_conj.continuousAt.comp (hF_an W hWξ).continuousAt).mul
              (hF_an W hWξ).deriv.continuousAt).continuousWithinAt
          have hcAx : ContinuousWithinAt Ax (Q \ φ '' Metric.ball 0 t) W :=
            (((Complex.continuous_conj.continuousAt.comp (hF_an W hWξ).deriv.continuousAt).mul
              (hF_an W hWξ).deriv.continuousAt).add
              ((Complex.continuous_conj.continuousAt.comp (hF_an W hWξ).continuousAt).mul
                (hF_an W hWξ).deriv.deriv.continuousAt)).continuousWithinAt
          have hc_rhs : ContinuousWithinAt
              (fun w => ((-(ηx w) : ℝ) : ℂ) * A w + ((1 - η w : ℝ) : ℂ) * Ax w)
              (Q \ φ '' Metric.ball 0 t) W :=
            ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
              (hη_grad_cont.1 W hW_mem).neg).mul hcA).add
              ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
                (continuousWithinAt_const.sub (hη_grad_cont.2.2 W hW_mem))).mul hcAx)
          have hc_Q : ContinuousWithinAt
              (fun w => ((-(ηx w) : ℝ) : ℂ) * A w + ((1 - η w : ℝ) : ℂ) * Ax w) Q W := by
            refine hc_rhs.mono_of_mem_nhdsWithin ?_
            have : Q ∩ (φ '' Metric.closedBall 0 t)ᶜ ⊆ Q \ φ '' Metric.ball 0 t := fun w hw =>
              ⟨hw.1, fun hmem => hw.2 (Set.image_mono Metric.ball_subset_closedBall hmem)⟩
            exact Filter.mem_of_superset (inter_mem_nhdsWithin Q (hopen_out.mem_nhds hW_notin_t)) this
          refine hc_Q.congr_of_eventuallyEq ?_ (hA₂_eq_out W hW_notin_t).1
          exact Filter.eventually_of_mem (nhdsWithin_le_nhds (hopen_out.mem_nhds hW_notin_t))
            (fun w hw => (hA₂_eq_out w hw).1)
      · by_cases hWt₁ : W ∈ φ '' Metric.ball (0 : ℂ) t₁
        · have hev : A₂y =ᶠ[𝓝 W] fun _ => 0 :=
            Filter.eventually_of_mem (hopen_t₁.mem_nhds hWt₁) (fun w hw => by dsimp [A₂y]; rw [ite_eq_left hw])
          exact (continuousAt_const.congr hev.symm).continuousWithinAt
        · have hW_notin_t : W ∈ (φ '' Metric.closedBall 0 t)ᶜ := fun hmem =>
            hWt₁ (Set.image_mono (Metric.closedBall_subset_ball ht_t₁) hmem)
          have hW_mem : W ∈ Q \ φ '' Metric.ball 0 t :=
            ⟨hW, fun hmem => hW_notin_t (Set.image_mono Metric.ball_subset_closedBall hmem)⟩
          have hWξ : W ∈ ({ξ}ᶜ : Set ℂ) := fun h0 =>
            hW_notin_t ⟨0, Metric.mem_closedBall_self (le_of_lt ht0), by rw [hφ0, h0]⟩
          have hcA : ContinuousWithinAt A (Q \ φ '' Metric.ball 0 t) W :=
            ((Complex.continuous_conj.continuousAt.comp (hF_an W hWξ).continuousAt).mul
              (hF_an W hWξ).deriv.continuousAt).continuousWithinAt
          have hcAy : ContinuousWithinAt Ay (Q \ φ '' Metric.ball 0 t) W :=
            ((continuousAt_const.mul ((Complex.continuous_conj.continuousAt.comp (hF_an W hWξ).deriv.continuousAt).mul
              (hF_an W hWξ).deriv.continuousAt)).add
              (continuousAt_const.mul ((Complex.continuous_conj.continuousAt.comp (hF_an W hWξ).continuousAt).mul
                (hF_an W hWξ).deriv.deriv.continuousAt))).continuousWithinAt
          have hc_rhs : ContinuousWithinAt
              (fun w => ((-(ηy w) : ℝ) : ℂ) * A w + ((1 - η w : ℝ) : ℂ) * Ay w)
              (Q \ φ '' Metric.ball 0 t) W :=
            ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
              (hη_grad_cont.2.1 W hW_mem).neg).mul hcA).add
              ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
                (continuousWithinAt_const.sub (hη_grad_cont.2.2 W hW_mem))).mul hcAy)
          have hc_Q : ContinuousWithinAt
              (fun w => ((-(ηy w) : ℝ) : ℂ) * A w + ((1 - η w : ℝ) : ℂ) * Ay w) Q W := by
            refine hc_rhs.mono_of_mem_nhdsWithin ?_
            have : Q ∩ (φ '' Metric.closedBall 0 t)ᶜ ⊆ Q \ φ '' Metric.ball 0 t := fun w hw =>
              ⟨hw.1, fun hmem => hw.2 (Set.image_mono Metric.ball_subset_closedBall hmem)⟩
            exact Filter.mem_of_superset (inter_mem_nhdsWithin Q (hopen_out.mem_nhds hW_notin_t)) this
          refine hc_Q.congr_of_eventuallyEq ?_ (hA₂_eq_out W hW_notin_t).2
          exact Filter.eventually_of_mem (nhdsWithin_le_nhds (hopen_out.mem_nhds hW_notin_t))
            (fun w hw => (hA₂_eq_out w hw).2)
    refine ⟨hA₂_cont, ?_⟩
    have hgr := green_rectangle_div hR_pos hGx_Q hGy_Q hA₂_cont.1 hA₂_cont.2
    rw [hgr]
    congr 1
    · refine intervalIntegral.integral_congr (fun y _ => ?_)
      rw [hA₂_bdry ((R : ℂ) + (y : ℂ) * Complex.I) (Or.inl (by simp)),
        hA₂_bdry ((-R : ℂ) + (y : ℂ) * Complex.I) (Or.inr (Or.inl (by simp)))]
    · congr 1
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      rw [hA₂_bdry ((x : ℂ) + (R : ℂ) * Complex.I) (Or.inr (Or.inr (Or.inl (by simp)))),
        hA₂_bdry ((x : ℂ) + (-R : ℂ) * Complex.I) (Or.inr (Or.inr (Or.inr (by simp))))]
  -- Apply `green_annulus_polar` to `B` on `{t < ‖ζ‖ < s}`
  have hB_green :
      ∫ ζ in {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < s}, (Bx ζ + Complex.I * By ζ) =
        -∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            star (F (φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) *
            deriv (fun u => F (φ u)) ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
    exterior_dirichlet_annulus_green hφ_diff hφ_inj hφ0 hF_an ht0 hts hs1 ht_t₁ ht₁_t₂ ht₂_s
  -- Step C: Relate `∫_D 2 ‖F'‖²` to `∫_Q (A₂x + I * A₂y) + ∫_{t < ‖ζ‖ < s} (Bx + I * By)`!
  set Ann : Set ℂ := {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < s}
  have hAnn_open : IsOpen Ann :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hφ_Ann_sub_D : φ '' Ann ⊆ D := by
    rintro _ ⟨ζ, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · have := hφs_sub_intQ ⟨ζ, by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_lt h2, rfl⟩
      exact ⟨Set.Ioo_subset_Icc_self this.1, Set.Ioo_subset_Icc_self this.2⟩
    · rintro ⟨ζ', hζ', heq⟩
      have h1' : ζ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right]; exact lt_trans h2 hs1
      have h2' : ζ' ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball ht1 hζ'
      have := hφ_inj h1' h2' heq.symm
      rw [this] at h1
      have hle : ‖ζ'‖ ≤ t := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ'
      linarith
  -- Key pointwise identity on `φ '' Ann`: `(A₁x + I A₁y)(φ ζ) * ‖φ' ζ‖² = Bx ζ + I By ζ`
  -- and on `D`: `(2 ‖F' W‖²) = (A₂x W + I A₂y W) + indicator (φ '' Ann) (A₁x + I A₁y) W`!
  have hdiv_sum :
      ∫ W in D, (((2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ) =
        (∫ W in Q, (A₂x W + Complex.I * A₂y W)) +
        (∫ ζ in Ann, (Bx ζ + Complex.I * By ζ)) := by
    -- First, `A₂x + I A₂y = 0` on `K_t ⊂ φ '' ball 0 t₁`, so `∫_Q (A₂x + I A₂y) = ∫_D (A₂x + I A₂y)`
    have hQ_eq_D : ∫ W in Q, (A₂x W + Complex.I * A₂y W) = ∫ W in D, (A₂x W + Complex.I * A₂y W) := by
      have hK_meas : MeasurableSet K_t :=
        ((isCompact_closedBall (0 : ℂ) t).image_of_continuousOn
          (hφ_diff.continuousOn.mono (Metric.closedBall_subset_ball ht1))).isClosed.measurableSet
      have hzero_K : ∀ W ∈ K_t, A₂x W + Complex.I * A₂y W = 0 := by
        intro W hW
        have hWt₁ : W ∈ φ '' Metric.ball (0 : ℂ) t₁ :=
          Set.image_mono (Metric.closedBall_subset_ball ht_t₁) hW
        dsimp only [A₂x, A₂y]
        rw [ite_eq_left hWt₁, ite_eq_left hWt₁]
        simp
      have hsplit : Q = D ∪ K_t := by
        ext W; constructor
        · intro hW; by_cases h : W ∈ K_t <;> [exact Or.inr h; exact Or.inl ⟨hW, h⟩]
        · rintro (⟨hW, _⟩ | hW)
          · exact hW
          · have := hK_t_sub_intQ hW
            exact ⟨Set.Ioo_subset_Icc_self this.1, Set.Ioo_subset_Icc_self this.2⟩
      have hdisj_DK : Disjoint D K_t := Set.disjoint_sdiff_left
      have hA₂_int_Q : IntegrableOn (fun W => A₂x W + Complex.I * A₂y W) Q volume :=
        (hA₂_green.1.1.add (continuousOn_const.mul hA₂_green.1.2)).integrableOn_compact
          (isCompact_Icc.reProdIm isCompact_Icc)
      rw [hsplit, MeasureTheory.setIntegral_union hdisj_DK hK_meas
        (hA₂_int_Q.mono_set (by rw [hsplit]; exact subset_union_left))
        (hA₂_int_Q.mono_set (by rw [hsplit]; exact subset_union_right))]
      have hK_zero : ∫ W in K_t, (A₂x W + Complex.I * A₂y W) = 0 := by
        rw [MeasureTheory.setIntegral_congr_fun hK_meas (fun W hW => hzero_K W hW),
          MeasureTheory.integral_zero]
      rw [hK_zero, add_zero]
    -- Second, pull `∫_{Ann} (Bx + I By)` forward to `φ '' Ann` via `integral_image_holomorphic_complex`
    have hAnn_push :
        ∫ ζ in Ann, (Bx ζ + Complex.I * By ζ) =
          ∫ W in φ '' Ann, ((((2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ) - (A₂x W + Complex.I * A₂y W)) := by
      have hφ_Ann_diff : DifferentiableOn ℂ φ Ann :=
        hφ_diff.mono (fun ζ hζ => by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hζ.2 hs1)
      have hφ_Ann_inj : InjOn φ Ann :=
        hφ_inj.mono (fun ζ hζ => by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hζ.2 hs1)
      rw [integral_image_holomorphic_complex hAnn_open hφ_Ann_diff hφ_Ann_inj]
      refine MeasureTheory.setIntegral_congr_fun hAnn_open.measurableSet (fun ζ hζ => ?_)
      have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hζ.2 hs1
      have hζ_pos : 0 < ‖ζ‖ := lt_trans ht0 hζ.1
      have hφζ_ne : φ ζ ≠ ξ := fun h0 => by
        have := hφ_inj hζ_ball (Metric.mem_ball_self zero_lt_one) (h0.trans hφ0.symm)
        rw [this, norm_zero] at hζ_pos; exact lt_irrefl 0 hζ_pos
      have hφ'_ne : deriv φ ζ ≠ 0 := deriv_ne_zero_of_injOn Metric.isOpen_ball hφ_diff hφ_inj ζ hζ_ball
      have hchain : deriv (fun u => F (φ u)) ζ = deriv F (φ ζ) * deriv φ ζ :=
        ((hF_an (φ ζ) hφζ_ne).differentiableAt.hasDerivAt.comp ζ
          (hφ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ_ball)).hasDerivAt).deriv
      have hB_simp : Bx ζ + Complex.I * By ζ =
          (((quinticCutoffDeriv t₁ t₂ ‖ζ‖ : ℝ) : ℂ) * (ζ / ((‖ζ‖ : ℝ) : ℂ))) *
            (star (F (φ ζ)) * deriv (fun u => F (φ u)) ζ) +
          ((quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) * (((2 * ‖deriv (fun u => F (φ u)) ζ‖ ^ 2 : ℝ)) : ℂ) := by
        dsimp [Bx, By]
        have hnorm : star (deriv (fun u => F (φ u)) ζ) * deriv (fun u => F (φ u)) ζ =
            ((‖deriv (fun u => F (φ u)) ζ‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm]
          have h1 := Complex.mul_conj (deriv (fun u => F (φ u)) ζ)
          rw [Complex.normSq_eq_norm_sq] at h1; exact h1
        have hζ_reim : (((ζ.re / ‖ζ‖ : ℝ) : ℂ) + Complex.I * ((ζ.im / ‖ζ‖ : ℝ) : ℂ)) =
            ζ / ((‖ζ‖ : ℝ) : ℂ) := by
          have hne : ((‖ζ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hζ_pos
          push_cast
          field_simp [hne]
          rw [mul_comm Complex.I]
          exact Complex.re_add_im ζ
        calc
          Bx ζ + Complex.I * By ζ
              = ((quinticCutoffDeriv t₁ t₂ ‖ζ‖ : ℝ) : ℂ) *
                  (((ζ.re / ‖ζ‖ : ℝ) : ℂ) + Complex.I * ((ζ.im / ‖ζ‖ : ℝ) : ℂ)) *
                  (star (F (φ ζ)) * deriv (fun u => F (φ u)) ζ) +
                ((quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) *
                  (2 * (star (deriv (fun u => F (φ u)) ζ) * deriv (fun u => F (φ u)) ζ)) := by
                dsimp [Bx, By]; push_cast; ring_nf; simp [Complex.I_sq]; ring
          _ = (((quinticCutoffDeriv t₁ t₂ ‖ζ‖ : ℝ) : ℂ) * (ζ / ((‖ζ‖ : ℝ) : ℂ))) *
                (star (F (φ ζ)) * deriv (fun u => F (φ u)) ζ) +
              ((quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) * (((2 * ‖deriv (fun u => F (φ u)) ζ‖ ^ 2 : ℝ)) : ℂ) := by
                rw [hζ_reim, hnorm, Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [hB_simp, hchain, norm_mul, mul_pow]
      by_cases hζt₁ : ‖ζ‖ < t₁
      · have hφζ_t₁ : φ ζ ∈ φ '' Metric.ball (0 : ℂ) t₁ :=
          ⟨ζ, by simpa [Metric.mem_ball, dist_zero_right] using hζt₁, rfl⟩
        have hχ1 : quinticCutoff t₁ t₂ ‖ζ‖ = 1 := by simp [quinticCutoff, le_of_lt hζt₁]
        have hχ'0 : quinticCutoffDeriv t₁ t₂ ‖ζ‖ = 0 := by simp [quinticCutoffDeriv, le_of_lt hζt₁]
        dsimp only [A₂x, A₂y]
        rw [ite_eq_left hφζ_t₁, ite_eq_left hφζ_t₁]
        simp [hχ1, hχ'0]
        ring
      · have hφζ_nt₁ : φ ζ ∉ φ '' Metric.ball (0 : ℂ) t₁ := by
          rintro ⟨ζ', hζ', heq⟩
          have hζ'_1 : ζ' ∈ Metric.ball (0 : ℂ) 1 :=
            Metric.ball_subset_ball (le_of_lt (lt_trans ht₁_t₂ (lt_trans ht₂_s hs1))) hζ'
          have := hφ_inj hζ'_1 hζ_ball heq
          subst this
          exact hζt₁ (by simpa [Metric.mem_ball, dist_zero_right] using hζ')
        have hφζ_s : φ ζ ∈ φ '' Metric.ball (0 : ℂ) s :=
          ⟨ζ, by simpa [Metric.mem_ball, dist_zero_right] using hζ.2, rfl⟩
        have hη_val : η (φ ζ) = quinticCutoff t₁ t₂ ‖ζ‖ := by
          dsimp [η]; rw [ite_eq_left hφζ_s, hφinv_left ζ hζ_ball]
        -- Relate `ηx(φ ζ) + I ηy(φ ζ)` to `quinticCutoffDeriv * ζ / ‖ζ‖ * star(φinv'(φ ζ))`
        have hφinv_deriv : deriv φinv (φ ζ) = (deriv φ ζ)⁻¹ := by
          have h1 : HasDerivAt (fun u => φinv (φ u)) (deriv φinv (φ ζ) * deriv φ ζ) ζ :=
            (hφinv_diff.differentiableAt (hφ_open.mem_nhds ⟨ζ, hζ_ball, rfl⟩)).hasDerivAt.comp ζ
              (hφ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ_ball)).hasDerivAt
          have h2 : HasDerivAt (fun u => φinv (φ u)) 1 ζ :=
            (hasDerivAt_id ζ).congr_of_eventuallyEq
              (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hζ_ball) hφinv_left)
          have hmul : deriv φinv (φ ζ) * deriv φ ζ = 1 := h1.unique h2
          exact eq_inv_of_mul_eq_one_left hmul
        have hη_grad : ((ηx (φ ζ) : ℝ) : ℂ) + Complex.I * ((ηy (φ ζ) : ℝ) : ℂ) =
            ((quinticCutoffDeriv t₁ t₂ ‖ζ‖ : ℝ) : ℂ) * (ζ / ((‖ζ‖ : ℝ) : ℂ)) *
              star (deriv φinv (φ ζ)) := by
          have hφinv_at := (hφinv_diff.differentiableAt (hφ_open.mem_nhds ⟨ζ, hζ_ball, rfl⟩)).hasDerivAt.complexToReal_fderiv
          have hnorm_at : HasFDerivAt (fun z : ℂ => ‖z‖)
              ((ζ.re / ‖ζ‖) • Complex.reCLM + (ζ.im / ‖ζ‖) • Complex.imCLM) (φinv (φ ζ)) := by
            rw [hφinv_left ζ hζ_ball]
            exact hasFDerivAt_complex_norm ζ (norm_pos_iff.mp hζ_pos)
          have hopen_s : IsOpen (φ '' Metric.ball 0 s) := by
            have hnot_const : ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c := by
              rintro ⟨c, hc⟩
              have h1 := (hc 0 (Metric.mem_ball_self zero_lt_one)).trans
                (hc (1 / 2) (by rw [Metric.mem_ball, dist_zero_right]; norm_num)).symm
              have := hφ_inj (Metric.mem_ball_self zero_lt_one)
                (by rw [Metric.mem_ball, dist_zero_right]; norm_num) h1
              norm_num at this
            exact ((hφ_diff.analyticOnNhd Metric.isOpen_ball).is_constant_or_isOpen
              (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left hnot_const
              (Metric.ball 0 s) (Metric.ball_subset_ball (le_of_lt hs1)) Metric.isOpen_ball
          have hev_w : η =ᶠ[𝓝 (φ ζ)] fun u => quinticCutoff t₁ t₂ ‖φinv u‖ :=
            Filter.eventually_of_mem (hopen_s.mem_nhds hφζ_s) (fun u hu => by dsimp [η]; rw [ite_eq_left hu])
          have hcomp_norm : HasFDerivAt (fun u => ‖φinv u‖)
              (((ζ.re / ‖ζ‖) • Complex.reCLM + (ζ.im / ‖ζ‖) • Complex.imCLM).comp
                ((deriv φinv (φ ζ)) • (1 : ℂ →L[ℝ] ℂ))) (φ ζ) :=
            hnorm_at.comp (φ ζ) hφinv_at
          have hfd := ((quinticCutoff_hasDerivAt ht₁_t₂ ‖φinv (φ ζ)‖).comp_hasFDerivAt (φ ζ)
            hcomp_norm).congr_of_eventuallyEq hev_w
          rw [hφinv_left ζ hζ_ball] at hfd
          have hx_eq : ηx (φ ζ) = quinticCutoffDeriv t₁ t₂ ‖ζ‖ *
              (ζ.re * (deriv φinv (φ ζ)).re + ζ.im * (deriv φinv (φ ζ)).im) / ‖ζ‖ := by
            dsimp [ηx]; rw [hfd.fderiv]; simp [smul_eq_mul]; ring
          have hy_eq : ηy (φ ζ) = quinticCutoffDeriv t₁ t₂ ‖ζ‖ *
              (ζ.im * (deriv φinv (φ ζ)).re - ζ.re * (deriv φinv (φ ζ)).im) / ‖ζ‖ := by
            dsimp [ηy]; rw [hfd.fderiv]; simp [smul_eq_mul, Complex.mul_re, Complex.mul_im]; ring
          rw [hx_eq, hy_eq]
          have hne : ((‖ζ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hζ_pos
          apply Complex.ext
          · simp [Complex.div_re, Complex.mul_re, Complex.mul_im,
              Complex.conj_re, Complex.conj_im, Complex.normSq_ofReal]
            field_simp [ne_of_gt hζ_pos]
          · simp [Complex.div_im, Complex.mul_re, Complex.mul_im,
              Complex.conj_re, Complex.conj_im, Complex.normSq_ofReal]
            field_simp [ne_of_gt hζ_pos]; ring
        have hmul_star : ((‖deriv φ ζ‖ ^ 2 : ℝ) : ℂ) * star (deriv φinv (φ ζ)) = deriv φ ζ := by
          rw [hφinv_deriv, star_inv₀]
          have h1 := Complex.mul_conj (deriv φ ζ)
          rw [Complex.normSq_eq_norm_sq] at h1
          have hne : star (deriv φ ζ) ≠ 0 := star_ne_zero.mpr hφ'_ne
          calc
            ((‖deriv φ ζ‖ ^ 2 : ℝ) : ℂ) * (star (deriv φ ζ))⁻¹
                = (deriv φ ζ * star (deriv φ ζ)) * (star (deriv φ ζ))⁻¹ := by rw [← h1]; rfl
            _ = deriv φ ζ := mul_inv_cancel_right₀ hne _
        have hA₂_rew : A₂x (φ ζ) + Complex.I * A₂y (φ ζ) =
            -(((ηx (φ ζ) : ℝ) : ℂ) + Complex.I * ((ηy (φ ζ) : ℝ) : ℂ)) * A (φ ζ) +
            ((1 - quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) * (((2 * ‖deriv F (φ ζ)‖ ^ 2 : ℝ)) : ℂ) := by
          dsimp only [A₂x, A₂y]
          rw [ite_eq_right hφζ_nt₁, ite_eq_right hφζ_nt₁, hη_val]
          calc
            ((-(ηx (φ ζ)) : ℝ) : ℂ) * A (φ ζ) + ((1 - quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) * Ax (φ ζ) +
                Complex.I * (((-(ηy (φ ζ)) : ℝ) : ℂ) * A (φ ζ) + ((1 - quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) * Ay (φ ζ))
                = -(((ηx (φ ζ) : ℝ) : ℂ) + Complex.I * ((ηy (φ ζ) : ℝ) : ℂ)) * A (φ ζ) +
                  ((1 - quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) * (Ax (φ ζ) + Complex.I * Ay (φ ζ)) := by
                    push_cast; ring
            _ = _ := by rw [hA_div (φ ζ)]
        rw [hA₂_rew, hη_grad]
        dsimp [A]
        simp only [Complex.star_def] at hmul_star ⊢
        push_cast at hmul_star ⊢
        linear_combination (-(quinticCutoffDeriv t₁ t₂ ‖ζ‖ : ℂ) * (ζ / ((‖ζ‖ : ℝ) : ℂ)) *
          ((starRingEnd ℂ) (F (φ ζ)) * deriv F (φ ζ))) * hmul_star
    -- Third, outside `φ '' Ann`, `A₂x + I A₂y = 2 ‖F'‖²` on `D \ φ '' Ann`!
    have hD_outside : ∀ W ∈ D \ φ '' Ann,
        (((2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ) - (A₂x W + Complex.I * A₂y W) = 0 := by
      intro W hW
      have hW_notin_s : W ∉ φ '' Metric.ball (0 : ℂ) s := by
        rintro ⟨ζ, hζ, rfl⟩
        have hζ_gt : t < ‖ζ‖ := by
          by_contra hle; push Not at hle
          exact hW.1.2 ⟨ζ, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, rfl⟩
        exact hW.2 ⟨ζ, ⟨hζ_gt, by simpa [Metric.mem_ball, dist_zero_right] using hζ⟩, rfl⟩
      have hW_notin_t₁ : W ∉ φ '' Metric.ball (0 : ℂ) t₁ := fun hmem =>
        hW_notin_s (Set.image_mono (Metric.ball_subset_ball (le_of_lt (lt_trans ht₁_t₂ ht₂_s))) hmem)
      have hW_notin_t₂ : W ∉ φ '' Metric.closedBall (0 : ℂ) t₂ := fun hmem =>
        hW_notin_s (Set.image_mono (Metric.closedBall_subset_ball ht₂_s) hmem)
      have hW_out_half : W ∉ φ '' Metric.closedBall 0 (t / 2) := fun hmem =>
        hW.1.2 (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith)) hmem)
      have hWξ : W ∈ ({ξ}ᶜ : Set ℂ) := fun h0 =>
        hW.1.2 ⟨0, Metric.mem_closedBall_self (le_of_lt ht0), by rw [hφ0, h0]⟩
      obtain ⟨ex, ey, hfd, _, h0_out⟩ := hη_fderiv W hWξ hW_out_half
      have hηx0 : ηx W = 0 := by simp [ηx, hfd.fderiv, (h0_out hW_notin_t₂).1]
      have hηy0 : ηy W = 0 := by simp [ηy, hfd.fderiv, (h0_out hW_notin_t₂).2]
      have hη0 : η W = 0 := by dsimp [η]; rw [ite_eq_right hW_notin_s]
      simp only [A₂x, A₂y, ite_eq_right hW_notin_t₁, hηx0, hηy0, hη0, neg_zero, Complex.ofReal_zero,
        zero_mul, zero_add, sub_zero, Complex.ofReal_one, one_mul]
      rw [hA_div W, sub_self]
    rw [hQ_eq_D, hAnn_push]
    have hφAnn_meas : MeasurableSet (φ '' Ann) := by
      have hopen : IsOpen (φ '' Ann) := by
        have hnot_const : ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c := by
          rintro ⟨c, hc⟩
          have h1 := (hc 0 (Metric.mem_ball_self zero_lt_one)).trans
            (hc (1 / 2) (by rw [Metric.mem_ball, dist_zero_right]; norm_num)).symm
          have := hφ_inj (Metric.mem_ball_self zero_lt_one)
            (by rw [Metric.mem_ball, dist_zero_right]; norm_num) h1
          norm_num at this
        exact ((hφ_diff.analyticOnNhd Metric.isOpen_ball).is_constant_or_isOpen
          (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left hnot_const
          Ann (fun ζ hζ => by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hζ.2 hs1) hAnn_open
      exact hopen.measurableSet
    have hint_diff : IntegrableOn (fun W => (((2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ) - (A₂x W + Complex.I * A₂y W))
        D volume :=
      (Complex.ofRealCLM.integrable_comp (hint_D.const_mul 2)).sub
        (((hA₂_green.1.1.add (continuousOn_const.mul hA₂_green.1.2)).integrableOn_compact
          (isCompact_Icc.reProdIm isCompact_Icc)).mono_set Set.sdiff_subset)
    have hD_eq_Ann :
        ∫ W in φ '' Ann, ((((2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ) - (A₂x W + Complex.I * A₂y W)) =
        ∫ W in D, ((((2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ) - (A₂x W + Complex.I * A₂y W)) := by
      have hunion : D = (φ '' Ann) ∪ (D \ φ '' Ann) := by
        ext W; constructor
        · intro hW; by_cases h : W ∈ φ '' Ann <;> [exact Or.inl h; exact Or.inr ⟨hW, h⟩]
        · rintro (hW | ⟨hW, _⟩) <;> [exact hφ_Ann_sub_D hW; exact hW]
      conv_rhs => rw [hunion]
      rw [MeasureTheory.setIntegral_union disjoint_sdiff_self_right (hD_meas.diff hφAnn_meas)
        (hint_diff.mono_set hφ_Ann_sub_D) (hint_diff.mono_set Set.sdiff_subset)]
      have hz : ∫ W in D \ φ '' Ann,
          ((((2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ) - (A₂x W + Complex.I * A₂y W)) = 0 := by
        rw [MeasureTheory.setIntegral_congr_fun (hD_meas.diff hφAnn_meas) hD_outside,
          MeasureTheory.integral_zero]
      rw [hz, add_zero]
    rw [hD_eq_Ann, ← MeasureTheory.integral_add
      (by
        have h1 : IntegrableOn (fun W => (((2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ)) D volume :=
          Complex.ofRealCLM.integrable_comp (hint_D.const_mul 2)
        exact (h1.sub hint_diff).congr_fun (fun W _ => by dsimp; ring) hD_meas)
      hint_diff]
    refine MeasureTheory.setIntegral_congr_fun hD_meas (fun W _ => by ring)
  -- Step D: Bound the outer boundary integral `∂ Q_R` by `16 CF² R / (R - ‖ξ‖)³`
  have hbdry_bound :
      ‖(∫ y in (-R)..R, (A ((R : ℂ) + (y : ℂ) * Complex.I) - A ((-R : ℂ) + (y : ℂ) * Complex.I))) +
        Complex.I * (∫ x in (-R)..R,
          (A ((x : ℂ) + (R : ℂ) * Complex.I) - A ((x : ℂ) + (-R : ℂ) * Complex.I)))‖ ≤
        16 * CF ^ 2 * R / (R - ‖ξ‖) ^ 3 :=
    exterior_dirichlet_outer_bdry_bound hCF_nn hCF hR_pos hR_ξ
  -- Take real parts of `hdiv_sum`, divide by 2, and apply `hV_le_D`!
  have hre_lhs : (∫ W in D, (((2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ)).re = 2 * ∫ W in D, ‖deriv F W‖ ^ 2 := by
    have h1 : ∫ W in D, (((2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ) =
        (((∫ W in D, 2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm (hint_D.const_mul 2)
    rw [h1, Complex.ofReal_re, MeasureTheory.integral_const_mul]
  rw [hA₂_green.2, hB_green] at hdiv_sum
  have hre := congr_arg Complex.re hdiv_sum
  rw [hre_lhs, Complex.add_re] at hre
  have hre_bdry :
      ((∫ y in (-R)..R, (A ((R : ℂ) + (y : ℂ) * Complex.I) - A ((-R : ℂ) + (y : ℂ) * Complex.I))) +
        Complex.I * (∫ x in (-R)..R,
          (A ((x : ℂ) + (R : ℂ) * Complex.I) - A ((x : ℂ) + (-R : ℂ) * Complex.I)))).re ≤
        16 * CF ^ 2 * R / (R - ‖ξ‖) ^ 3 :=
    le_trans (Complex.re_le_norm _) hbdry_bound
  have hhalf_re :
      ((-(1 / 2 : ℝ) : ℂ) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          star (F (φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) *
          deriv (fun ζ => F (φ ζ)) ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).re =
      (1 / 2 : ℝ) * (-∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          star (F (φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) *
          deriv (fun ζ => F (φ ζ)) ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := by
    simp [Complex.neg_re, Complex.mul_re]
  have hdiv_step : 16 * CF ^ 2 * R / (R - ‖ξ‖) ^ 3 / 2 = 8 * CF ^ 2 * R / (R - ‖ξ‖) ^ 3 := by ring
  linarith [hV_le_D, hre, hre_bdry, hhalf_re, hdiv_step]

end DualSmale.Proofs
end
