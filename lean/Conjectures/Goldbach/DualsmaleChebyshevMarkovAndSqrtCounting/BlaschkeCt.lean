import Mathlib
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.HomCauchy
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.HalfPlane
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.RiemannMap
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.Blaschke
import Conjectures.Goldbach.DualsmaleChebyshevMarkovAndSqrtCounting.PartTwo

section

/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/ProperBlaschke.lean.
This version selects dependencies, reorganizes declarations and updates them for prover version 4.36.
-/

noncomputable section

namespace DualSmale.Proofs
open DualSmale Complex Filter Metric Set Topology
open scoped Topology BigOperators

lemma blaschkeFactor_tendsto_norm_one {a : ℂ} (ha : ‖a‖ < 1) :
    ∀ ε > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ → 1 - ε < ‖mobiusDisk a z‖ := by
  intro ε hε
  -- Identity `1 - ‖mobiusDisk a z‖² = (1 - ‖a‖²)(1 - ‖z‖²) / ‖1 - star a * z‖²`,
  -- and `‖1 - star a * z‖ ≥ 1 - ‖a‖ > 0` for `‖z‖ < 1`!
  have h1a : 0 < 1 - ‖a‖ := by linarith
  have hbound : ∀ z ∈ ball (0 : ℂ) 1,
      1 - ‖mobiusDisk a z‖ ^ 2 ≤ ((1 + ‖a‖) / (1 - ‖a‖)) * (1 - ‖z‖ ^ 2) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hd : 1 - star a * z ≠ 0 := mobiusDisk_denom_ne_zero ha hz1.le
    have hdiff : ‖1 - star a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have h1 : 1 - ‖mobiusDisk a z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - star a * z‖ ^ 2 := by
      rw [mobiusDisk, norm_div, div_pow, one_sub_div (sq_pos_of_pos (norm_pos_iff.mpr hd)).ne', hdiff]
    have hden_ge : 1 - ‖a‖ ≤ ‖1 - star a * z‖ := by
      have h1' : ‖(1 : ℂ)‖ - ‖star a * z‖ ≤ ‖1 - star a * z‖ := norm_sub_norm_le 1 (star a * z)
      rw [norm_one, norm_mul, norm_star] at h1'
      nlinarith [norm_nonneg a, norm_nonneg z]
    have hden_sq : (1 - ‖a‖) ^ 2 ≤ ‖1 - star a * z‖ ^ 2 := by nlinarith
    have hnum_nn : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
      have : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
      have : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      positivity
    rw [h1]
    have hle := div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos h1a) hden_sq
    have hsimp : (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / (1 - ‖a‖) ^ 2 =
        ((1 + ‖a‖) / (1 - ‖a‖)) * (1 - ‖z‖ ^ 2) := by
      have : 1 - ‖a‖ ^ 2 = (1 - ‖a‖) * (1 + ‖a‖) := by ring
      rw [this]; field_simp [h1a.ne']
    linarith
  let C : ℝ := (1 + ‖a‖) / (1 - ‖a‖)
  have hC : 0 < C := div_pos (by linarith [norm_nonneg a]) h1a
  let δ : ℝ := min (1 / 2) (min ε 1 / (4 * C))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (lt_min hε one_pos) (by positivity))
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨1 - δ, ⟨by linarith, by linarith⟩, fun z hz hzr => ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1mz2 : 1 - ‖z‖ ^ 2 ≤ 2 * δ := by
    have : 1 - ‖z‖ ≤ δ := by linarith
    nlinarith [norm_nonneg z]
  have hmb := hbound z hz
  have hsmall : 1 - ‖mobiusDisk a z‖ ^ 2 ≤ min ε 1 / 2 := by
    have h1 : C * (1 - ‖z‖ ^ 2) ≤ C * (2 * δ) := mul_le_mul_of_nonneg_left h1mz2 hC.le
    have h2 : δ ≤ min ε 1 / (4 * C) := min_le_right _ _
    have h3 : C * (2 * δ) ≤ min ε 1 / 2 := by
      have : C * (2 * (min ε 1 / (4 * C))) = min ε 1 / 2 := by field_simp [hC.ne']; ring
      nlinarith
    linarith
  have hnorm_lt1 : ‖mobiusDisk a z‖ < 1 := mobiusDisk_norm_lt_one ha hz1
  have hdiff1 : 1 - ‖mobiusDisk a z‖ ≤ 1 - ‖mobiusDisk a z‖ ^ 2 := by
    nlinarith [norm_nonneg (mobiusDisk a z)]
  have hmin_le : min ε 1 / 2 < ε := by
    have : min ε 1 ≤ ε := min_le_left _ _
    linarith
  linarith

lemma div_blaschkeFactor_of_zero {h : ℂ → ℂ} {a : ℂ} (ha : ‖a‖ < 1)
    (hh_diff : DifferentiableOn ℂ h (ball 0 1))
    (hh_maps : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ < 1)
    (hh_proper : ∀ ε > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ → 1 - ε < ‖h z‖)
    (hzero : h a = 0) :
    ∃ h₁ : ℂ → ℂ,
      DifferentiableOn ℂ h₁ (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, h z = mobiusDisk a z * h₁ z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖h₁ z‖ ≤ 1) ∧
      (∀ ε > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ → 1 - ε < ‖h₁ z‖) := by
  let h₁ : ℂ → ℂ := fun z => (1 - star a * z) * dslope h a z
  have ha_ball : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ha
  have hh₁_diff : DifferentiableOn ℂ h₁ (ball 0 1) :=
    ((differentiableOn_const 1).sub ((differentiableOn_const (star a)).mul differentiableOn_id)).mul
      ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ha_ball)).mpr hh_diff)
  have hfac : ∀ z ∈ ball (0 : ℂ) 1, h z = mobiusDisk a z * h₁ z := by
    intro z hz
    have hd : 1 - star a * z ≠ 0 := mobiusDisk_denom_ne_zero ha (mem_ball_zero_iff.mp hz).le
    have hds : (z - a) * dslope h a z = h z := by
      simpa [hzero, smul_eq_mul] using sub_smul_dslope h a z
    rw [mobiusDisk]; dsimp [h₁]
    simp only [Complex.star_def] at hd ⊢
    rw [div_mul_eq_mul_div, ← mul_assoc, mul_comm (z - a), mul_assoc, mul_div_cancel_left₀ _ hd, hds]
  -- Boundary limit `‖h₁ z‖ → 1` as `‖z‖ → 1⁻` (since `‖h z‖ → 1` and `‖mobiusDisk a z‖ < 1`,
  -- AND `‖h₁ z‖ = ‖h z‖ / ‖mobiusDisk a z‖ → 1`!).
  have hh₁_proper : ∀ ε > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ → 1 - ε < ‖h₁ z‖ := by
    intro ε hε
    obtain ⟨r, hr, hhr⟩ := hh_proper ε hε
    refine ⟨max r ((‖a‖ + 1) / 2), ⟨lt_of_lt_of_le hr.1 (le_max_left _ _), max_lt hr.2 (by linarith)⟩,
      fun z hz hzr => ?_⟩
    have hzr1 : r ≤ ‖z‖ := le_trans (le_max_left _ _) hzr
    have hza : z ≠ a := by
      intro heq; rw [heq] at hzr
      have : (‖a‖ + 1) / 2 ≤ ‖a‖ := le_trans (le_max_right _ _) hzr
      linarith
    have hmb_lt1 : ‖mobiusDisk a z‖ < 1 := mobiusDisk_norm_lt_one ha (mem_ball_zero_iff.mp hz)
    have hmb_pos : 0 < ‖mobiusDisk a z‖ := by
      rw [mobiusDisk, norm_div]
      exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hza))
        (norm_pos_iff.mpr (mobiusDisk_denom_ne_zero ha (mem_ball_zero_iff.mp hz).le))
    have h1 := hhr z hz hzr1
    have heq : ‖h z‖ = ‖mobiusDisk a z‖ * ‖h₁ z‖ := by rw [hfac z hz, norm_mul]
    nlinarith [norm_nonneg (h₁ z)]
  -- Maximum modulus principle on `closedBall 0 R` (`R ↑ 1`) gives `‖h₁ z‖ ≤ 1` for ALL `z ∈ 𝔻`!
  have hh₁_le1 : ∀ z ∈ ball (0 : ℂ) 1, ‖h₁ z‖ ≤ 1 := by
    intro z hz
    by_contra hgt
    push Not at hgt
    set ε : ℝ := (‖h₁ z‖ - 1) / 2
    have hε : 0 < ε := by positivity
    -- Pick `R ∈ (‖z‖, 1)` close enough to `1` so `‖mobiusDisk a w‖ > 1 / (1 + ε)` on `sphere 0 R`!
    obtain ⟨r₀, hr₀, hmb_near⟩ := blaschkeFactor_tendsto_norm_one ha (ε / (1 + ε)) (by positivity)
    let R : ℝ := max (max r₀ ‖z‖) ((max r₀ ‖z‖ + 1) / 2)
    have hR_lt1 : R < 1 := by
      have hm : max r₀ ‖z‖ < 1 := max_lt hr₀.2 (mem_ball_zero_iff.mp hz)
      exact max_lt hm (by linarith)
    have hR_gt_z : ‖z‖ < R := by
      have hm : max r₀ ‖z‖ < 1 := max_lt hr₀.2 (mem_ball_zero_iff.mp hz)
      have h1 : ‖z‖ ≤ max r₀ ‖z‖ := le_max_right _ _
      have h2 : max r₀ ‖z‖ < (max r₀ ‖z‖ + 1) / 2 := by linarith
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (le_max_right _ _))
    have hR_ge_r0 : r₀ ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
    have hR_pos : 0 < R := lt_of_lt_of_le hr₀.1 hR_ge_r0
    have hdiff_cl : DiffContOnCl ℂ h₁ (ball 0 R) :=
      ⟨hh₁_diff.mono (ball_subset_ball hR_lt1.le),
        (hh₁_diff.continuousOn.mono (closedBall_subset_ball hR_lt1)).mono closure_ball_subset_closedBall⟩
    have hfront : ∀ w ∈ frontier (ball (0 : ℂ) R), ‖h₁ w‖ ≤ 1 + ε := by
      intro w hw
      rw [frontier_ball (0 : ℂ) hR_pos.ne'] at hw
      have hw_norm : ‖w‖ = R := mem_sphere_zero_iff_norm.mp hw
      have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hw_norm ▸ hR_lt1)
      have hmb := hmb_near w hw_ball (hw_norm ▸ hR_ge_r0)
      have h1 : 1 / (1 + ε) < ‖mobiusDisk a w‖ := by
        have : 1 - ε / (1 + ε) = 1 / (1 + ε) := by field_simp [show (1 + ε) ≠ 0 by linarith]; ring
        linarith
      have hmb_pos : 0 < ‖mobiusDisk a w‖ := lt_trans (by positivity) h1
      have hhw : ‖h w‖ < 1 := hh_maps w hw_ball
      have heq : ‖h w‖ = ‖mobiusDisk a w‖ * ‖h₁ w‖ := by rw [hfac w hw_ball, norm_mul]
      have hmul : (1 / (1 + ε)) * ‖h₁ w‖ ≤ ‖mobiusDisk a w‖ * ‖h₁ w‖ :=
        mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)
      have hlt1 : (1 / (1 + ε)) * ‖h₁ w‖ < 1 := lt_of_le_of_lt hmul (heq ▸ hhw)
      rw [one_div_mul_eq_div, div_lt_one (by linarith)] at hlt1
      exact hlt1.le
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff_cl hfront
      (subset_closure (mem_ball_zero_iff.mpr hR_gt_z))
    dsimp [ε] at hle; linarith
  exact ⟨h₁, hh₁_diff, hfac, hh₁_le1, hh₁_proper⟩

set_option maxHeartbeats 1500000 in
theorem proper_holomorphic_disk_is_blaschke {h : ℂ → ℂ}
    (hh_diff : DifferentiableOn ℂ h (ball 0 1))
    (hh_maps : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ < 1)
    (hh_proper : ∀ ε > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ → 1 - ε < ‖h z‖) :
    ∃ (m : ℕ) (lam : ℂ) (a : Fin m → ℂ),
      ‖lam‖ = 1 ∧ (∀ j, ‖a j‖ < 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, h z = lam * ∏ j : Fin m, mobiusDisk (a j) z := by
  -- Every zero of `h` lies in compact `closedBall 0 r₀` where `‖h z‖ > 1/2` outside `r₀`.
  -- By strong induction on the sum of analytic orders of `h` on `closedBall 0 r₀` (finite by compactness
  -- + isolated zeros since `h` is nonconstant!):
  -- First prove the base case: a nonvanishing proper holomorphic map `𝔻 → 𝔻̄` is a constant of norm 1!
  have hnonvanish : ∀ q : ℂ → ℂ, DifferentiableOn ℂ q (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖q z‖ ≤ 1) →
      (∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0) →
      (∀ ε > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ → 1 - ε < ‖q z‖) →
      ∃ lam : ℂ, ‖lam‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, q z = lam := by
    intro q hq_diff hq_le1 hq_nz hq_prop
    -- `q⁻¹` is holomorphic on `𝔻` and `‖q⁻¹ z‖ → 1` as `‖z‖ → 1⁻`, so by Maximum Modulus Principle
    -- `‖q⁻¹ z‖ ≤ 1`, hence `‖q z‖ = 1` for all `z ∈ 𝔻`!
    have hq_norm1 : ∀ z ∈ ball (0 : ℂ) 1, ‖q z‖ = 1 := by
      intro z hz
      refine le_antisymm (hq_le1 z hz) ?_
      by_contra hlt
      push Not at hlt
      have hqinv_gt1 : 1 < ‖(q z)⁻¹‖ := by
        rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr (hq_nz z hz))]; exact hlt
      set ε : ℝ := (‖(q z)⁻¹‖ - 1) / 2
      have hε : 0 < ε := by positivity
      obtain ⟨r₀, hr₀, hprop⟩ := hq_prop (ε / (1 + ε)) (by positivity)
      let R : ℝ := max (max r₀ ‖z‖) ((max r₀ ‖z‖ + 1) / 2)
      have hm : max r₀ ‖z‖ < 1 := max_lt hr₀.2 (mem_ball_zero_iff.mp hz)
      have hR_lt1 : R < 1 := max_lt hm (by linarith)
      have hR_gt_z : ‖z‖ < R := lt_of_le_of_lt (le_max_right r₀ ‖z‖) (lt_of_lt_of_le (by linarith) (le_max_right _ _))
      have hR_ge_r0 : r₀ ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
      have hR_pos : 0 < R := lt_of_lt_of_le hr₀.1 hR_ge_r0
      have hqinv_diff : DifferentiableOn ℂ (fun w => (q w)⁻¹) (ball 0 1) :=
        hq_diff.inv hq_nz
      have hdiff_cl : DiffContOnCl ℂ (fun w => (q w)⁻¹) (ball 0 R) :=
        ⟨hqinv_diff.mono (ball_subset_ball hR_lt1.le),
          (hqinv_diff.continuousOn.mono (closedBall_subset_ball hR_lt1)).mono closure_ball_subset_closedBall⟩
      have hfront : ∀ w ∈ frontier (ball (0 : ℂ) R), ‖(q w)⁻¹‖ ≤ 1 + ε := by
        intro w hw
        rw [frontier_ball (0 : ℂ) hR_pos.ne'] at hw
        have hw_norm : ‖w‖ = R := mem_sphere_zero_iff_norm.mp hw
        have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hw_norm ▸ hR_lt1)
        have h1 := hprop w hw_ball (hw_norm ▸ hR_ge_r0)
        have h2 : 1 / (1 + ε) < ‖q w‖ := by
          have : 1 - ε / (1 + ε) = 1 / (1 + ε) := by field_simp [show (1 + ε) ≠ 0 by linarith]; ring
          linarith
        rw [norm_inv, inv_le_comm₀ (norm_pos_iff.mpr (hq_nz w hw_ball)) (by linarith)]
        simpa [one_div] using h2.le
      have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff_cl hfront
        (subset_closure (mem_ball_zero_iff.mpr hR_gt_z))
      dsimp [ε] at hle; linarith
    -- A holomorphic function of constant modulus `1` on connected `ball 0 1` is constant!
    have hconst : ∀ z ∈ ball (0 : ℂ) 1, q z = q 0 := by
      have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hmax : IsMaxOn (fun w => ‖q w‖) (ball 0 1) 0 := fun w hw => by
        change ‖q w‖ ≤ ‖q 0‖
        rw [hq_norm1 w hw, hq_norm1 0 h0]
      exact fun z hz =>
        Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball 0 1).isPreconnected isOpen_ball
          hq_diff h0 hmax hz
    exact ⟨q 0, hq_norm1 0 (mem_ball_self one_pos), hconst⟩
  -- Finitely many zeros counted with multiplicity: extract all zeros via compactness of `closedBall 0 r₀`.
  obtain ⟨r₀, hr₀, hzero_bound⟩ := hh_proper (1 / 2) (by norm_num)
  have hh_nc : ∀ z ∈ ball (0 : ℂ) 1, analyticOrderAt h z ≠ ⊤ := by
    intro z hz htop
    have hfreq : ∃ᶠ w in 𝓝[≠] z, h w = 0 :=
      ((analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds).frequently
    have hzero_all := (hh_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      analyticOnNhd_const (convex_ball 0 1).isPreconnected hz hfreq
    let w : ℂ := (((r₀ + 1) / 2 : ℝ) : ℂ)
    have hw_ball : w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr₀.1])]; linarith [hr₀.2]
    have hw_ge : r₀ ≤ ‖w‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hr₀.1])]; linarith [hr₀.2]
    have hgt := hzero_bound w hw_ball hw_ge
    rw [hzero_all hw_ball, norm_zero] at hgt
    linarith
  -- Every point `z ∈ closedBall 0 r₀` has a neighborhood where `h` has no other zeros; compactness gives
  -- a finite set `Z ⊆ closedBall 0 r₀` containing all zeros of `h` in `ball 0 1`!
  have hZ_fin : ({z ∈ ball (0 : ℂ) 1 | h z = 0}).Finite := by
    have hsub : {z ∈ ball (0 : ℂ) 1 | h z = 0} ⊆ closedBall 0 r₀ := by
      rintro z ⟨hz, hhz⟩
      by_contra hnot
      rw [mem_closedBall_zero_iff, not_le] at hnot
      have hgt := hzero_bound z hz hnot.le
      rw [hhz, norm_zero] at hgt; linarith
    have hiso : ∀ z ∈ closedBall (0 : ℂ) r₀, ∃ δ > 0, ∀ w ∈ ball z δ, w ≠ z → h w ≠ 0 := by
      intro z hz
      have hz_ball : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr₀.2 hz
      have hne_ev := ((hh_diff.analyticAt (isOpen_ball.mem_nhds hz_ball)).eventually_eq_zero_or_eventually_ne_zero).resolve_left
        (fun hev => hh_nc z hz_ball (analyticOrderAt_eq_top.mpr hev))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne_ev
      obtain ⟨δ, hδ, hne⟩ := hne_ev
      exact ⟨δ, hδ, fun w hw hwne => hne (mem_ball.mp hw) hwne⟩
    choose δ hδ_pos hδ_ne using hiso
    have hcov : closedBall (0 : ℂ) r₀ ⊆ ⋃ z : closedBall (0 : ℂ) r₀, ball (z : ℂ) (δ z z.2) :=
      fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hδ_pos z hz)⟩
    obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : ℂ) r₀).elim_finite_subcover
      (fun z : closedBall (0 : ℂ) r₀ => ball (z : ℂ) (δ z z.2))
      (fun _ => isOpen_ball) hcov
    refine (t.image (fun z : closedBall (0 : ℂ) r₀ => (z : ℂ))).finite_toSet.subset fun w hw => ?_
    have hw_cov := ht (hsub hw)
    simp only [mem_iUnion, Finset.mem_coe, Finset.mem_image] at hw_cov ⊢
    rcases hw_cov with ⟨z, hzt, hwball⟩
    refine ⟨z, hzt, ?_⟩
    by_contra hne
    exact hδ_ne z z.2 w hwball (Ne.symm hne) hw.2
  -- Total multiplicity `M := ∑ z ∈ hZ_fin.toFinset, analyticOrderNatAt h z` drops strictly by 1
  -- each time we divide by a Blaschke factor! Prove by induction on `N ≥ total multiplicity`.
  have hind : ∀ (N : ℕ) (q : ℂ → ℂ),
      DifferentiableOn ℂ q (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖q z‖ ≤ 1) →
      (∀ ε > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ → 1 - ε < ‖q z‖) →
      (∀ F : Finset ℂ, (∀ z ∈ F, z ∈ ball (0 : ℂ) 1) → (∑ z ∈ F, analyticOrderNatAt q z) ≤ N) →
      ∃ (m : ℕ) (lam : ℂ) (a : Fin m → ℂ),
        ‖lam‖ = 1 ∧ (∀ j, ‖a j‖ < 1) ∧
        ∀ z ∈ ball (0 : ℂ) 1, q z = lam * ∏ j : Fin m, mobiusDisk (a j) z := by
    intro N
    induction N with
    | zero =>
      intro q hq_diff hq_le1 hq_prop hsum0
      have hq_nz : ∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0 := by
        intro z hz hqz
        have hord_pos : 0 < analyticOrderNatAt q z := by
          have hne_top : analyticOrderAt q z ≠ ⊤ := by
            intro htop
            have hfreq : ∃ᶠ w in 𝓝[≠] z, q w = 0 :=
              ((analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds).frequently
            have hall := (hq_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
              analyticOnNhd_const (convex_ball 0 1).isPreconnected hz hfreq
            obtain ⟨r1, hr1, hpr1⟩ := hq_prop (1 / 2) (by norm_num)
            let w : ℂ := (((r1 + 1) / 2 : ℝ) : ℂ)
            have hw1 : w ∈ ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr1.1])]; linarith [hr1.2]
            have hw2 : r1 ≤ ‖w‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hr1.1])]; linarith [hr1.2]
            have hgt := hpr1 w hw1 hw2
            rw [hall hw1, norm_zero] at hgt; linarith
          have hord_ne0 : analyticOrderAt q z ≠ 0 :=
            (hq_diff.analyticAt (isOpen_ball.mem_nhds hz)).analyticOrderAt_ne_zero.mpr hqz
          rw [analyticOrderNatAt]
          exact Nat.pos_of_ne_zero (fun h0 => hord_ne0 ((ENat.toNat_eq_zero.mp h0).resolve_right hne_top))
        have hle0 := hsum0 {z} (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hz)
        simp only [Finset.sum_singleton] at hle0
        omega
      obtain ⟨lam, hlam, hq_eq⟩ := hnonvanish q hq_diff hq_le1 hq_nz hq_prop
      exact ⟨0, lam, Fin.elim0, hlam, fun j => j.elim0, fun z hz => by simpa using hq_eq z hz⟩
    | succ N ih =>
      intro q hq_diff hq_le1 hq_prop hsum_le
      by_cases hex : ∃ a ∈ ball (0 : ℂ) 1, q a = 0
      · rcases hex with ⟨a, ha_ball, hqa⟩
        have ha : ‖a‖ < 1 := mem_ball_zero_iff.mp ha_ball
        have hq_lt1 : ∀ z ∈ ball (0 : ℂ) 1, ‖q z‖ < 1 := fun z hz => by
          refine lt_of_le_of_ne (hq_le1 z hz) fun heq1 => ?_
          have hmax : IsMaxOn (fun w => ‖q w‖) (ball 0 1) z := fun w hw => by
            change ‖q w‖ ≤ ‖q z‖; rw [heq1]; exact hq_le1 w hw
          have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball 0 1).isPreconnected
            isOpen_ball hq_diff hz hmax ha_ball
          have hnorm := congrArg norm hconst
          simp only [Function.const_apply, hqa, norm_zero, heq1] at hnorm
          norm_num at hnorm
        obtain ⟨q₁, hq₁_diff, hfac, hq₁_le1, hq₁_prop⟩ :=
          div_blaschkeFactor_of_zero ha hq_diff hq_lt1 hq_prop hqa
        -- Analytic order drops by 1 at `a` and stays equal at every `z ≠ a`!
        have hsum_q1 : ∀ F : Finset ℂ, (∀ z ∈ F, z ∈ ball (0 : ℂ) 1) →
            (∑ z ∈ F, analyticOrderNatAt q₁ z) ≤ N := by
          intro F hF
          let F' : Finset ℂ := insert a F
          have hF' : ∀ z ∈ F', z ∈ ball (0 : ℂ) 1 := fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | hzF
            · exact ha_ball
            · exact hF z hzF
          have hmb_ord : ∀ z ∈ ball (0 : ℂ) 1,
              analyticOrderAt (mobiusDisk a) z = if z = a then 1 else 0 := by
            intro z hz
            have hmb_ana : AnalyticAt ℂ (mobiusDisk a) z :=
              (differentiableOn_mobiusDisk ha).analyticAt (isOpen_ball.mem_nhds hz)
            by_cases hza : z = a
            · subst z
              simp only [↓reduceIte]
              have hd0 := mobiusDisk_denom_ne_zero ha ha.le
              exact hmb_ana.analyticOrderAt_eq_natCast.mpr
                ⟨fun w => (1 - star a * w)⁻¹,
                  (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv hd0,
                  inv_ne_zero hd0,
                  Filter.Eventually.of_forall fun w => by simp [mobiusDisk, div_eq_mul_inv, smul_eq_mul]⟩
            · simp only [hza, ↓reduceIte]
              exact hmb_ana.analyticOrderAt_eq_zero.mpr (fun h0 => by
                have hd := mobiusDisk_denom_ne_zero ha (mem_ball_zero_iff.mp hz).le
                exact hza (sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hd)))
          have hord_add : ∀ z ∈ ball (0 : ℂ) 1,
              analyticOrderNatAt q z = (if z = a then 1 else 0) + analyticOrderNatAt q₁ z := by
            intro z hz
            have hq_ana := hq_diff.analyticAt (isOpen_ball.mem_nhds hz)
            have hq1_ana := hq₁_diff.analyticAt (isOpen_ball.mem_nhds hz)
            have hmb_ana := (differentiableOn_mobiusDisk ha).analyticAt (isOpen_ball.mem_nhds hz)
            have hev : q =ᶠ[𝓝 z] (mobiusDisk a) * q₁ :=
              Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) (fun w hw => hfac w hw)
            have h1 : analyticOrderAt q z = analyticOrderAt (mobiusDisk a) z + analyticOrderAt q₁ z := by
              rw [analyticOrderAt_congr hev, analyticOrderAt_mul hmb_ana hq1_ana]
            have hq1_ne_top : analyticOrderAt q₁ z ≠ ⊤ := by
              intro htop
              have hfreq : ∃ᶠ w in 𝓝[≠] z, q₁ w = 0 :=
                ((analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds).frequently
              have hall := (hq₁_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
                analyticOnNhd_const (convex_ball 0 1).isPreconnected hz hfreq
              obtain ⟨r1, hr1, hpr1⟩ := hq₁_prop (1 / 2) (by norm_num)
              let w : ℂ := (((r1 + 1) / 2 : ℝ) : ℂ)
              have hw1 : w ∈ ball (0 : ℂ) 1 := by
                rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr1.1])]; linarith [hr1.2]
              have hw2 : r1 ≤ ‖w‖ := by
                rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hr1.1])]; linarith [hr1.2]
              have hgt := hpr1 w hw1 hw2
              rw [hall hw1, norm_zero] at hgt; linarith
            rw [analyticOrderNatAt, analyticOrderNatAt, h1, hmb_ord z hz]
            split_ifs with hza
            · rw [ENat.toNat_add (by simp) hq1_ne_top]; simp
            · simp
          have hsum_F' := hsum_le F' hF'
          have hsum_eq : ∑ z ∈ F', analyticOrderNatAt q z =
              1 + ∑ z ∈ F', analyticOrderNatAt q₁ z := by
            rw [Finset.sum_congr rfl (fun z hz => hord_add z (hF' z hz)), Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_ite_eq' F' a (fun _ => 1), ite_eq_left (Finset.mem_insert_self a F)]
          have hF_le_F' : ∑ z ∈ F, analyticOrderNatAt q₁ z ≤ ∑ z ∈ F', analyticOrderNatAt q₁ z :=
            Finset.sum_le_sum_of_subset (Finset.subset_insert a F)
          omega
        obtain ⟨m, lam, b, hlam, hb, hq₁_eq⟩ := ih q₁ hq₁_diff hq₁_le1 hq₁_prop hsum_q1
        refine ⟨m + 1, lam, Fin.cons a b, hlam, Fin.cases ha hb, fun z hz => ?_⟩
        rw [hfac z hz, hq₁_eq z hz, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring
      · push Not at hex
        obtain ⟨lam, hlam, hq_eq⟩ := hnonvanish q hq_diff hq_le1 hex hq_prop
        exact ⟨0, lam, Fin.elim0, hlam, fun j => j.elim0, fun z hz => by simpa using hq_eq z hz⟩
  -- Apply `hind` with `N := ∑ z ∈ hZ_fin.toFinset, analyticOrderNatAt h z`!
  refine hind (∑ z ∈ hZ_fin.toFinset, analyticOrderNatAt h z) h hh_diff
    (fun z hz => (hh_maps z hz).le) hh_proper (fun F hF => ?_)
  have hsub_sum : ∑ z ∈ F, analyticOrderNatAt h z =
      ∑ z ∈ F.filter (fun z => h z = 0), analyticOrderNatAt h z := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ F) fun z hzF hnot => ?_
    have hhz : h z ≠ 0 := by simpa [Finset.mem_filter, hzF] using hnot
    have h0 : analyticOrderAt h z = 0 :=
      (hh_diff.analyticAt (isOpen_ball.mem_nhds (hF z hzF))).analyticOrderAt_eq_zero.mpr hhz
    simp [analyticOrderNatAt, h0]
  rw [hsub_sum]
  refine Finset.sum_le_sum_of_subset fun z hz => ?_
  have hz' := Finset.mem_filter.mp hz
  exact hZ_fin.mem_toFinset.mpr ⟨hF z hz'.1, hz'.2⟩

def halfDiscUInv (T : ℝ) (u : ℂ) : ℂ :=
  ((T : ℂ) ^ 2 / 2) *
    (Complex.exp (Complex.log (u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ)) / 2) - u)

theorem halfDiscU_bijOn_rhp {T : ℝ} (hT : 0 < T) :
    let H := {W : ℂ | 0 < W.re ∧ ‖W‖ < T}
    DifferentiableOn ℂ (halfDiscU T) H ∧
    DifferentiableOn ℂ (halfDiscUInv T) rightHalfPlane ∧
    BijOn (halfDiscU T) H rightHalfPlane ∧
    (∀ W ∈ H, halfDiscUInv T (halfDiscU T W) = W) ∧
    (∀ u ∈ rightHalfPlane, halfDiscU T (halfDiscUInv T u) = u) := by
  intro H
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hc_pos : 0 < 4 / T ^ 2 := by positivity
  have hslit : ∀ u ∈ rightHalfPlane, u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane :=
    fun u hu => sq_add_pos_mem_slitPlane hu hc_pos
  have hsq : ∀ u ∈ rightHalfPlane,
      Complex.exp (Complex.log (u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ)) / 2) ^ 2 =
        u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ) := fun u hu => by
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log (Complex.slitPlane_ne_zero (hslit u hu))]
  have hroot_re : ∀ u ∈ rightHalfPlane,
      u.re < (Complex.exp (Complex.log (u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ)) / 2)).re := by
    intro u hu
    set D : ℂ := u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ)
    set r : ℂ := Complex.exp (Complex.log D / 2)
    have hr_re_pos : 0 < r.re := by
      have hD_slit : D ∈ Complex.slitPlane := hslit u hu
      have harg_lt : Complex.arg D < Real.pi := by
        refine lt_of_le_of_ne (Complex.arg_le_pi D) fun heq => ?_
        have hneg := Complex.arg_eq_pi_iff.mp heq
        rcases Complex.mem_slitPlane_iff.mp hD_slit with hre | him
        · linarith [hneg.1]
        · exact him hneg.2
      rw [show r = Complex.exp (Complex.log D / 2) from rfl, Complex.exp_re]
      have him : (Complex.log D / 2).im = Complex.arg D / 2 := by simp [Complex.log_im]
      rw [him]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Complex.neg_pi_lt_arg D], by linarith⟩)
    have hr_sq : r ^ 2 = u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ) := hsq u hu
    have hre_eq : r.re ^ 2 - r.im ^ 2 = u.re ^ 2 - u.im ^ 2 + 4 / T ^ 2 := by
      have := congrArg Complex.re hr_sq
      simp only [sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re] at this
      have hTsq : T * T = T ^ 2 := (sq T).symm
      rw [hTsq] at this; linarith
    have him_eq : r.re * r.im = u.re * u.im := by
      have := congrArg Complex.im hr_sq
      simp only [sq, Complex.mul_im, Complex.add_im, Complex.ofReal_im, add_zero] at this; linarith
    have hfact : (r.re ^ 2 - u.re ^ 2) * (r.re ^ 2 + u.im ^ 2) = (4 / T ^ 2) * r.re ^ 2 := by
      linear_combination r.re ^ 2 * hre_eq + (r.re * r.im + u.re * u.im) * him_eq
    have hpos : 0 < r.re ^ 2 - u.re ^ 2 := by
      nlinarith [hfact, sq_pos_of_pos hr_re_pos, sq_nonneg u.im]
    nlinarith [show 0 < u.re from hu]
  have hU_maps : MapsTo (halfDiscU T) H rightHalfPlane := by
    rintro W ⟨hW_re, hW_lt⟩
    have hW_ne : W ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hW_re; linarith
    have hre : (halfDiscU T W).re = W.re * (1 / ‖W‖ ^ 2 - 1 / T ^ 2) := by
      dsimp [halfDiscU]
      rw [one_div, Complex.inv_re, show (T : ℂ) ^ 2 = ((T ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.div_ofReal_re, Complex.normSq_eq_norm_sq]
      ring
    rw [rightHalfPlane, mem_ofPred_eq, hre]
    have hpos : 0 < 1 / ‖W‖ ^ 2 - 1 / T ^ 2 := by
      rw [sub_pos, one_div_lt_one_div (sq_pos_of_pos hT) (sq_pos_of_pos (norm_pos_iff.mpr hW_ne))]
      nlinarith [norm_nonneg W]
    exact mul_pos hW_re hpos
  have hU_diff : DifferentiableOn ℂ (halfDiscU T) H := by
    intro W hW
    have hW_re : 0 < W.re := hW.1
    have hW_ne : W ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hW_re; linarith
    exact ((differentiableWithinAt_const 1).div differentiableWithinAt_id hW_ne).sub
      (differentiableWithinAt_id.div_const _)
  have hInv_diff : DifferentiableOn ℂ (halfDiscUInv T) rightHalfPlane := by
    intro u hu
    have hD_diff : DifferentiableAt ℂ (fun v : ℂ => v ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ)) u := by fun_prop
    have hlog := (Complex.differentiableAt_log (hslit u hu)).comp u hD_diff
    have hexp := (hlog.div_const 2).cexp
    exact ((differentiableAt_const _).mul (hexp.sub differentiableAt_id)).differentiableWithinAt
  have hInv_maps : MapsTo (halfDiscUInv T) rightHalfPlane H := by
    intro u hu
    set r : ℂ := Complex.exp (Complex.log (u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ)) / 2)
    have hr_gt : u.re < r.re := hroot_re u hu
    have hre_pos : 0 < (halfDiscUInv T u).re := by
      have : (halfDiscUInv T u).re = (T ^ 2 / 2) * (r.re - u.re) := by
        simp only [halfDiscUInv, r, Complex.mul_re, Complex.sub_re]
        have h1 : (((T : ℂ) ^ 2 / 2)).re = T ^ 2 / 2 := by norm_cast
        have h2 : (((T : ℂ) ^ 2 / 2)).im = 0 := by norm_cast
        rw [h1, h2]; ring
      rw [this]
      exact mul_pos (by positivity) (by linarith)
    have hnorm_lt : ‖halfDiscUInv T u‖ < T := by
      -- Notice `(r - u) * (r + u) = r² - u² = 4 / T²`, and `‖r - u‖ < ‖r + u‖` because `r.re > 0, u.re > 0`
      -- and `r.im * u.im ≥ 0` (since `r.re * r.im = u.re * u.im` and `r.re, u.re > 0`!)!
      -- Therefore `‖r - u‖² < ‖r - u‖ * ‖r + u‖ = 4 / T²`, so `‖r - u‖ < 2 / T`,
      -- whence `‖(T²/2)(r - u)‖ < T`!!
      have hr_sq : r ^ 2 = u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ) := hsq u hu
      have hprod : (r - u) * (r + u) = ((4 / T ^ 2 : ℝ) : ℂ) := by linear_combination hr_sq
      have him_eq : r.re * r.im = u.re * u.im := by
        have := congrArg Complex.im hr_sq
        simp only [sq, Complex.mul_im, Complex.add_im, Complex.ofReal_im, add_zero] at this; linarith
      have him_nn : 0 ≤ r.im * u.im := by
        have hr_pos : 0 < r.re := lt_trans hu hr_gt
        have : r.re * (r.im * u.im) = u.re * u.im ^ 2 := by linear_combination u.im * him_eq
        nlinarith [sq_nonneg u.im, show 0 < u.re from hu]
      have hlt_sq : ‖r - u‖ ^ 2 < ‖r + u‖ ^ 2 := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
        have hr_pos : 0 < r.re := lt_trans hu hr_gt
        nlinarith [mul_pos hr_pos (show 0 < u.re from hu)]
      have hlt : ‖r - u‖ < ‖r + u‖ := by nlinarith [norm_nonneg (r - u), norm_nonneg (r + u)]
      have hprod_norm : ‖r - u‖ * ‖r + u‖ = 4 / T ^ 2 := by
        rw [← norm_mul, hprod, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      have hru_lt : ‖r - u‖ < 2 / T := by
        have hsq_lt : ‖r - u‖ ^ 2 < (2 / T) ^ 2 := by
          have : (2 / T) ^ 2 = 4 / T ^ 2 := by ring
          nlinarith [norm_nonneg (r - u)]
        nlinarith [norm_nonneg (r - u), show (0 : ℝ) < 2 / T by positivity]
      rw [show halfDiscUInv T u = ((T ^ 2 / 2 : ℝ) : ℂ) * (r - u) by simp [halfDiscUInv, r],
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hposT : 0 < T ^ 2 / 2 := by positivity
      calc (T ^ 2 / 2) * ‖r - u‖ < (T ^ 2 / 2) * (2 / T) := mul_lt_mul_of_pos_left hru_lt hposT
        _ = T := by field_simp [hT.ne']
    exact ⟨hre_pos, hnorm_lt⟩
  have hright : ∀ u ∈ rightHalfPlane, halfDiscU T (halfDiscUInv T u) = u := by
    intro u hu
    set r : ℂ := Complex.exp (Complex.log (u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ)) / 2)
    have hr_sq : r ^ 2 = u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ) := hsq u hu
    have hW_ne : halfDiscUInv T u ≠ 0 := by
      have hre := (hInv_maps hu).1
      intro h0; rw [h0, Complex.zero_re] at hre; linarith
    have hrmu_ne : r - u ≠ 0 := by
      intro h0; apply hW_ne
      change ((T : ℂ) ^ 2 / 2) * (r - u) = 0
      rw [h0, mul_zero]
    have h4T : ((4 / T ^ 2 : ℝ) : ℂ) = 4 / (T : ℂ) ^ 2 := by push_cast; rfl
    rw [h4T] at hr_sq
    dsimp [halfDiscU, halfDiscUInv]
    change 1 / (((T : ℂ) ^ 2 / 2) * (r - u)) - (((T : ℂ) ^ 2 / 2) * (r - u)) / (T : ℂ) ^ 2 = u
    field_simp [hT_ne, hrmu_ne] at hr_sq ⊢
    linear_combination -hr_sq
  have hleft : ∀ W ∈ H, halfDiscUInv T (halfDiscU T W) = W := by
    rintro W ⟨hW_re, hW_lt⟩
    have hW_ne : W ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hW_re; linarith
    set u := halfDiscU T W
    have hu : u ∈ rightHalfPlane := hU_maps ⟨hW_re, hW_lt⟩
    set r : ℂ := Complex.exp (Complex.log (u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ)) / 2)
    have hr_sq : r ^ 2 = (1 / W + W / (T : ℂ) ^ 2) ^ 2 := by
      rw [hsq u hu, show ((4 / T ^ 2 : ℝ) : ℂ) = 4 / (T : ℂ) ^ 2 by push_cast; rfl]
      dsimp [u, halfDiscU]
      field_simp [hT_ne, hW_ne]; ring
    have hsum_re : 0 < (1 / W + W / (T : ℂ) ^ 2).re := by
      rw [Complex.add_re, one_div, Complex.inv_re,
        show (T : ℂ) ^ 2 = ((T ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
      exact add_pos (div_pos hW_re (Complex.normSq_pos.mpr hW_ne)) (div_pos hW_re (sq_pos_of_pos hT))
    have hr_re : 0 < r.re := lt_trans hu (hroot_re u hu)
    have hr_eq : r = 1 / W + W / (T : ℂ) ^ 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr_sq with h1 | h2
      · exact h1
      · exfalso
        have := congrArg Complex.re h2
        simp only [Complex.neg_re] at this
        linarith
    change ((T : ℂ) ^ 2 / 2) * (r - (1 / W - W / (T : ℂ) ^ 2)) = W
    rw [hr_eq]
    field_simp [hT_ne, hW_ne]; ring
  have hbij : BijOn (halfDiscU T) H rightHalfPlane :=
    ⟨hU_maps, fun W₁ hW₁ W₂ hW₂ heq => by rw [← hleft W₁ hW₁, ← hleft W₂ hW₂, heq],
      fun u hu => ⟨halfDiscUInv T u, hInv_maps hu, hright u hu⟩⟩
  exact ⟨hU_diff, hInv_diff, hbij, hleft, hright⟩

theorem hasNoHoles_halfDisc_preimage_component {U_s : Set ℂ} (hUs : HasNoHoles U_s)
    {W : ℂ → ℂ} (hW_diff : DifferentiableOn ℂ W U_s) {T : ℝ} (_hT : 0 < T)
    {c : ℂ} (hc_Us : c ∈ U_s) (hc_re : 0 < (W c).re) (hc_norm : ‖W c‖ < T) :
    HasNoHoles (connectedComponentIn {z ∈ U_s | 0 < (W z).re ∧ ‖W z‖ < T} c) := by
  set S : Set ℂ := {z ∈ U_s | 0 < (W z).re ∧ ‖W z‖ < T}
  set V : Set ℂ := connectedComponentIn S c
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzUs, hzre, hznorm⟩
    have hcont : ContinuousAt W z := (hW_diff.differentiableAt (hUs.1.mem_nhds hzUs)).continuousAt
    have hopenW : IsOpen {w : ℂ | 0 < w.re ∧ ‖w‖ < T} := by
      have hpositive : IsOpen {w : ℂ | (0 : ℝ) < w.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have hsmall : IsOpen {w : ℂ | ‖w‖ < T} :=
        isOpen_lt continuous_norm continuous_const
      exact hpositive.inter hsmall
    exact Filter.inter_mem (hUs.1.mem_nhds hzUs) (hcont.preimage_mem_nhds (hopenW.mem_nhds ⟨hzre, hznorm⟩))
  have hV_open : IsOpen V := hS_open.connectedComponentIn
  have hV_conn : IsConnected V := ⟨⟨c, mem_connectedComponentIn ⟨hc_Us, hc_re, hc_norm⟩⟩, isPreconnected_connectedComponentIn⟩
  refine ⟨hV_open, hV_conn, fun Ω hΩ_open hΩ_conn hΩ_bdd hΩ_front => ?_⟩
  -- Since `frontier Ω ⊆ V ⊆ U_s` and `U_s` has no holes, `Ω ⊆ U_s`!
  have hΩ_Us : Ω ⊆ U_s := hUs.2.2 Ω hΩ_open hΩ_conn hΩ_bdd (hΩ_front.trans (connectedComponentIn_subset S c |>.trans (fun _ h => h.1)))
  -- Moreover `closure Ω = Ω ∪ frontier Ω ⊆ U_s`, so `W` and `exp (-W)` are `DiffContOnCl` on `Ω`!
  have hcl_Us : closure Ω ⊆ U_s := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact hΩ_Us hxΩ
    · exact (connectedComponentIn_subset S c (hΩ_front ⟨hx, by rwa [hΩ_open.interior_eq]⟩)).1
  have hfront_ne : (frontier Ω).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hΩ_closed : IsClosed Ω := by
      rw [← closure_eq_iff_isClosed]
      refine Subset.antisymm (fun x hx => ?_) subset_closure
      by_contra hxΩ
      have hxfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ_open.interior_eq]⟩
      rw [hempty] at hxfr; exact hxfr
    have hclopen : IsClopen Ω := ⟨hΩ_closed, hΩ_open⟩
    have hΩ_univ : Ω = univ := isClopen_iff.mp hclopen |>.resolve_left hΩ_conn.nonempty.ne_empty
    obtain ⟨M, hM⟩ := hΩ_bdd.subset_closedBall (0 : ℂ)
    have hle := mem_closedBall_zero_iff.mp (hM (by rw [hΩ_univ]; trivial : ((max M 0 + 1 : ℝ) : ℂ) ∈ Ω))
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
    linarith [le_max_left M 0]
  have hfront_comp : IsCompact (frontier Ω) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure).of_isClosed_subset isClosed_frontier frontier_subset_closure
  -- Max modulus on `W` gives `‖W z‖ < T` on `Ω`; max modulus on `exp (-W)` gives `(W z).re > 0` on `Ω`!
  have hW_cl : DiffContOnCl ℂ W Ω := ⟨hW_diff.mono hΩ_Us, hW_diff.continuousOn.mono hcl_Us⟩
  have hexp_cl : DiffContOnCl ℂ (fun z => Complex.exp (-W z)) Ω :=
    ⟨(hW_diff.mono hΩ_Us).neg.cexp, (hW_diff.mono hcl_Us).neg.cexp.continuousOn⟩
  obtain ⟨z₁, hz₁, hmax1⟩ := hfront_comp.exists_isMaxOn hfront_ne
    (continuous_norm.comp_continuousOn (hW_diff.continuousOn.mono (frontier_subset_closure.trans hcl_Us)))
  obtain ⟨z₂, hz₂, hmax2⟩ := hfront_comp.exists_isMaxOn hfront_ne
    (continuous_norm.comp_continuousOn (((hW_diff.mono hcl_Us).neg.cexp).continuousOn.mono frontier_subset_closure))
  have hz₁_lt : ‖W z₁‖ < T := (connectedComponentIn_subset S c (hΩ_front hz₁)).2.2
  have hz₂_lt : ‖Complex.exp (-W z₂)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]
    linarith [(connectedComponentIn_subset S c (hΩ_front hz₂)).2.1]
  have hΩ_S : Ω ⊆ S := fun z hz => by
    refine ⟨hΩ_Us hz, ?_, ?_⟩
    · have hle := Complex.norm_le_of_forall_mem_frontier_norm_le hΩ_bdd hexp_cl
        (fun u hu => hmax2 hu) (subset_closure hz)
      have hlt : Real.exp (-(W z).re) < 1 := by
        simpa [Complex.norm_exp, Complex.neg_re] using lt_of_le_of_lt hle hz₂_lt
      linarith [Real.exp_lt_one_iff.mp hlt]
    · exact lt_of_le_of_lt (Complex.norm_le_of_forall_mem_frontier_norm_le hΩ_bdd hW_cl
        (fun u hu => hmax1 hu) (subset_closure hz)) hz₁_lt
  have hΩV_conn : IsPreconnected (Ω ∪ V) := by
    have hΩ_cl : IsPreconnected (Ω ∪ {z₁}) :=
      hΩ_conn.isPreconnected.subset_closure subset_union_left
        (union_subset subset_closure (singleton_subset_iff.mpr (frontier_subset_closure hz₁)))
    have h1 := hΩ_cl.union z₁ (Or.inr rfl) (hΩ_front hz₁) hV_conn.isPreconnected
    have heq : (Ω ∪ {z₁}) ∪ V = Ω ∪ V := by
      ext x; constructor
      · rintro ((hx | rfl) | hx)
        · exact Or.inl hx
        · exact Or.inr (hΩ_front hz₁)
        · exact Or.inr hx
      · rintro (hx | hx)
        · exact Or.inl (Or.inl hx)
        · exact Or.inr hx
    rwa [heq] at h1
  exact subset_union_left.trans
    (hΩV_conn.subset_connectedComponentIn (Or.inr (mem_connectedComponentIn ⟨hc_Us, hc_re, hc_norm⟩))
      (union_subset hΩ_S (connectedComponentIn_subset S c)))

end DualSmale.Proofs
end
end


section

/-
Copyright (C) Dave Goel 2026–now.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from v1.11, lean/DualSmale/Proofs/BlaschkeSharp.lean.
This version selects dependencies, reorganizes declarations and updates them for version 4.36.
-/

noncomputable section

namespace DualSmale.Proofs
open DualSmale Polynomial Filter Set
open scoped Topology BigOperators Classical

theorem lemma_2_3_blaschke_critical_product {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (lam : ℂ) (hlam : ‖lam‖ = 1) (a : ι → ℂ) (ha : ∀ k ∈ S, ‖a k‖ < 1)
    (hB0 : (lam * ∏ k ∈ S, ((0 : ℂ) - a k) / (1 - star (a k) * 0)) = 0)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (γ : ℝ → ℂ) (hγ_cont : ContinuousOn γ (Set.Ico 0 1))
    (_hγ_ball : ∀ t ∈ Set.Ico (0 : ℝ) 1, γ t ∈ Metric.ball (0 : ℂ) 1)
    (hγ0 : γ 0 = 0)
    (hγ_val : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      (lam * ∏ k ∈ S, (γ t - a k) / (1 - star (a k) * γ t)) = (t : ℂ) * (σ : ℂ))
    (c : ℂ) (hc_ball : c ∈ Metric.ball (0 : ℂ) 1)
    (hγ_lim : Tendsto γ (𝓝[<] 1) (𝓝 c))
    (hc_crit : deriv (fun z => lam * ∏ k ∈ S, (z - a k) / (1 - star (a k) * z)) c = 0) :
    let B : ℂ → ℂ := fun z => lam * ∏ k ∈ S, (z - a k) / (1 - star (a k) * z)
    ∃ (m : ℕ) (u : Fin m → ℂ) (q : ℂ → ℂ),
      (∀ j, ‖u j‖ < 1) ∧
      DifferentiableOn ℂ q (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, q z ≠ 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        deriv B z = (∏ j : Fin m, (z - u j) / (1 - star (u j) * z)) * q z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv B z = 0 ↔ ∃ j, u j = z) ∧
      (∏ j : Fin m, ‖u j‖) ≤ Real.sqrt σ ∧
      (∏ j : Fin m, ‖u j‖ ^ 2) ≤ σ := by
  dsimp only
  set B : ℂ → ℂ := fun z => lam * ∏ k ∈ S, (z - a k) / (1 - star (a k) * z)
  set PB : ℂ[X] := C lam * ∏ k ∈ S, (X - C (a k))
  set QB : ℂ[X] := ∏ k ∈ S, (1 - C (star (a k)) * X)
  obtain ⟨hQB_ne, hB_rat, hB'_rat⟩ := blaschke_rational_repr S lam a ha
  change ∀ z ∈ Metric.closedBall (0 : ℂ) 1, QB.eval z ≠ 0 at hQB_ne
  change ∀ z ∈ Metric.closedBall (0 : ℂ) 1, B z = PB.eval z / QB.eval z at hB_rat
  change ∀ z ∈ Metric.closedBall (0 : ℂ) 1, deriv B z = (PB.derivative * QB - PB * QB.derivative).eval z / (QB.eval z) ^ 2 at hB'_rat
  change B 0 = 0 at hB0
  change ∀ t ∈ Set.Ico (0 : ℝ) 1, B (γ t) = (t : ℂ) * (σ : ℂ) at hγ_val
  obtain ⟨RB, hRB1, hB_den⟩ := exists_radius_gt_one_blaschke S a ha
  have hB_diff_R : DifferentiableOn ℂ B (Metric.ball 0 RB) :=
    blaschke_differentiableOn_ball S lam a hB_den
  have hB_diff : DifferentiableOn ℂ B (Metric.ball 0 1) :=
    hB_diff_R.mono (Metric.ball_subset_ball (le_of_lt hRB1))
  have hB_maps : MapsTo B (Metric.ball 0 1) (Metric.closedBall 0 1) := fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact blaschke_norm_le_one S lam hlam a ha hz
  -- Step 1: Prove `‖deriv B 0‖ ≤ 2 r / (1 + r²)` where `r = √σ`
  set r : ℝ := Real.sqrt σ
  have hr0 : 0 < r := Real.sqrt_pos.mpr hσ0
  have hr1 : r < 1 := by
    have : Real.sqrt σ < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt hσ0) hσ1
    simpa [r] using this
  have hr_sq : r ^ 2 = σ := Real.sq_sqrt (le_of_lt hσ0)
  have hderiv0_le : ‖deriv B 0‖ ≤ 2 * r / (1 + r ^ 2) := by
    by_contra hgt
    push Not at hgt
    -- Apply `lemma_2_3_blaschke_schwarz_pick_lower` to `g = dslope B 0`
    set g : ℂ → ℂ := dslope B 0
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
      (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).mpr hB_diff
    have hg_maps : MapsTo g (Metric.ball 0 1) (Metric.closedBall 0 1) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      have hle := Complex.norm_dslope_le_div_of_mapsTo_ball hB_diff (by simpa [hB0] using hB_maps) hz
      simpa [g] using hle
    have hg0 : g 0 = deriv B 0 := dslope_same B 0
    have hsp := lemma_2_3_blaschke_schwarz_pick_lower g hg_diff hg_maps r hr0 hr1 (by rwa [hg0])
    have hB_eq_zg : ∀ z : ℂ, B z = z * g z := fun z => by
      by_cases hz0 : z = 0
      · simp [hz0, hB0]
      · simp [g, dslope_of_ne _ hz0, slope_def_field, hB0, mul_div_cancel₀ _ hz0]
    have hB_sph_gt : ∀ z ∈ Metric.sphere (0 : ℂ) r, σ < ‖B z‖ := by
      intro z hz
      rw [hB_eq_zg z, ← hr_sq]
      exact hsp.2 z hz
    -- Uniform margin `2 * ε` on `sphere 0 r`
    have hB_cont_sph : ContinuousOn (fun z => ‖B z‖) (Metric.sphere 0 r) :=
      (hB_diff.continuousOn.mono (Metric.sphere_subset_closedBall.trans
        (Metric.closedBall_subset_ball hr1))).norm
    obtain ⟨zmin, hzmin_sph, hzmin⟩ :=
      (isCompact_sphere (0 : ℂ) r).exists_isMinOn (NormedSpace.sphere_nonempty.mpr (le_of_lt hr0)) hB_cont_sph
    set ε : ℝ := (‖B zmin‖ - σ) / 2
    have hε_pos : 0 < ε := half_pos (sub_pos.mpr (hB_sph_gt zmin hzmin_sph))
    have hB_sph_margin : ∀ z ∈ Metric.sphere (0 : ℂ) r, σ + 2 * ε ≤ ‖B z‖ := by
      intro z hz
      have hle : ‖B zmin‖ ≤ ‖B z‖ := hzmin hz
      dsimp [ε]
      linarith
    -- Continuous/Lipschitz integer-valued root counter via `circleIntegral` on `ball 0 (σ + ε)`
    have hB'_cont_sph : ContinuousOn (fun z => ‖deriv B z‖) (Metric.sphere 0 r) :=
      (((hB_diff_R.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn).mono
        (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball (lt_trans hr1 hRB1)))).norm
    obtain ⟨zmax, _, hzmax⟩ :=
      (isCompact_sphere (0 : ℂ) r).exists_isMaxOn (NormedSpace.sphere_nonempty.mpr (le_of_lt hr0)) hB'_cont_sph
    set M : ℝ := ‖deriv B zmax‖
    have hM_nn : 0 ≤ M := norm_nonneg _
    have hB'_le_M : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖deriv B z‖ ≤ M := fun z hz => hzmax hz
    set Pw : ℂ → ℂ[X] := fun w => PB - C w * QB
    have hPw_count : ∀ w ∈ Metric.ball (0 : ℂ) (σ + ε),
        (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, r), deriv B z / (B z - w)) =
          (((Pw w).roots.filter (fun α => ‖α‖ < r)).card : ℂ) := by
      intro w hw
      have hw_lt : ‖w‖ < σ + ε := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hBw_ne : ∀ z ∈ Metric.sphere (0 : ℂ) r, B z - w ≠ 0 := by
        intro z hz h0
        have heq : B z = w := sub_eq_zero.mp h0
        have := hB_sph_margin z hz
        rw [heq] at this
        linarith
      have hPw_ne_sph : ∀ z ∈ Metric.sphere (0 : ℂ) r, (Pw w).eval z ≠ 0 := by
        intro z hz h0
        have hz_cb : z ∈ Metric.closedBall (0 : ℂ) 1 :=
          Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall (le_of_lt hr1)) hz
        have h1 : B z - w = (Pw w).eval z / QB.eval z := by
          rw [hB_rat z hz_cb]
          dsimp [Pw]
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
          field_simp [hQB_ne z hz_cb]
        exact hBw_ne z hz (by rw [h1, h0, zero_div])
      have hPw_ne : Pw w ≠ 0 := by
        intro h0
        have hz₀ : ((r : ℂ)) ∈ Metric.sphere (0 : ℂ) r := by
          rw [Metric.mem_sphere, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr0)]
        exact hPw_ne_sph (r : ℂ) hz₀ (by rw [h0, Polynomial.eval_zero])
      have hQB_poly_ne : QB ≠ 0 := by
        intro h0
        exact hQB_ne 0 (Metric.mem_closedBall_self zero_le_one) (by rw [h0, Polynomial.eval_zero])
      have hintegrand : ∀ z ∈ Metric.sphere (0 : ℂ) r,
          deriv B z / (B z - w) =
            ((Pw w).roots.map (fun α => (z - α)⁻¹)).sum -
              (QB.roots.map (fun β => (z - β)⁻¹)).sum := by
        intro z hz
        have hz_cb : z ∈ Metric.closedBall (0 : ℂ) 1 :=
          Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall (le_of_lt hr1)) hz
        have hlog1 := poly_logderiv_eq_sum_roots (Pw w) hPw_ne z (hPw_ne_sph z hz)
        have hlog2 := poly_logderiv_eq_sum_roots QB hQB_poly_ne z (hQB_ne z hz_cb)
        rw [← hlog1, ← hlog2, hB_rat z hz_cb, hB'_rat z hz_cb]
        have hQ_ne := hQB_ne z hz_cb
        have hP_ne := hPw_ne_sph z hz
        have hPw_eval : (Pw w).eval z = PB.eval z - w * QB.eval z := by simp [Pw]
        have hPw'_eval : (Pw w).derivative.eval z =
            PB.derivative.eval z - w * QB.derivative.eval z := by
          simp [Pw, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C]
        rw [hPw_eval] at hP_ne
        have hP_ne' : PB.eval z - QB.eval z * w ≠ 0 := by rwa [mul_comm (QB.eval z) w]
        rw [hPw_eval, hPw'_eval]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul]
        field_simp [hQ_ne, hP_ne, hP_ne']
        ring
      have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact_mod_cast Real.pi_ne_zero
      -- Helper: integrability & integral of sum of `(z - α)⁻¹` over `C(0, r)`
      have hci_ms : ∀ s : Multiset ℂ, (∀ α ∈ s, ‖α‖ ≠ r) →
          CircleIntegrable (fun z : ℂ => (s.map (fun α => (z - α)⁻¹)).sum) 0 r := by
        intro s hs_ne
        refine ContinuousOn.circleIntegrable (le_of_lt hr0) ?_
        revert hs_ne
        induction s using Multiset.induction_on with
        | empty =>
          intro _; simpa using continuousOn_const
        | @cons β t iht =>
          intro hs_ne
          have hβ_ne : ‖β‖ ≠ r := hs_ne β (Multiset.mem_cons_self β t)
          have ht_ne : ∀ γ ∈ t, ‖γ‖ ≠ r := fun γ hγ => hs_ne γ (Multiset.mem_cons_of_mem hγ)
          have hcβ : ContinuousOn (fun z : ℂ => (z - β)⁻¹) (Metric.sphere 0 r) := by
            refine (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz h0 => ?_)
            have hzb : z = β := sub_eq_zero.mp h0
            have hz_r : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
            rw [hzb] at hz_r
            exact hβ_ne hz_r
          simpa [Multiset.map_cons, Multiset.sum_cons] using hcβ.fun_add (iht ht_ne)
      have hint_multiset : ∀ s : Multiset ℂ, (∀ α ∈ s, ‖α‖ ≠ r) →
          (∮ z in C(0, r), (s.map (fun α => (z - α)⁻¹)).sum) =
            (2 * Real.pi * Complex.I) * (((s.filter (fun α => ‖α‖ < r)).card : ℂ)) := by
        intro s
        induction s using Multiset.induction_on with
        | empty =>
          intro _
          simp [circleIntegral]
        | @cons α s ih =>
          intro hne
          have hα_ne : ‖α‖ ≠ r := hne α (Multiset.mem_cons_self α s)
          have hs_ne : ∀ β ∈ s, ‖β‖ ≠ r := fun β hβ => hne β (Multiset.mem_cons_of_mem hβ)
          have hci1 : CircleIntegrable (fun z : ℂ => (z - α)⁻¹) 0 r := by
            refine ContinuousOn.circleIntegrable (le_of_lt hr0) ?_
            refine continuousOn_id.sub continuousOn_const |>.inv₀ (fun z hz => ?_)
            intro h0
            have hza : z = α := sub_eq_zero.mp h0
            have hz_r : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
            rw [hza] at hz_r
            exact hα_ne hz_r
          have hci2 : CircleIntegrable (fun z : ℂ => (s.map (fun β => (z - β)⁻¹)).sum) 0 r :=
            hci_ms s hs_ne
          have hcongr_add :
              (∮ z in C(0, r), ((α ::ₘ s).map (fun β => (z - β)⁻¹)).sum) =
                (∮ z in C(0, r), (z - α)⁻¹) +
                  (∮ z in C(0, r), (s.map (fun β => (z - β)⁻¹)).sum) := by
            simpa [Multiset.map_cons, Multiset.sum_cons] using circleIntegral.integral_add hci1 hci2
          rw [hcongr_add, ih hs_ne, Multiset.filter_cons]
          by_cases hlt : ‖α‖ < r
          · rw [ite_eq_left hlt, Multiset.card_add, Multiset.card_singleton]
            have hball : α ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball, dist_zero_right] using hlt
            rw [circleIntegral.integral_sub_inv_of_mem_ball hball]
            push_cast
            ring
          · rw [ite_eq_right hlt, zero_add]
            have hgt : r < ‖α‖ := lt_of_le_of_ne (not_lt.mp hlt) hα_ne.symm
            have hdiff_cb : DifferentiableOn ℂ (fun z : ℂ => (z - α)⁻¹) (Metric.closedBall 0 r) := by
              refine (differentiableOn_id.sub (differentiableOn_const α)).inv (fun z hz h0 => ?_)
              have hza : z = α := sub_eq_zero.mp h0
              have hz_le : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
              rw [hza] at hz_le
              linarith
            have hzero : (∮ z in C(0, r), (z - α)⁻¹) = 0 :=
              (hdiff_cb.mono Metric.closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero
                (le_of_lt hr0)
            rw [hzero, zero_add]
      have hPw_roots_ne : ∀ α ∈ (Pw w).roots, ‖α‖ ≠ r := by
        intro α hα heq
        have hsph : α ∈ Metric.sphere (0 : ℂ) r := by simpa [Metric.mem_sphere, dist_zero_right] using heq
        exact hPw_ne_sph α hsph ((Polynomial.mem_roots hPw_ne).mp hα)
      have hQB_roots_gt : ∀ β ∈ QB.roots, r < ‖β‖ := by
        intro β hβ
        by_contra hle
        push Not at hle
        have hcb : β ∈ Metric.closedBall (0 : ℂ) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right]; linarith
        exact hQB_ne β hcb ((Polynomial.mem_roots hQB_poly_ne).mp hβ)
      have hQB_filter_empty : QB.roots.filter (fun β => ‖β‖ < r) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro β hβ
        exact not_lt.mpr (le_of_lt (hQB_roots_gt β hβ))
      have hci_P : CircleIntegrable (fun z : ℂ => ((Pw w).roots.map (fun α => (z - α)⁻¹)).sum) 0 r :=
        hci_ms (Pw w).roots hPw_roots_ne
      have hci_Q : CircleIntegrable (fun z : ℂ => (QB.roots.map (fun β => (z - β)⁻¹)).sum) 0 r :=
        hci_ms QB.roots (fun β hβ => ne_of_gt (hQB_roots_gt β hβ))
      have hint_eq : (∮ z in C(0, r), deriv B z / (B z - w)) =
          (∮ z in C(0, r), ((Pw w).roots.map (fun α => (z - α)⁻¹)).sum) -
            (∮ z in C(0, r), (QB.roots.map (fun β => (z - β)⁻¹)).sum) := by
        rw [← circleIntegral.integral_sub hci_P hci_Q]
        exact circleIntegral.integral_congr (le_of_lt hr0) hintegrand
      rw [hint_eq, hint_multiset _ hPw_roots_ne,
        hint_multiset _ (fun β hβ => ne_of_gt (hQB_roots_gt β hβ)), hQB_filter_empty]
      simp only [Multiset.card_zero, Nat.cast_zero, mul_zero, sub_zero]
      field_simp [h2pi_ne]
    -- Lipschitz estimate on the root count along `[0, σ]`
    set Nnat : ℂ → ℕ := fun w => ((Pw w).roots.filter (fun α => ‖α‖ < r)).card
    have hLip : ∀ w₁ ∈ Metric.ball (0 : ℂ) (σ + ε), ∀ w₂ ∈ Metric.ball (0 : ℂ) (σ + ε),
        ‖(Nnat w₁ : ℂ) - (Nnat w₂ : ℂ)‖ ≤ (r * M / ε ^ 2) * ‖w₁ - w₂‖ := by
      intro w₁ hw₁ w₂ hw₂
      rw [← hPw_count w₁ hw₁, ← hPw_count w₂ hw₂, ← mul_sub]
      have hci : ∀ w ∈ Metric.ball (0 : ℂ) (σ + ε),
          CircleIntegrable (fun z => deriv B z / (B z - w)) 0 r := by
        intro w hw
        refine ContinuousOn.circleIntegrable (le_of_lt hr0) ?_
        have hw_lt : ‖w‖ < σ + ε := by simpa [Metric.mem_ball, dist_zero_right] using hw
        refine (((hB_diff_R.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn).mono
          (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball (lt_trans hr1 hRB1)))).div
          ((hB_diff.continuousOn.mono (Metric.sphere_subset_closedBall.trans
            (Metric.closedBall_subset_ball hr1))).sub continuousOn_const) ?_
        intro z hz h0
        have heq : B z = w := sub_eq_zero.mp h0
        have := hB_sph_margin z hz
        rw [heq] at this
        linarith
      rw [← circleIntegral.integral_sub (hci w₁ hw₁) (hci w₂ hw₂)]
      have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) r,
          ‖deriv B z / (B z - w₁) - deriv B z / (B z - w₂)‖ ≤ M / ε ^ 2 * ‖w₁ - w₂‖ := by
        intro z hz
        have hw₁_lt : ‖w₁‖ < σ + ε := by simpa [Metric.mem_ball, dist_zero_right] using hw₁
        have hw₂_lt : ‖w₂‖ < σ + ε := by simpa [Metric.mem_ball, dist_zero_right] using hw₂
        have hm := hB_sph_margin z hz
        have h1 : ε ≤ ‖B z - w₁‖ := by
          have := norm_sub_norm_le (B z) w₁
          linarith
        have h2 : ε ≤ ‖B z - w₂‖ := by
          have := norm_sub_norm_le (B z) w₂
          linarith
        have hne1 : B z - w₁ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hε_pos h1)
        have hne2 : B z - w₂ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hε_pos h2)
        have hid : deriv B z / (B z - w₁) - deriv B z / (B z - w₂) =
            deriv B z * (w₁ - w₂) / ((B z - w₁) * (B z - w₂)) := by
          field_simp [hne1, hne2]; ring
        rw [hid, norm_div, norm_mul, norm_mul]
        have hden_ge : ε ^ 2 ≤ ‖B z - w₁‖ * ‖B z - w₂‖ := by nlinarith
        calc
          ‖deriv B z‖ * ‖w₁ - w₂‖ / (‖B z - w₁‖ * ‖B z - w₂‖)
              ≤ M * ‖w₁ - w₂‖ / (ε ^ 2) := by
                refine div_le_div₀ (mul_nonneg hM_nn (norm_nonneg _))
                  (mul_le_mul_of_nonneg_right (hB'_le_M z hz) (norm_nonneg _))
                  (sq_pos_of_pos hε_pos) hden_ge
          _ = M / ε ^ 2 * ‖w₁ - w₂‖ := by ring
      have hint_le := circleIntegral.norm_integral_le_of_norm_le_const (le_of_lt hr0) hbound
      rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt Real.pi_pos), Complex.norm_I, mul_one]
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      calc
        (2 * Real.pi)⁻¹ * ‖∮ z in C(0, r), (deriv B z / (B z - w₁) - deriv B z / (B z - w₂))‖
            ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * (M / ε ^ 2 * ‖w₁ - w₂‖)) :=
              mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (le_of_lt h2pi_pos))
        _ = r * M / ε ^ 2 * ‖w₁ - w₂‖ := by field_simp [ne_of_gt h2pi_pos]
    -- Step from `0` to `σ` in `K` equal increments so `Nnat σ = Nnat 0`
    obtain ⟨K, hK⟩ := exists_nat_gt ((r * M / ε ^ 2) * σ + 1)
    have hK_pos : 0 < K := by
      have hpos : 0 < (r * M / ε ^ 2) * σ + 1 := by positivity
      exact_mod_cast lt_trans hpos hK
    have hstep_eq : ∀ j : ℕ, j ≤ K → Nnat (((j : ℝ) / (K : ℝ) * σ : ℝ) : ℂ) = Nnat 0 := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hprev := ih (Nat.le_of_succ_le hj)
        set w1 : ℂ := ((((j + 1 : ℕ) : ℝ) / (K : ℝ) * σ : ℝ) : ℂ)
        set w0 : ℂ := (((j : ℝ) / (K : ℝ) * σ : ℝ) : ℂ)
        have hw1_ball : w1 ∈ Metric.ball (0 : ℂ) (σ + ε) := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          have hjK : ((j + 1 : ℕ) : ℝ) / (K : ℝ) ≤ 1 :=
            (div_le_one (by exact_mod_cast hK_pos)).mpr (by exact_mod_cast hj)
          nlinarith [hσ0, hε_pos]
        have hw0_ball : w0 ∈ Metric.ball (0 : ℂ) (σ + ε) := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          have hjK : (j : ℝ) / (K : ℝ) ≤ 1 :=
            (div_le_one (by exact_mod_cast hK_pos)).mpr (by exact_mod_cast Nat.le_of_succ_le hj)
          nlinarith [hσ0, hε_pos]
        have hdiff_norm : ‖w1 - w0‖ = σ / (K : ℝ) := by
          have hsub : w1 - w0 = (((σ / (K : ℝ) : ℝ)) : ℂ) := by
            dsimp [w1, w0]
            rw [← Complex.ofReal_sub]
            congr 1
            push_cast
            field_simp [ne_of_gt (show (0 : ℝ) < (K : ℝ) by exact_mod_cast hK_pos)]
            ring
          rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hlt1 : ‖(Nnat w1 : ℂ) - (Nnat w0 : ℂ)‖ < 1 := by
          have h1 := hLip w1 hw1_ball w0 hw0_ball
          rw [hdiff_norm] at h1
          have hK_real : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
          have h2 : (r * M / ε ^ 2) * (σ / (K : ℝ)) < 1 := by
            rw [show (r * M / ε ^ 2) * (σ / (K : ℝ)) = ((r * M / ε ^ 2) * σ) / (K : ℝ) by ring,
              div_lt_one hK_real]
            linarith
          linarith
        have heq_nat : Nnat w1 = Nnat w0 := by
          have hreal : |((Nnat w1 : ℝ) - (Nnat w0 : ℝ))| < 1 := by
            rwa [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs] at hlt1
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt'
          · have h1 : (Nnat w1 : ℝ) + 1 ≤ (Nnat w0 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            rw [abs_of_neg (by linarith)] at hreal
            linarith
          · have h1 : (Nnat w0 : ℝ) + 1 ≤ (Nnat w1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt'
            rw [abs_of_pos (by linarith)] at hreal
            linarith
        exact heq_nat.trans hprev
    have hNσ_eq_N0 : Nnat (σ : ℂ) = Nnat 0 := by
      have h := hstep_eq K le_rfl
      have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hK_pos
      simpa [div_self hK_ne, one_mul] using h
    -- Compute `Nnat 0 = 1`
    have hN0_eq1 : Nnat 0 = 1 := by
      dsimp [Nnat, Pw]
      simp only [map_zero, zero_mul, sub_zero]
      have hPB_ne : PB ≠ 0 := by
        intro h0
        have h1 : B zmin = 0 := by
          rw [hB_rat zmin (Metric.sphere_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (le_of_lt hr1)) hzmin_sph), h0,
            Polynomial.eval_zero, zero_div]
        have := hB_sph_gt zmin hzmin_sph
        rw [h1, norm_zero] at this
        linarith
      have hPB0 : PB.eval 0 = 0 := by
        have h1 := hB_rat 0 (Metric.mem_closedBall_self zero_le_one)
        rw [hB0] at h1
        exact (div_eq_zero_iff.mp h1.symm).resolve_right (hQB_ne 0 (Metric.mem_closedBall_self zero_le_one))
      have hPB'0_ne : PB.derivative.eval 0 ≠ 0 := by
        intro h0
        have hd0 := hB'_rat 0 (Metric.mem_closedBall_self zero_le_one)
        have hNB0 : (PB.derivative * QB - PB * QB.derivative).eval 0 = 0 := by
          simp [h0, hPB0]
        rw [hNB0, zero_div] at hd0
        have hpos : 0 < 2 * r / (1 + r ^ 2) := by positivity
        rw [hd0, norm_zero] at hgt
        linarith
      have honly0 : ∀ α ∈ PB.roots.filter (fun α => ‖α‖ < r), α = 0 := by
        intro α hα
        rcases Multiset.mem_filter.mp hα with ⟨hroot, hlt⟩
        have hα_cb : α ∈ Metric.closedBall (0 : ℂ) r := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_lt hlt
        have hα_cb1 : α ∈ Metric.closedBall (0 : ℂ) 1 :=
          Metric.closedBall_subset_closedBall (le_of_lt hr1) hα_cb
        have hBα : B α = 0 := by
          rw [hB_rat α hα_cb1, (Polynomial.mem_roots hPB_ne).mp hroot, zero_div]
        rw [hB_eq_zg α, mul_eq_zero] at hBα
        exact hBα.resolve_right (hsp.1 α hα_cb).2
      have hcount0_eq1 : PB.roots.count 0 = 1 := by
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hPB0
        have hq_ne : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hPB_ne hq
        have hq0_ne : q.eval 0 ≠ 0 := by
          intro h0
          have hd := congr_arg (fun p => p.derivative.eval 0) hq
          simp [Polynomial.derivative_mul, h0] at hd
          exact hPB'0_ne hd
        rw [hq, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 0) hq_ne),
          Polynomial.roots_X_sub_C, Multiset.count_add, Multiset.count_singleton_self]
        have hq_count0 : q.roots.count 0 = 0 :=
          Multiset.count_eq_zero.mpr (fun hmem => hq0_ne ((Polynomial.mem_roots hq_ne).mp hmem))
        omega
      have hfilt_eq : PB.roots.filter (fun α => ‖α‖ < r) = {0} := by
        ext α
        by_cases hα0 : α = 0
        · subst hα0
          rw [Multiset.count_filter_of_pos (by simpa using hr0), hcount0_eq1,
            Multiset.count_singleton_self]
        · rw [Multiset.count_singleton, ite_eq_right hα0, Multiset.count_eq_zero]
          intro hmem
          exact hα0 (honly0 α hmem)
      rw [hfilt_eq, Multiset.card_singleton]
    -- Meanwhile, radial lift `γ` stays inside `ball 0 r`, so `c ∈ ball 0 r` is a double root of `Pw σ`!
    have hγ_stay : ∀ t ∈ Set.Ico (0 : ℝ) 1, γ t ∈ Metric.ball (0 : ℂ) r := by
      have hconn : IsConnected (γ '' Set.Ico (0 : ℝ) 1) :=
        (isConnected_Ico zero_lt_one).image γ hγ_cont
      set U₁ : Set ℂ := Metric.ball 0 r
      set U₂ : Set ℂ := (Metric.closedBall 0 r)ᶜ
      have hcov : γ '' Set.Ico (0 : ℝ) 1 ⊆ U₁ ∪ U₂ := by
        rintro _ ⟨t, ht, rfl⟩
        by_cases hlt : ‖γ t‖ < r
        · exact Or.inl (by simpa [U₁, Metric.mem_ball, dist_zero_right] using hlt)
        · right
          dsimp [U₂]
          rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right]
          intro hle
          have hsph : γ t ∈ Metric.sphere (0 : ℂ) r := by
            rw [Metric.mem_sphere, dist_zero_right]; linarith
          have hgt_B := hB_sph_gt (γ t) hsph
          have hval : ‖B (γ t)‖ = t * σ := by
            rw [hγ_val t ht, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (le_of_lt hσ0)]
          nlinarith [ht.2, hσ0]
      have hsub : γ '' Set.Ico (0 : ℝ) 1 ⊆ U₁ := by
        by_contra hnot
        obtain ⟨z₂, hz₂_im, hz₂_n1⟩ := Set.not_subset.mp hnot
        have hz₂_2 : z₂ ∈ U₂ := (hcov hz₂_im).resolve_left hz₂_n1
        have hne1 : ((γ '' Set.Ico (0 : ℝ) 1) ∩ U₁).Nonempty :=
          ⟨0, ⟨0, ⟨le_rfl, zero_lt_one⟩, hγ0⟩, Metric.mem_ball_self hr0⟩
        have hne2 : ((γ '' Set.Ico (0 : ℝ) 1) ∩ U₂).Nonempty := ⟨z₂, hz₂_im, hz₂_2⟩
        rcases hconn.isPreconnected U₁ U₂ Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl
            hcov hne1 hne2 with ⟨z, _, hz1, hz2⟩
        exact hz2 (Metric.ball_subset_closedBall hz1)
      intro t ht
      exact hsub ⟨t, ht, rfl⟩
    have hc_cb_r : c ∈ Metric.closedBall (0 : ℂ) r := by
      have hev : ∀ᶠ t : ℝ in 𝓝[<] 1, γ t ∈ Metric.closedBall (0 : ℂ) r :=
        Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) (fun t ht =>
          Metric.ball_subset_closedBall (hγ_stay t ⟨le_of_lt ht.1, ht.2⟩))
      exact Metric.isClosed_closedBall.mem_of_tendsto hγ_lim hev
    have hBc_eq : B c = (σ : ℂ) := by
      have h1 : Tendsto (fun t : ℝ => B (γ t)) (𝓝[<] 1) (𝓝 (B c)) :=
        ((hB_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hc_ball)).continuousAt.tendsto).comp hγ_lim
      have h2 : Tendsto (fun t : ℝ => B (γ t)) (𝓝[<] 1) (𝓝 (σ : ℂ)) := by
        have hev : (fun t : ℝ => B (γ t)) =ᶠ[𝓝[<] 1] fun t : ℝ => (t : ℂ) * (σ : ℂ) :=
          Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) (fun t ht =>
            hγ_val t ⟨le_of_lt ht.1, ht.2⟩)
        have hlim : Tendsto (fun t : ℝ => (t : ℂ) * (σ : ℂ)) (𝓝[<] 1) (𝓝 (σ : ℂ)) := by
          simpa [one_mul] using
            ((Complex.continuous_ofReal.fun_mul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
        exact hlim.congr' hev.symm
      exact tendsto_nhds_unique h1 h2
    have hc_ball_r : c ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_closedBall, dist_zero_right] at hc_cb_r
      rw [Metric.mem_ball, dist_zero_right]
      rcases lt_or_eq_of_le hc_cb_r with hlt | heq
      · exact hlt
      · exfalso
        have hsph : c ∈ Metric.sphere (0 : ℂ) r := by simpa [Metric.mem_sphere, dist_zero_right] using heq
        have hgt_B := hB_sph_gt c hsph
        rw [hBc_eq, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hσ0)] at hgt_B
        exact lt_irrefl σ hgt_B
    have hPσ_ne : Pw (σ : ℂ) ≠ 0 := by
      intro h0
      have h1 := hB_rat zmin (Metric.sphere_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (le_of_lt hr1)) hzmin_sph)
      have hev0 : PB.eval zmin - (σ : ℂ) * QB.eval zmin = 0 := by
        have := congr_arg (Polynomial.eval zmin) h0
        simpa [Pw] using this
      have hBzmin : B zmin = (σ : ℂ) := by
        rw [h1]
        have hQne := hQB_ne zmin (Metric.sphere_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (le_of_lt hr1)) hzmin_sph)
        rw [div_eq_iff hQne]
        linear_combination hev0
      have hgt_B := hB_sph_gt zmin hzmin_sph
      rw [hBzmin, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hσ0)] at hgt_B
      exact lt_irrefl σ hgt_B
    have hc_cb1 : c ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hc_ball
    have hPσ_c : (Pw (σ : ℂ)).eval c = 0 := by
      have h1 := hB_rat c hc_cb1
      rw [hBc_eq] at h1
      have h2 := (div_eq_iff (hQB_ne c hc_cb1)).mp h1.symm
      simp only [Pw, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      linear_combination h2
    have hPσ'_c : (Pw (σ : ℂ)).derivative.eval c = 0 := by
      have hd := hB'_rat c hc_cb1
      rw [hc_crit] at hd
      have hNB_c : (PB.derivative * QB - PB * QB.derivative).eval c = 0 :=
        (div_eq_zero_iff.mp hd.symm).resolve_right (pow_ne_zero 2 (hQB_ne c hc_cb1))
      have hPB_c : PB.eval c = (σ : ℂ) * QB.eval c := by
        have h1 := hB_rat c hc_cb1
        rw [hBc_eq] at h1
        exact (div_eq_iff (hQB_ne c hc_cb1)).mp h1.symm
      have hQ_ne := hQB_ne c hc_cb1
      simp only [Polynomial.eval_sub, Polynomial.eval_mul] at hNB_c
      have hfac_zero : (PB.derivative.eval c - (σ : ℂ) * QB.derivative.eval c) * QB.eval c = 0 := by
        rw [hPB_c] at hNB_c
        linear_combination hNB_c
      have hdiff0 := (mul_eq_zero.mp hfac_zero).resolve_right hQ_ne
      simpa [Pw, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C] using hdiff0
    have hmult2 : 2 ≤ (Pw (σ : ℂ)).roots.count c :=
      two_le_count_roots_of_eval_and_deriv_zero hPσ_ne hPσ_c hPσ'_c
    have hle_card : (Pw (σ : ℂ)).roots.count c ≤ Nnat (σ : ℂ) := by
      dsimp [Nnat]
      have hlt_r : ‖c‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hc_ball_r
      have hcnt : ((Pw (σ : ℂ)).roots.filter (fun α => ‖α‖ < r)).count c = (Pw (σ : ℂ)).roots.count c :=
        Multiset.count_filter_of_pos hlt_r
      rw [← hcnt]
      exact Multiset.count_le_card c _
    omega
  -- Step 2: Combine critical factorization + `lemma_2_3_blaschke_hyperbolic_deriv` at `0` + `lemma_2_3_blaschke_monotone`
  obtain ⟨m, u, q, hu_lt, hq_diff, hq_ne, hfac, hcrit_iff⟩ :=
    blaschke_critical_factorization S hS lam hlam a ha
  have hhyp := lemma_2_3_blaschke_hyperbolic_deriv S hS lam hlam a ha
    Finset.univ (1 : ℂ) (by simp) u (fun j _ => hu_lt j) q hq_diff hq_ne
    (by simpa [one_mul] using hfac) 0 (Metric.mem_ball_self zero_lt_one)
  have hC0_norm : ‖(1 : ℂ) * ∏ j : Fin m, ((0 : ℂ) - u j) / (1 - star (u j) * 0)‖ = ∏ j : Fin m, ‖u j‖ := by
    rw [one_mul, norm_prod]
    exact Finset.prod_congr rfl (fun j _ => by simp)
  change 2 * ‖(1 : ℂ) * ∏ j : Fin m, ((0 : ℂ) - u j) / (1 - star (u j) * 0)‖ /
      (1 + ‖(1 : ℂ) * ∏ j : Fin m, ((0 : ℂ) - u j) / (1 - star (u j) * 0)‖ ^ 2) ≤
      (1 - ‖(0 : ℂ)‖ ^ 2) * ‖deriv B 0‖ / (1 - ‖B 0‖ ^ 2) at hhyp
  rw [hC0_norm, hB0, norm_zero, zero_pow two_ne_zero, sub_zero, one_mul, div_one] at hhyp
  set p : ℝ := ∏ j : Fin m, ‖u j‖
  have hp0 : 0 ≤ p := Finset.prod_nonneg (fun j _ => norm_nonneg _)
  have hp1 : p ≤ 1 := Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => le_of_lt (hu_lt j))
  have hle_r : p ≤ r :=
    lemma_2_3_blaschke_monotone hp0 hp1 (le_of_lt hr0) (le_of_lt hr1)
      (le_trans hhyp (by simpa [hr_sq] using hderiv0_le))
  have hsq_le : (∏ j : Fin m, ‖u j‖ ^ 2) ≤ σ := by
    rw [Finset.prod_pow, ← hr_sq]
    exact pow_le_pow_left₀ hp0 hle_r 2
  exact ⟨m, u, q, hu_lt, hq_diff, hq_ne, hfac, hcrit_iff, hle_r, hsq_le⟩

end DualSmale.Proofs
end
end
