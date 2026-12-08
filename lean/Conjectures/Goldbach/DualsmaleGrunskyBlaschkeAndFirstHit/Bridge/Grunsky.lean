import Mathlib
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.ExtDirich
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.ExtDirCont
import Conjectures.Goldbach.DualsmaleGrunskyBlaschkeAndFirstHit.Bridge.Laurent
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

private def faberPoly (φ : ℂ → ℂ) (ξ : ℂ) (n : ℕ) (W : ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 n,
    (((n - 1).factorial : ℂ)⁻¹ *
      iteratedDeriv (n - 1) (fun u => deriv φ u * (φ u - ξ) ^ (m - 1)) 0) * (W - ξ)⁻¹ ^ m

private lemma faberPoly_eq_taylor_coeff {φ : ℂ → ℂ} {ξ : ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ0 : φ 0 = ξ)
    {W : ℂ} (hW : W ≠ ξ) {n : ℕ} (hn : 1 ≤ n) :
    faberPoly φ ξ n W =
      (((n - 1).factorial : ℂ)⁻¹) * iteratedDeriv (n - 1) (fun u => deriv φ u / (W - φ u)) 0 := by
  have hW_pos : 0 < ‖W - ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hW)
  have hφ_an : AnalyticAt ℂ φ 0 := (hφ_diff.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self zero_lt_one)
  -- For `u` near `0`, `φ'(u)/(W - φ(u)) = ∑_{m=1}^n φ'(u) (φ(u)-ξ)^{m-1} / (W-ξ)^m + (φ(u)-ξ)^n * R(u)`
  -- and `(φ(u) - ξ)^n` has a zero of order `≥ n` at `0`, so its `(n-1)`-st derivative at `0` vanishes!
  have hdecomp : ∀ᶠ u in 𝓝 (0 : ℂ),
      deriv φ u / (W - φ u) =
        (∑ m ∈ Finset.Icc 1 n, (deriv φ u * (φ u - ξ) ^ (m - 1)) * (W - ξ)⁻¹ ^ m) +
        (φ u - ξ) ^ n * (deriv φ u / ((W - ξ) ^ n * (W - φ u))) := by
    have hev_ne : ∀ᶠ u in 𝓝 (0 : ℂ), W - φ u ≠ 0 := by
      have hc : ContinuousAt (fun u => W - φ u) 0 := continuousAt_const.sub hφ_an.continuousAt
      exact hc.eventually_ne (by rw [hφ0]; exact sub_ne_zero.mpr hW)
    filter_upwards [hev_ne] with u hu
    set q : ℂ := (φ u - ξ) / (W - ξ)
    have hW_ne : W - ξ ≠ 0 := sub_ne_zero.mpr hW
    have h1mq : 1 - q = (W - φ u) / (W - ξ) := by
      dsimp [q]; field_simp [hW_ne]; ring
    have h1mq_ne : 1 - q ≠ 0 := by rw [h1mq]; exact div_ne_zero hu hW_ne
    have hgeom : (1 - q)⁻¹ = (∑ m ∈ Finset.range n, q ^ m) + q ^ n * (1 - q)⁻¹ := by
      have h1 := geom_sum_mul q n
      have h2 : (1 - q) * ((∑ m ∈ Finset.range n, q ^ m) + q ^ n * (1 - q)⁻¹) = 1 := by
        rw [mul_add, show (1 - q) * (q ^ n * (1 - q)⁻¹) = q ^ n * ((1 - q) * (1 - q)⁻¹) by ring,
          mul_inv_cancel₀ h1mq_ne, mul_one]
        linear_combination -h1
      exact (eq_inv_of_mul_eq_one_right h2).symm
    have hsum_shift : ∑ m ∈ Finset.Icc 1 n, (deriv φ u * (φ u - ξ) ^ (m - 1)) * (W - ξ)⁻¹ ^ m =
        (deriv φ u / (W - ξ)) * ∑ m ∈ Finset.range n, q ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
      · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm; rw [Finset.mem_Icc] at hm
        dsimp [q]
        rw [div_pow, inv_pow]
        have hpow : (W - ξ) ^ m = (W - ξ) * (W - ξ) ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
          ring
        rw [hpow]
        field_simp [hW_ne]
    rw [hsum_shift]
    have hrem : (φ u - ξ) ^ n * (deriv φ u / ((W - ξ) ^ n * (W - φ u))) =
        (deriv φ u / (W - ξ)) * (q ^ n * (1 - q)⁻¹) := by
      dsimp [q]; rw [h1mq, div_pow, inv_div]; field_simp [hW_ne, hu]
    rw [hrem, ← mul_add, ← hgeom, h1mq, inv_div]
    field_simp [hW_ne, hu]
  have hiter_eq : iteratedDeriv (n - 1) (fun u => deriv φ u / (W - φ u)) 0 =
      iteratedDeriv (n - 1)
        (fun u => (∑ m ∈ Finset.Icc 1 n, (deriv φ u * (φ u - ξ) ^ (m - 1)) * (W - ξ)⁻¹ ^ m) +
          (φ u - ξ) ^ n * (deriv φ u / ((W - ξ) ^ n * (W - φ u)))) 0 :=
    Filter.EventuallyEq.iteratedDeriv_eq (n - 1) hdecomp
  -- Remainder has a zero of order `≥ n` at `0`, so its `(n-1)`-st iterated derivative at `0` is `0`!
  have hrem_zero : iteratedDeriv (n - 1)
      (fun u => (φ u - ξ) ^ n * (deriv φ u / ((W - ξ) ^ n * (W - φ u)))) 0 = 0 := by
    have hrem_an : AnalyticAt ℂ (fun u => deriv φ u / ((W - ξ) ^ n * (W - φ u))) 0 :=
      hφ_an.deriv.div ((analyticAt_const).mul (analyticAt_const.sub hφ_an))
        (mul_ne_zero (pow_ne_zero n (sub_ne_zero.mpr hW)) (by rw [hφ0]; exact sub_ne_zero.mpr hW))
    have hφsub_an : AnalyticAt ℂ (fun u => φ u - ξ) 0 := hφ_an.sub analyticAt_const
    have hfactor : ∀ᶠ u in 𝓝 (0 : ℂ),
        (φ u - ξ) ^ n * (deriv φ u / ((W - ξ) ^ n * (W - φ u))) =
          u ^ n * ((dslope (fun z => φ z - ξ) 0 u) ^ n *
            (deriv φ u / ((W - ξ) ^ n * (W - φ u)))) := by
      refine Filter.Eventually.of_forall (fun u => ?_)
      have h1 : φ u - ξ = u * dslope (fun z => φ z - ξ) 0 u := by
        by_cases hu : u = 0
        · simp [hu, hφ0]
        · simp [dslope_of_ne _ hu, slope_def_field, hφ0, mul_div_cancel₀ _ hu]
      conv_lhs => rw [h1, mul_pow]
      ring
    rw [Filter.EventuallyEq.iteratedDeriv_eq (n - 1) hfactor]
    have hdslope_an : AnalyticAt ℂ (dslope (fun z => φ z - ξ) 0) 0 :=
      ((Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).mpr
        (hφ_diff.sub (differentiableOn_const ξ))).analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    have hg_an : AnalyticAt ℂ (fun u => (dslope (fun z => φ z - ξ) 0 u) ^ n *
        (deriv φ u / ((W - ξ) ^ n * (W - φ u)))) 0 :=
      (hdslope_an.pow n).mul hrem_an
    -- `iteratedDeriv k (fun u => u ^ n * g u) 0 = 0` for all `k < n` by Leibniz rule!
    have hleib : ∀ (k : ℕ) (g : ℂ → ℂ), k < n → AnalyticAt ℂ g 0 →
        iteratedDeriv k (fun u : ℂ => u ^ n * g u) 0 = 0 := by
      intro k g hkn hg
      have h1 := iteratedDeriv_fun_mul (f := fun u : ℂ => u ^ n) (g := g) (n := k) (x := 0)
        (contDiffAt_id.pow n) (hg.contDiffAt.of_le le_top)
      rw [h1]
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hjn : j < n := lt_of_le_of_lt (Finset.mem_range_succ_iff.mp hj) hkn
      have hpow0 : iteratedDeriv j (fun u : ℂ => u ^ n) 0 = 0 := by
        rw [iteratedDeriv_pow, zero_pow (by omega), mul_zero]
      simp [hpow0]
    exact hleib (n - 1) _ (by omega) hg_an
  have hsum_an : ∀ m ∈ Finset.Icc 1 n,
      AnalyticAt ℂ (fun u => (deriv φ u * (φ u - ξ) ^ (m - 1)) * (W - ξ)⁻¹ ^ m) 0 :=
    fun m _ => (hφ_an.deriv.mul ((hφ_an.sub analyticAt_const).pow (m - 1))).mul analyticAt_const
  have hrem_full_an : AnalyticAt ℂ (fun u => (φ u - ξ) ^ n * (deriv φ u / ((W - ξ) ^ n * (W - φ u)))) 0 :=
    ((hφ_an.sub analyticAt_const).pow n).mul
      (hφ_an.deriv.div (analyticAt_const.mul (analyticAt_const.sub hφ_an))
        (mul_ne_zero (pow_ne_zero n (sub_ne_zero.mpr hW)) (by rw [hφ0]; exact sub_ne_zero.mpr hW)))
  rw [hiter_eq,
    iteratedDeriv_fun_add
      (ContDiffAt.sum (fun m hm => (hsum_an m hm).contDiffAt.of_le le_top))
      (hrem_full_an.contDiffAt.of_le le_top),
    hrem_zero, add_zero,
    iteratedDeriv_fun_sum (fun m hm => (hsum_an m hm).contDiffAt.of_le le_top)]
  dsimp [faberPoly]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [iteratedDeriv_mul_const_field]
  ring

private lemma faberPoly_laurent_holomorphic {φ : ℂ → ℂ} {ξ : ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ_inj : InjOn φ (Metric.ball 0 1))
    (hφ0 : φ 0 = ξ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (Metric.ball 0 1) ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ζ ≠ 0 → faberPoly φ ξ n (φ ζ) = ζ⁻¹ ^ n + h ζ := by
  have hφ_an : AnalyticOnNhd ℂ φ (Metric.ball 0 1) := hφ_diff.analyticOnNhd Metric.isOpen_ball
  have hφ'_ne0 : deriv φ 0 ≠ 0 :=
    deriv_ne_zero_of_injOn Metric.isOpen_ball hφ_diff hφ_inj 0 (Metric.mem_ball_self zero_lt_one)
  -- For `ζ ∈ ball 0 1 \ {0}`, `faberPoly φ ξ n (φ ζ) - ζ⁻¹ ^ n` is holomorphic on `ball 0 1 \ {0}`
  let q : ℂ → ℂ := fun ζ => faberPoly φ ξ n (φ ζ) - ζ⁻¹ ^ n
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1 \ {0}) := by
    intro ζ hζ
    have hζ_ne : ζ ≠ 0 := hζ.2
    have hφ_ne : φ ζ - ξ ≠ 0 := by
      intro h0
      have := hφ_inj hζ.1 (Metric.mem_ball_self zero_lt_one) ((sub_eq_zero.mp h0).trans hφ0.symm)
      exact hζ_ne this
    have hfp_d : DifferentiableAt ℂ (fun z => faberPoly φ ξ n (φ z)) ζ := by
      dsimp [faberPoly]
      exact DifferentiableAt.fun_sum (fun m _ =>
        (((((hφ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ.1)).sub
          (differentiableAt_const ξ)).inv hφ_ne).pow m).const_mul _))
    exact (hfp_d.sub ((differentiableAt_id.inv hζ_ne).pow n)).differentiableWithinAt
  -- Show `q` is bounded near `0` via the smooth kernel `H(ζ, u) = φ'(u)/(φ(ζ)-φ(u)) - 1/(ζ-u)`
  -- on a small polydisc `B(0, r) × B(0, 2 r)`, hence has a removable singularity at `0`!
  have hq_bdd : ∃ δ > 0, ∃ M : ℝ, ∀ ζ ∈ Metric.ball (0 : ℂ) δ, ζ ≠ 0 → ‖q ζ‖ ≤ M := by
    have hcφ' : ContinuousAt (deriv φ) 0 := (hφ_an 0 (Metric.mem_ball_self zero_lt_one)).deriv.continuousAt
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hcφ' (‖deriv φ 0‖ / 2) (half_pos (norm_pos_iff.mpr hφ'_ne0))
    set r : ℝ := min (δ₁ / 3) (1 / 4)
    have hr_pos : 0 < r := lt_min (by linarith) (by norm_num)
    have h2r_lt1 : 2 * r < 1 := by
      have : r ≤ 1 / 4 := min_le_right _ _
      linarith
    have h2r_lt_δ₁ : 2 * r < δ₁ := by
      have : r ≤ δ₁ / 3 := min_le_left _ _
      linarith
    obtain ⟨B₂, hB₂⟩ := ((isCompact_closedBall (0 : ℂ) (2 * r)).image_of_continuousOn
      (hφ_an.deriv.deriv.continuousOn.mono (Metric.closedBall_subset_ball h2r_lt1))).isBounded.subset_closedBall (0 : ℂ)
    set B := max B₂ 0
    have hB_nn : 0 ≤ B := le_max_right _ _
    have hφ'_lb : ∀ w ∈ Metric.closedBall (0 : ℂ) (2 * r), ‖deriv φ w - deriv φ 0‖ ≤ ‖deriv φ 0‖ / 2 := by
      intro w hw
      have hw1 : dist w 0 < δ₁ := lt_of_le_of_lt (Metric.mem_closedBall.mp hw) h2r_lt_δ₁
      exact le_of_lt (by simpa [dist_eq_norm] using hball₁ hw1)
    have hφ''_ub : ∀ w ∈ Metric.closedBall (0 : ℂ) (2 * r), ‖deriv (deriv φ) w‖ ≤ B := fun w hw =>
      le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hB₂ ⟨w, hw, rfl⟩) (le_max_left _ _)
    refine ⟨r, hr_pos, (2 * B / ‖deriv φ 0‖) / (3 * r / 2) ^ (n - 1), ?_⟩
    intro ζ hζ_r hζ_ne
    have hζ_norm : ‖ζ‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hζ_r
    have hζ_ball1 : ζ ∈ Metric.ball (0 : ℂ) 1 := by rw [Metric.mem_ball, dist_zero_right]; linarith
    -- Kernel `G(u) = φ'(u)/(φ(ζ) - φ(u)) - 1/(ζ - u)` extended across `u = ζ`
    let G0 : ℂ → ℂ := fun u => deriv φ u / (φ ζ - φ u) - (ζ - u)⁻¹
    have hG0_bound : ∀ u ∈ Metric.closedBall (0 : ℂ) (3 * r / 2), u ≠ ζ →
        ‖G0 u‖ ≤ 2 * B / ‖deriv φ 0‖ := by
      intro u hu hu_ne
      have hu_norm : ‖u‖ ≤ 3 * r / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      have hseg_cb : ∀ t ∈ Set.Icc (0 : ℝ) 1, u + (t : ℂ) * (ζ - u) ∈ Metric.closedBall (0 : ℂ) (2 * r) := by
        intro t ht
        rw [Metric.mem_closedBall, dist_zero_right]
        have hconv : u + (t : ℂ) * (ζ - u) = ((1 - t : ℝ) : ℂ) * u + (t : ℂ) * ζ := by push_cast; ring
        rw [hconv]
        calc
          ‖((1 - t : ℝ) : ℂ) * u + (t : ℂ) * ζ‖
              ≤ ‖((1 - t : ℝ) : ℂ) * u‖ + ‖(t : ℂ) * ζ‖ := norm_add_le _ _
          _ = (1 - t) * ‖u‖ + t * ‖ζ‖ := by
                rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
          _ ≤ (1 - t) * (2 * r) + t * (2 * r) := by nlinarith [ht.1, ht.2, hζ_norm, hu_norm]
          _ = 2 * r := by ring
      have hftc_φ : φ ζ - φ u = (ζ - u) * ∫ t in (0 : ℝ)..1, deriv φ (u + (t : ℂ) * (ζ - u)) := by
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ => φ (u + (s : ℂ) * (ζ - u)))
              (deriv φ (u + (t : ℂ) * (ζ - u)) * (ζ - u)) t := by
          intro t ht
          rw [Set.uIcc_of_le zero_le_one] at ht
          have hmem : u + (t : ℂ) * (ζ - u) ∈ Metric.ball (0 : ℂ) 1 :=
            Metric.closedBall_subset_ball h2r_lt1 (hseg_cb t ht)
          have hlin : HasDerivAt (fun s : ℝ => u + (s : ℂ) * (ζ - u)) (ζ - u) t := by
            simpa [one_mul] using ((hasDerivAt_id t).ofReal_comp.mul_const (ζ - u)).const_add u
          have hf := (hφ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt.complexToReal_fderiv
          have hc := hf.comp_hasDerivAt t hlin
          refine hc.congr_deriv ?_
          simp [smul_eq_mul]
        have hcont : ContinuousOn (fun t : ℝ => deriv φ (u + (t : ℂ) * (ζ - u)) * (ζ - u)) (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          exact ((hφ_an.deriv.continuousOn.comp
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
            (fun t ht => Metric.closedBall_subset_ball h2r_lt1 (hseg_cb t ht))).mul continuousOn_const)
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
        simp only [Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul, add_zero] at h1
        rw [← h1, intervalIntegral.integral_mul_const, mul_comm]
      -- Lower bound `‖∫_0^1 φ'(u + t(ζ-u)) dt‖ ≥ ‖φ' 0‖ / 2`
      set I₁ : ℂ := ∫ t in (0 : ℝ)..1, deriv φ (u + (t : ℂ) * (ζ - u))
      have hI₁_lb : ‖deriv φ 0‖ / 2 ≤ ‖I₁‖ := by
        have hdiff_le : ‖I₁ - deriv φ 0‖ ≤ ‖deriv φ 0‖ / 2 := by
          have hsub : I₁ - deriv φ 0 = ∫ t in (0 : ℝ)..1, (deriv φ (u + (t : ℂ) * (ζ - u)) - deriv φ 0) := by
            have hci : IntervalIntegrable (fun t : ℝ => deriv φ (u + (t : ℂ) * (ζ - u))) volume 0 1 :=
              ContinuousOn.intervalIntegrable (by
                rw [Set.uIcc_of_le zero_le_one]
                exact hφ_an.deriv.continuousOn.comp
                  (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
                  (fun t ht => Metric.closedBall_subset_ball h2r_lt1 (hseg_cb t ht)))
            rw [intervalIntegral.integral_sub hci intervalIntegrable_const, intervalIntegral.integral_const]
            simp [I₁]
          rw [hsub]
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
            (C := ‖deriv φ 0‖ / 2) (fun t ht => by
              rw [Set.uIoc_of_le zero_le_one] at ht
              exact hφ'_lb _ (hseg_cb t ⟨le_of_lt ht.1, ht.2⟩))
          simpa using h1
        have htri := norm_sub_norm_le (deriv φ 0) I₁
        rw [norm_sub_rev] at htri
        linarith
      -- Upper bound `‖I₁ - deriv φ u‖ ≤ B * ‖ζ - u‖`
      have hI₁_diff : ‖I₁ - deriv φ u‖ ≤ B * ‖ζ - u‖ := by
        have hsub : I₁ - deriv φ u = ∫ t in (0 : ℝ)..1, (deriv φ (u + (t : ℂ) * (ζ - u)) - deriv φ u) := by
          have hci : IntervalIntegrable (fun t : ℝ => deriv φ (u + (t : ℂ) * (ζ - u))) volume 0 1 :=
            ContinuousOn.intervalIntegrable (by
              rw [Set.uIcc_of_le zero_le_one]
              exact hφ_an.deriv.continuousOn.comp
                (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
                (fun t ht => Metric.closedBall_subset_ball h2r_lt1 (hseg_cb t ht)))
          rw [intervalIntegral.integral_sub hci intervalIntegrable_const, intervalIntegral.integral_const]
          simp [I₁]
        rw [hsub]
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := B * ‖ζ - u‖) (fun t ht => by
            rw [Set.uIoc_of_le zero_le_one] at ht
            have hconv : Convex ℝ (Metric.closedBall (0 : ℂ) (2 * r)) := convex_closedBall _ _
            have hlip := hconv.norm_image_sub_le_of_norm_fderiv_le (f := deriv φ) (C := B)
              (fun w hw => (hφ_an.deriv w (Metric.closedBall_subset_ball h2r_lt1 hw)).differentiableAt.restrictScalars ℝ)
              (fun w hw => by
                have hfd := (hφ_an.deriv w (Metric.closedBall_subset_ball h2r_lt1 hw)).differentiableAt.hasDerivAt.complexToReal_fderiv
                rw [hfd.fderiv]
                have hnorm : ‖(deriv (deriv φ) w) • (1 : ℂ →L[ℝ] ℂ)‖ ≤ ‖deriv (deriv φ) w‖ := by
                  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun v => ?_)
                  simp [smul_eq_mul]
                exact le_trans hnorm (hφ''_ub w hw))
              (hseg_cb 0 ⟨le_rfl, zero_le_one⟩ |> fun h => by simpa using h)
              (hseg_cb t ⟨le_of_lt ht.1, ht.2⟩)
            have hdist : ‖u + (t : ℂ) * (ζ - u) - u‖ ≤ ‖ζ - u‖ := by
              rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht.1)]
              nlinarith [ht.2, norm_nonneg (ζ - u)]
            exact le_trans hlip (mul_le_mul_of_nonneg_left hdist hB_nn))
        simpa using h1
      have hI₁_ne : I₁ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos (norm_pos_iff.mpr hφ'_ne0)) hI₁_lb)
      have hζu_ne : ζ - u ≠ 0 := sub_ne_zero.mpr hu_ne.symm
      have hG0_eq : G0 u = (deriv φ u - I₁) / ((ζ - u) * I₁) := by
        dsimp [G0]
        rw [hftc_φ]
        field_simp [hζu_ne, hI₁_ne]
      rw [hG0_eq, norm_div, norm_mul, norm_sub_rev]
      have hden_lb : (‖deriv φ 0‖ / 2) * ‖ζ - u‖ ≤ ‖ζ - u‖ * ‖I₁‖ := by
        rw [mul_comm ‖ζ - u‖]; exact mul_le_mul_of_nonneg_right hI₁_lb (norm_nonneg _)
      have hden_pos : 0 < (‖deriv φ 0‖ / 2) * ‖ζ - u‖ :=
        mul_pos (half_pos (norm_pos_iff.mpr hφ'_ne0)) (norm_pos_iff.mpr hζu_ne)
      calc
        ‖I₁ - deriv φ u‖ / (‖ζ - u‖ * ‖I₁‖)
            ≤ (B * ‖ζ - u‖) / ((‖deriv φ 0‖ / 2) * ‖ζ - u‖) :=
              div_le_div₀ (mul_nonneg hB_nn (norm_nonneg _)) hI₁_diff hden_pos hden_lb
        _ = 2 * B / ‖deriv φ 0‖ := by
              field_simp [ne_of_gt (norm_pos_iff.mpr hφ'_ne0), ne_of_gt (norm_pos_iff.mpr hζu_ne)]
    -- Extend `G0` across `ζ` to a holomorphic function `G` on `ball 0 (3 * r / 2)`
    have hG0_diff : DifferentiableOn ℂ G0 (Metric.ball 0 (3 * r / 2) \ {ζ}) := by
      intro u hu
      have hu_1 : u ∈ Metric.ball (0 : ℂ) 1 := by
        have hu1 := hu.1
        rw [Metric.mem_ball, dist_zero_right] at hu1 ⊢; linarith
      have hφ_ne : φ ζ - φ u ≠ 0 := fun h0 => hu.2 (hφ_inj hu_1 hζ_ball1 (sub_eq_zero.mp h0).symm)
      have hζu_ne : ζ - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu.2)
      exact (((hφ_an.deriv u hu_1).differentiableAt.div
        ((differentiableAt_const (φ ζ)).sub (hφ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hu_1))) hφ_ne).sub
        (((differentiableAt_const ζ).sub differentiableAt_id).inv hζu_ne)).differentiableWithinAt
    have hG0_lo : (fun u => G0 u - G0 ζ) =o[𝓝[≠] ζ] fun u : ℂ => (u - ζ)⁻¹ := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      set C0 := 2 * B / ‖deriv φ 0‖ + ‖G0 ζ‖ + 1
      have hC0 : 0 < C0 := by dsimp [C0]; positivity
      set ρ_loc := min (r / 4) (c / C0)
      have hρ_pos : 0 < ρ_loc := lt_min (by linarith) (div_pos hc hC0)
      refine Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds ζ hρ_pos)) ?_
      rintro u ⟨hu_ne, hu_ball⟩
      have hu_cb : u ∈ Metric.closedBall (0 : ℂ) (3 * r / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 : ‖u - ζ‖ < r / 4 := by
          have := Metric.ball_subset_ball (min_le_left _ _) hu_ball
          simpa [Metric.mem_ball, dist_eq_norm] using this
        have := norm_sub_norm_le u ζ; linarith
      have hu_c : ‖u - ζ‖ < c / C0 := by
        have := Metric.ball_subset_ball (min_le_right _ _) hu_ball
        simpa [Metric.mem_ball, dist_eq_norm] using this
      have hle : ‖G0 u - G0 ζ‖ ≤ C0 := by
        have h1 := hG0_bound u hu_cb hu_ne
        have h2 := norm_sub_le (G0 u) (G0 ζ)
        dsimp [C0]; linarith
      rw [norm_inv, ← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne))]
      have h1 := (lt_div_iff₀ hC0).mp hu_c
      nlinarith [norm_nonneg (u - ζ)]
    let G : ℂ → ℂ := Function.update G0 ζ (limUnder (𝓝[≠] ζ) G0)
    have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 (3 * r / 2)) := by
      have hζ_mem : ζ ∈ Metric.ball (0 : ℂ) (3 * r / 2) := by
        rw [Metric.mem_ball, dist_zero_right]; linarith
      have h1 := Complex.differentiableOn_update_limUnder_insert_of_isLittleO
        (s := Metric.ball 0 (3 * r / 2) \ {ζ}) (c := ζ)
        (by
          rw [mem_nhdsWithin]
          exact ⟨Metric.ball 0 (3 * r / 2), Metric.isOpen_ball, hζ_mem, fun x hx => ⟨hx.1, hx.2⟩⟩)
        hG0_diff hG0_lo
      rwa [Set.insert_sdiff_self_of_mem hζ_mem] at h1
    -- `G` agrees with `G0` near `0`, so `iteratedDeriv (n-1) G 0 / (n-1)! = q ζ`!
    have hG_iter : (((n - 1).factorial : ℂ)⁻¹) * iteratedDeriv (n - 1) G 0 = q ζ := by
      have hev : G =ᶠ[𝓝 (0 : ℂ)] G0 := by
        refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (norm_pos_iff.mpr hζ_ne)) (fun u hu => ?_)
        have hu_ne : u ≠ ζ := by
          intro h0; subst h0
          have := Metric.mem_ball.mp hu; rw [dist_zero_right] at this; exact lt_irrefl _ this
        exact Function.update_of_ne hu_ne _ _
      rw [Filter.EventuallyEq.iteratedDeriv_eq (n - 1) hev]
      have hφζ_ne : φ ζ ≠ ξ := fun h0 => hζ_ne (hφ_inj hζ_ball1 (Metric.mem_ball_self zero_lt_one) (h0.trans hφ0.symm))
      have h1_an : AnalyticAt ℂ (fun u => deriv φ u / (φ ζ - φ u)) 0 :=
        (hφ_an.deriv 0 (Metric.mem_ball_self zero_lt_one)).div
          (analyticAt_const.sub (hφ_an 0 (Metric.mem_ball_self zero_lt_one)))
          (by rw [hφ0]; exact sub_ne_zero.mpr hφζ_ne)
      have h2_an : AnalyticAt ℂ (fun u => (ζ - u)⁻¹) 0 :=
        (analyticAt_const.sub analyticAt_id).inv (by simpa using hζ_ne)
      have hinv_iter : ∀ k : ℕ, iteratedDeriv k (fun u : ℂ => (ζ - u)⁻¹) 0 =
          (k.factorial : ℂ) * ζ⁻¹ ^ (k + 1) := by
        intro k
        have hall : ∀ m : ℕ, ∀ u : ℂ, u ≠ ζ →
            iteratedDeriv m (fun w : ℂ => (ζ - w)⁻¹) u = (m.factorial : ℂ) * (ζ - u)⁻¹ ^ (m + 1) := by
          intro m
          induction m with
          | zero => intro u _; simp
          | succ m ih =>
            intro u hu
            rw [iteratedDeriv_succ]
            have hev_m : iteratedDeriv m (fun w : ℂ => (ζ - w)⁻¹) =ᶠ[𝓝 u]
                fun w => (m.factorial : ℂ) * (ζ - w)⁻¹ ^ (m + 1) := by
              refine Filter.eventually_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hu) (fun w hw => ih w hw)
            rw [hev_m.deriv_eq]
            have hne : ζ - u ≠ 0 := sub_ne_zero.mpr hu.symm
            have hd1 : HasDerivAt (fun w : ℂ => ζ - w) (-1) u := (hasDerivAt_id u).const_sub ζ
            have hd2 : HasDerivAt (fun w : ℂ => (ζ - w)⁻¹) ((ζ - u) ^ 2)⁻¹ u := by
              have h := hd1.fun_inv hne
              refine h.congr_deriv ?_; ring
            have hd3 := (hd2.fun_pow (m + 1)).const_mul (m.factorial : ℂ)
            rw [hd3.deriv, Nat.factorial_succ]
            push_cast
            rw [pow_succ, pow_succ, inv_pow, inv_pow]
            field_simp [hne]
            ring
        simpa using hall k 0 hζ_ne.symm
      rw [show G0 = fun u => deriv φ u / (φ ζ - φ u) - (ζ - u)⁻¹ from rfl,
        iteratedDeriv_fun_sub (h1_an.contDiffAt.of_le le_top) (h2_an.contDiffAt.of_le le_top),
        mul_sub, ← faberPoly_eq_taylor_coeff hφ_diff hφ0 hφζ_ne hn, hinv_iter (n - 1),
        Nat.sub_add_cancel hn]
      have hfac_ne : (((n - 1).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - 1)
      dsimp [q]
      field_simp [hfac_ne]
    -- Apply Cauchy derivative bound to `G` on `sphere 0 (3 * r / 2)`!
    -- Shrink to `r' < 3 * r / 2` and let `r' ↑ 3 * r / 2` since `G` is `DifferentiableOn` on `ball 0 (3 * r / 2)`
    have hbound_r' : ∀ r' : ℝ, r < r' → r' < 3 * r / 2 →
        ‖q ζ‖ ≤ (2 * B / ‖deriv φ 0‖) / r' ^ (n - 1) := by
      intro r' hr_lt hr'_lt
      have hr'_pos : 0 < r' := lt_trans hr_pos hr_lt
      have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n - 1) hr'_pos
        (hG_diff.diffContOnCl_ball (Metric.closedBall_subset_ball hr'_lt)) (C := 2 * B / ‖deriv φ 0‖)
        (fun w hw => by
          have hw_ne : w ≠ ζ := by
            intro h0; subst h0
            have hw' : ‖w‖ = r' := by simpa [Metric.mem_sphere, dist_zero_right] using hw
            linarith
          have hw_cb : w ∈ Metric.closedBall (0 : ℂ) (3 * r / 2) := by
            rw [Metric.mem_closedBall, dist_zero_right]
            have hw' : ‖w‖ = r' := by simpa [Metric.mem_sphere, dist_zero_right] using hw
            linarith
          have hGw : G w = G0 w := Function.update_of_ne hw_ne _ _
          rw [hGw]
          exact hG0_bound w hw_cb hw_ne)
      rw [← hG_iter, norm_mul, norm_inv, Complex.norm_natCast]
      have hfac_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n - 1)
      calc
        ((n - 1).factorial : ℝ)⁻¹ * ‖iteratedDeriv (n - 1) G 0‖
            ≤ ((n - 1).factorial : ℝ)⁻¹ * (((n - 1).factorial : ℝ) * (2 * B / ‖deriv φ 0‖) / r' ^ (n - 1)) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hfac_pos))
        _ = (2 * B / ‖deriv φ 0‖) / r' ^ (n - 1) := by field_simp [ne_of_gt hfac_pos]
    have htend : Tendsto (fun r' : ℝ => (2 * B / ‖deriv φ 0‖) / r' ^ (n - 1))
        (𝓝[<] (3 * r / 2)) (𝓝 ((2 * B / ‖deriv φ 0‖) / (3 * r / 2) ^ (n - 1))) := by
      have hc : ContinuousAt (fun r' : ℝ => (2 * B / ‖deriv φ 0‖) / r' ^ (n - 1)) (3 * r / 2) :=
        continuousAt_const.div (continuousAt_id.pow (n - 1)) (pow_ne_zero _ (by linarith))
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT (by linarith : r < 3 * r / 2))
      (fun r' hr' => hbound_r' r' hr'.1 hr'.2))
  -- Cleanly remove singularity at `0` using boundedness!
  obtain ⟨δ, hδ_pos, M, hM⟩ := hq_bdd
  have hlittleO : (fun z => q z - q 0) =o[𝓝[≠] (0 : ℂ)] fun z : ℂ => (z - 0)⁻¹ := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    set C0 := max M 0 + ‖q 0‖ + 1
    have hC0 : 0 < C0 := by dsimp [C0]; linarith [le_max_right M 0, norm_nonneg (q 0)]
    have hrad : 0 < min δ (c / C0) := lt_min hδ_pos (div_pos hc hC0)
    refine Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds 0 hrad)) ?_
    rintro z ⟨hz_ne, hz_ball⟩
    have hz_δ : z ∈ Metric.ball (0 : ℂ) δ := Metric.ball_subset_ball (min_le_left _ _) hz_ball
    have hz_c : ‖z‖ < c / C0 := by
      have := Metric.ball_subset_ball (min_le_right _ _) hz_ball
      simpa [Metric.mem_ball, dist_zero_right] using this
    have hqz : ‖q z - q 0‖ ≤ C0 := by
      have h1 : ‖q z‖ ≤ max M 0 := le_trans (hM z hz_δ hz_ne) (le_max_left M 0)
      have h2 := norm_sub_le (q z) (q 0)
      dsimp [C0]; linarith
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    rw [sub_zero, norm_inv]
    have h1 : ‖z‖ * C0 < c := (lt_div_iff₀ hC0).mp hz_c
    rw [← div_eq_mul_inv, le_div_iff₀ hz_pos]
    nlinarith
  let h : ℂ → ℂ := Function.update q 0 (limUnder (𝓝[≠] (0 : ℂ)) q)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) := by
    have h1 := Complex.differentiableOn_update_limUnder_insert_of_isLittleO
      (s := Metric.ball (0 : ℂ) 1 \ {0}) (c := (0 : ℂ))
      (by
        rw [mem_nhdsWithin]
        exact ⟨Metric.ball 0 1, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one, fun x hx => ⟨hx.1, hx.2⟩⟩)
      hq_diff hlittleO
    have heq : insert (0 : ℂ) (Metric.ball 0 1 \ {0}) = Metric.ball 0 1 :=
      Set.insert_sdiff_self_of_mem (Metric.mem_ball_self zero_lt_one)
    rwa [heq] at h1
  refine ⟨h, hh_diff, fun ζ _ hζ => ?_⟩
  have hhζ : h ζ = q ζ := Function.update_of_ne hζ _ _
  rw [hhζ]; dsimp [q]; ring

theorem mixed_grunsky_inequality {Ω Ωstar : Set ℂ} (hdisj : Disjoint Ω Ωstar)
    {φ g : ℂ → ℂ} {ξ : ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_inj : InjOn φ (Metric.ball 0 1))
    (hφ_maps : MapsTo φ (Metric.ball 0 1) Ω)
    (hφ0 : φ 0 = ξ)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_inj : InjOn g (Metric.ball 0 1))
    (hg0 : g 0 = 0)
    (hψ_maps : ∀ v ∈ Metric.ball (0 : ℂ) 1, v ≠ 0 → ξ + (g v)⁻¹ ∈ Ωstar) :
    let ψ : ℂ → ℂ := fun v => ξ + (g v)⁻¹
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ v ∈ Metric.ball (0 : ℂ) 1, v ≠ 0 →
      Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖v‖ ^ 2)) ≤ ‖ψ v - φ z‖ / ‖ψ v - ξ‖ := by
  dsimp only
  set ψ : ℂ → ℂ := fun v => ξ + (g v)⁻¹
  intro z hz v hv hv_ne
  have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hv1 : ‖v‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hv
  have hgv_ne : g v ≠ 0 := fun h0 => hv_ne (hg_inj hv (Metric.mem_ball_self zero_lt_one) (h0.trans hg0.symm))
  have hψv_mem : ψ v ∈ Ωstar := hψ_maps v hv hv_ne
  have hψv_ne_φ : ∀ u ∈ Metric.ball (0 : ℂ) 1, ψ v ≠ φ u := fun u hu heq =>
    Set.disjoint_left.mp hdisj (hφ_maps hu) (heq ▸ hψv_mem)
  have hψv_ne_ξ : ψ v ≠ ξ := by simpa [hφ0] using hψv_ne_φ 0 (Metric.mem_ball_self zero_lt_one)
  -- Define `S_N(W) = ∑_{n=1}^N faberPoly φ ξ n W * z^n / n` and `L(z) = ∫_0^1 z φ'(t z) / (ψ v - φ(t z)) dt`
  let SN : ℕ → ℂ → ℂ := fun N W =>
    ∑ n ∈ Finset.Icc 1 N, faberPoly φ ξ n W * (z ^ n / (n : ℂ))
  -- Step 1: For every `N ≥ 1`, prove `‖SN N (ψ v)‖ ≤ √(log(1/(1-‖z‖²)) * log(1/(1-‖v‖²)))`
  have hSN_bound : ∀ N : ℕ,
      ‖SN N (ψ v)‖ ≤ Real.sqrt (Real.log (1 / (1 - ‖z‖ ^ 2)) * Real.log (1 / (1 - ‖v‖ ^ 2))) := by
    intro N
    -- Define `G(w) := SN N (ψ w)` on `𝔻` (extended holomorphically to `G 0 = 0` via `(ψ w - ξ)⁻¹ = g w`!)
    let G : ℂ → ℂ := fun w =>
      ∑ n ∈ Finset.Icc 1 N,
        (∑ m ∈ Finset.Icc 1 n,
          (((n - 1).factorial : ℂ)⁻¹ *
            iteratedDeriv (n - 1) (fun u => deriv φ u * (φ u - ξ) ^ (m - 1)) 0) * (g w) ^ m) *
          (z ^ n / (n : ℂ))
    have hG_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 → G w = SN N (ψ w) := by
      intro w hw hw_ne
      have hgw_ne : g w ≠ 0 := fun h0 => hw_ne (hg_inj hw (Metric.mem_ball_self zero_lt_one) (h0.trans hg0.symm))
      dsimp [G, SN, faberPoly, ψ]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      congr 1
      refine Finset.sum_congr rfl (fun m _ => ?_)
      simp [add_sub_cancel_left]
    have hG0 : G 0 = 0 := by
      dsimp [G]
      refine Finset.sum_eq_zero (fun n hn => ?_)
      have hinner : ∑ m ∈ Finset.Icc 1 n,
          (((n - 1).factorial : ℂ)⁻¹ *
            iteratedDeriv (n - 1) (fun u => deriv φ u * (φ u - ξ) ^ (m - 1)) 0) * (g 0) ^ m = 0 := by
        refine Finset.sum_eq_zero (fun m hm => ?_)
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        rw [hg0, zero_pow (by omega), mul_zero]
      rw [hinner, zero_mul]
    have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) := by
      dsimp [G]
      refine DifferentiableOn.fun_sum (fun n _ => ?_)
      exact (DifferentiableOn.fun_sum (fun m _ =>
        (differentiableOn_const _).mul (hg_diff.pow m))).mul (differentiableOn_const _)
    -- Check `SN N` is holomorphic on `{ξ}ᶜ` with `O(|W-ξ|⁻¹)` decay
    have hSN_diff : DifferentiableOn ℂ (SN N) ({ξ}ᶜ) := by
      dsimp [SN, faberPoly]
      refine DifferentiableOn.fun_sum (fun n _ => ?_)
      refine (DifferentiableOn.fun_sum (fun m _ => ?_)).mul (differentiableOn_const _)
      exact (differentiableOn_const _).mul
        (((differentiableOn_id.sub (differentiableOn_const ξ)).inv (fun W hW => sub_ne_zero.mpr hW)).pow m)
    have hSN_decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ W : ℂ, 1 ≤ ‖W - ξ‖ →
        ‖SN N W‖ ≤ C / ‖W - ξ‖ ∧ ‖deriv (SN N) W‖ ≤ C / ‖W - ξ‖ ^ 2 := by
      set C0 : ℝ := ∑ n ∈ Finset.Icc 1 N,
        (∑ m ∈ Finset.Icc 1 n, (m : ℝ) * ‖(((n - 1).factorial : ℂ)⁻¹ *
          iteratedDeriv (n - 1) (fun u => deriv φ u * (φ u - ξ) ^ (m - 1)) 0)‖) * ‖z ^ n / (n : ℂ)‖
      refine ⟨C0, Finset.sum_nonneg (fun _ _ => mul_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (norm_nonneg _)), ?_⟩
      intro W hW1
      have hW_pos : 0 < ‖W - ξ‖ := lt_of_lt_of_le zero_lt_one hW1
      have hW_ne : W - ξ ≠ 0 := norm_pos_iff.mp hW_pos
      have hinv_le : ∀ m : ℕ, 1 ≤ m → ‖(W - ξ)⁻¹ ^ m‖ ≤ 1 / ‖W - ξ‖ := fun m hm => by
        rw [norm_pow, norm_inv, one_div, inv_pow]
        have h1 : ‖W - ξ‖ ≤ ‖W - ξ‖ ^ m := by
          conv_lhs => rw [← pow_one ‖W - ξ‖]
          exact pow_le_pow_right₀ hW1 hm
        exact inv_anti₀ hW_pos h1
      have hinv2_le : ∀ m : ℕ, 1 ≤ m → ‖(W - ξ)⁻¹ ^ (m + 1)‖ ≤ 1 / ‖W - ξ‖ ^ 2 := fun m hm => by
        rw [norm_pow, norm_inv, one_div, inv_pow]
        have h1 : ‖W - ξ‖ ^ 2 ≤ ‖W - ξ‖ ^ (m + 1) := pow_le_pow_right₀ hW1 (by omega)
        exact inv_anti₀ (sq_pos_of_pos hW_pos) h1
      constructor
      · let cnm : ℕ → ℕ → ℂ := fun n m =>
          ((n - 1).factorial : ℂ)⁻¹ * iteratedDeriv (n - 1) (fun u => deriv φ u * (φ u - ξ) ^ (m - 1)) 0
        have h1 : ‖SN N W‖ ≤ ∑ n ∈ Finset.Icc 1 N, (∑ m ∈ Finset.Icc 1 n, (m : ℝ) * ‖cnm n m‖ * (1 / ‖W - ξ‖)) * ‖z ^ n / (n : ℂ)‖ := by
          dsimp [SN, faberPoly]
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m hm => ?_)
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          rw [norm_mul]
          calc ‖cnm n m‖ * ‖(W - ξ)⁻¹ ^ m‖ ≤ ‖cnm n m‖ * (1 / ‖W - ξ‖) :=
                mul_le_mul_of_nonneg_left (hinv_le m hm1) (norm_nonneg _)
            _ ≤ (m : ℝ) * ‖cnm n m‖ * (1 / ‖W - ξ‖) := by
                have hnn : 0 ≤ ‖cnm n m‖ * (1 / ‖W - ξ‖) := mul_nonneg (norm_nonneg _) (by positivity)
                have := mul_le_mul_of_nonneg_right hm_ge1 hnn
                linarith
        have h2 : ∑ n ∈ Finset.Icc 1 N, (∑ m ∈ Finset.Icc 1 n, (m : ℝ) * ‖cnm n m‖ * (1 / ‖W - ξ‖)) * ‖z ^ n / (n : ℂ)‖ = C0 / ‖W - ξ‖ := by
          dsimp [C0, cnm]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← Finset.sum_mul]; ring
        linarith
      · let cnm : ℕ → ℕ → ℂ := fun n m =>
          ((n - 1).factorial : ℂ)⁻¹ * iteratedDeriv (n - 1) (fun u => deriv φ u * (φ u - ξ) ^ (m - 1)) 0
        have hd : HasDerivAt (SN N)
            (∑ n ∈ Finset.Icc 1 N,
              (∑ m ∈ Finset.Icc 1 n, cnm n m * (-(m : ℂ) * (W - ξ)⁻¹ ^ (m + 1))) * (z ^ n / (n : ℂ))) W := by
          dsimp [SN, faberPoly, cnm]
          refine HasDerivAt.fun_sum (fun n _ => ?_)
          refine (HasDerivAt.fun_sum (fun m hm => ?_)).mul_const _
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have h1 : HasDerivAt (fun u : ℂ => (u - ξ)⁻¹) (-((W - ξ) ^ 2)⁻¹) W := by
            have hsub := ((hasDerivAt_id' W).sub_const ξ).fun_inv hW_ne
            refine hsub.congr_deriv ?_; ring
          have h2 := (h1.fun_pow m).const_mul (cnm n m)
          refine h2.congr_deriv ?_
          rw [inv_pow, inv_pow]
          have hpow : (W - ξ) ^ (m - 1) * (W - ξ) ^ 2 = (W - ξ) ^ (m + 1) := by
            rw [← pow_add, show m - 1 + 2 = m + 1 by omega]
          field_simp [hW_ne]
          linear_combination (m : ℂ) * cnm n m * hpow
        rw [hd.deriv]
        have h1 : ‖∑ n ∈ Finset.Icc 1 N, (∑ m ∈ Finset.Icc 1 n, cnm n m * (-(m : ℂ) * (W - ξ)⁻¹ ^ (m + 1))) * (z ^ n / (n : ℂ))‖ ≤
            ∑ n ∈ Finset.Icc 1 N, (∑ m ∈ Finset.Icc 1 n, (m : ℝ) * ‖cnm n m‖ * (1 / ‖W - ξ‖ ^ 2)) * ‖z ^ n / (n : ℂ)‖ := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m hm => ?_)
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          rw [norm_mul (cnm n m), norm_mul (-(m : ℂ)), norm_neg, Complex.norm_natCast]
          calc ‖cnm n m‖ * ((m : ℝ) * ‖(W - ξ)⁻¹ ^ (m + 1)‖)
              = (m : ℝ) * ‖cnm n m‖ * ‖(W - ξ)⁻¹ ^ (m + 1)‖ := by ring
            _ ≤ (m : ℝ) * ‖cnm n m‖ * (1 / ‖W - ξ‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (hinv2_le m hm1) (by positivity)
        have h2 : ∑ n ∈ Finset.Icc 1 N, (∑ m ∈ Finset.Icc 1 n, (m : ℝ) * ‖cnm n m‖ * (1 / ‖W - ξ‖ ^ 2)) * ‖z ^ n / (n : ℂ)‖ = C0 / ‖W - ξ‖ ^ 2 := by
          dsimp [C0, cnm]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← Finset.sum_mul]; ring
        linarith
    -- Step 1a: For every `M : ℕ`, `0 < r₀ < r < 1`, and `0 < t < 1`, bound Dirichlet energy of `G`!
    set aG : ℕ → ℂ := fun k => ((k.factorial : ℂ)⁻¹) * iteratedDeriv k G 0
    have hdir_bound : ∀ M : ℕ,
        ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 ≤
          ∑ n ∈ Finset.Icc 1 N, ‖z‖ ^ (2 * n) / (n : ℝ) := by
      intro M
      -- First prove `∑_{k=1}^M k ‖aG k‖² (r^(2k) - r₀^(2k)) ≤ ∑_{n=1}^N ‖z‖^(2n)/n * t⁻¹^(2n)`
      have hstep : ∀ (r₀ r t : ℝ), 0 < r₀ → r₀ < r → r < 1 → 0 < t → t < 1 →
          ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 * (r ^ (2 * k) - r₀ ^ (2 * k)) ≤
            ∑ n ∈ Finset.Icc 1 N, ‖z‖ ^ (2 * n) / (n : ℝ) * t⁻¹ ^ (2 * n) := by
        intro r₀ r t hr₀ hr₀r hr1 ht0 ht1
        set Ann : Set ℂ := {w : ℂ | r₀ < ‖w‖ ∧ ‖w‖ < r}
        have hAnn_open : IsOpen Ann :=
          (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
        have hψ_diff_Ann : DifferentiableOn ℂ ψ Ann := by
          intro w hw
          have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := by
            rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hw.2 hr1
          have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_trans hr₀ hw.1)
          have hgw_ne : g w ≠ 0 := fun h0 => hw_ne (hg_inj hw1 (Metric.mem_ball_self zero_lt_one) (h0.trans hg0.symm))
          exact ((differentiableAt_const ξ).add
            ((hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw1)).inv hgw_ne)).differentiableWithinAt
        have hψ_inj_Ann : InjOn ψ Ann := by
          intro w₁ hw₁ w₂ hw₂ heq
          have h1 : w₁ ∈ Metric.ball (0 : ℂ) 1 := by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hw₁.2 hr1
          have h2 : w₂ ∈ Metric.ball (0 : ℂ) 1 := by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hw₂.2 hr1
          have hinv_eq : (g w₁)⁻¹ = (g w₂)⁻¹ := by
            dsimp [ψ] at heq; linear_combination heq
          exact hg_inj h1 h2 (inv_injective hinv_eq)
        have hψ_open : IsOpen (ψ '' Ann) := by
          have hnot_const : ¬ ∃ c : ℂ, ∀ w ∈ Ann, ψ w = c := by
            rintro ⟨c, hc⟩
            set ρm := (r₀ + r) / 2
            have hρm_gt : r₀ < ρm := by dsimp [ρm]; linarith
            have hρm_lt : ρm < r := by dsimp [ρm]; linarith
            have h1 : (ρm : ℂ) ∈ Ann := by
              change r₀ < ‖(ρm : ℂ)‖ ∧ ‖(ρm : ℂ)‖ < r
              rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact ⟨hρm_gt, hρm_lt⟩
            have h2 : (-(ρm : ℂ)) ∈ Ann := by
              change r₀ < ‖-(ρm : ℂ)‖ ∧ ‖-(ρm : ℂ)‖ < r
              rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact ⟨hρm_gt, hρm_lt⟩
            have heq := hψ_inj_Ann h1 h2 ((hc _ h1).trans (hc _ h2).symm)
            have hre := congr_arg Complex.re heq
            simp only [Complex.ofReal_re, Complex.neg_re] at hre
            linarith
          -- `ψ` is open on `Ann` since it is injective holomorphic (use `AnalyticOnNhd.is_constant_or_isOpen` on each ball in `Ann`)
          rw [isOpen_iff_mem_nhds]
          rintro _ ⟨w, hw, rfl⟩
          obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hAnn_open w hw
          have hnot_c : ¬ ∃ c : ℂ, ∀ u ∈ Metric.ball w δ, ψ u = c := by
            rintro ⟨c, hc⟩
            have h1 : w + (δ / 2 : ℂ) ∈ Metric.ball w δ := by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_div, Complex.norm_real,
                Real.norm_of_nonneg hδ.le, Complex.norm_ofNat]
              linarith
            have := hψ_inj_Ann (hball_sub (Metric.mem_ball_self hδ)) (hball_sub h1)
              ((hc _ (Metric.mem_ball_self hδ)).trans (hc _ h1).symm)
            have hre := congr_arg Complex.re this; simp at hre; linarith
          have hopen_b := ((hψ_diff_Ann.mono hball_sub).analyticOnNhd Metric.isOpen_ball |>.is_constant_or_isOpen
            (convex_ball w δ).isPreconnected).resolve_left hnot_c (Metric.ball w δ) subset_rfl Metric.isOpen_ball
          exact Filter.mem_of_superset (hopen_b.mem_nhds ⟨w, Metric.mem_ball_self hδ, rfl⟩)
            (Set.image_mono hball_sub)
        have hψ_bdd : Bornology.IsBounded (ψ '' Ann) := by
          have hcomp : IsCompact {w : ℂ | r₀ ≤ ‖w‖ ∧ ‖w‖ ≤ r} :=
            (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset
              ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
              (fun w hw => by rw [Metric.mem_closedBall, dist_zero_right]; exact hw.2)
          have hcont : ContinuousOn ψ {w : ℂ | r₀ ≤ ‖w‖ ∧ ‖w‖ ≤ r} := by
            intro w hw
            have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := by
              rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hw.2 hr1
            have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr₀ hw.1)
            have hgw_ne : g w ≠ 0 := fun h0 => hw_ne (hg_inj hw1 (Metric.mem_ball_self zero_lt_one) (h0.trans hg0.symm))
            exact ((differentiableAt_const ξ).add
              ((hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw1)).inv hgw_ne)).continuousAt.continuousWithinAt
          exact (hcomp.image_of_continuousOn hcont).isBounded.subset
            (Set.image_mono (fun w hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩))
        have hψ_disj : Disjoint (ψ '' Ann) (φ '' Metric.closedBall 0 t) := by
          rw [Set.disjoint_left]
          rintro _ ⟨w, hw, rfl⟩ ⟨u, hu, heq⟩
          have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hw.2 hr1
          have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_trans hr₀ hw.1)
          exact Set.disjoint_left.mp hdisj (hφ_maps (Metric.closedBall_subset_ball ht1 hu))
            (heq ▸ hψ_maps w hw1 hw_ne)
        -- Step 1a(i): `π * ∑ k ‖aG k‖² (r^(2k) - r₀^(2k)) ≤ ∫_{Ann} ‖G'‖² = ∫_{ψ '' Ann} ‖SN'‖²`
        have h1 := dirichlet_annulus_taylor_parseval hG_diff hr₀ hr₀r hr1 M
        have h2 : ∫ w in Ann, ‖deriv G w‖ ^ 2 = ∫ W in ψ '' Ann, ‖deriv (SN N) W‖ ^ 2 := by
          rw [integral_image_holomorphic hAnn_open hψ_diff_Ann hψ_inj_Ann (fun W => ‖deriv (SN N) W‖ ^ 2)]
          refine MeasureTheory.setIntegral_congr_fun hAnn_open.measurableSet (fun w hw => ?_)
          have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hw.2 hr1
          have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_trans hr₀ hw.1)
          have hψw_ne : ψ w ≠ ξ := by
            have hgw_ne : g w ≠ 0 := fun h0 => hw_ne (hg_inj hw1 (Metric.mem_ball_self zero_lt_one) (h0.trans hg0.symm))
            dsimp [ψ]; simp [hgw_ne]
          have hev : G =ᶠ[𝓝 w] fun u => SN N (ψ u) :=
            Filter.eventually_of_mem (hAnn_open.mem_nhds hw) (fun u hu =>
              hG_eq u (by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hu.2 hr1)
                (norm_pos_iff.mp (lt_trans hr₀ hu.1)))
          have hchain : deriv G w = deriv (SN N) (ψ w) * deriv ψ w := by
            rw [hev.deriv_eq]
            exact ((hSN_diff.differentiableAt (isClosed_singleton.isOpen_compl.mem_nhds hψw_ne)).hasDerivAt.comp w
              (hψ_diff_Ann.differentiableAt (hAnn_open.mem_nhds hw)).hasDerivAt).deriv
          rw [hchain, norm_mul, mul_pow, mul_comm]
        -- Step 1a(ii): `∫_{ψ '' Ann} ‖SN'‖² ≤ boundary integral on |ζ| = t ≤ π * ∑_{n=1}^N ‖z‖^(2n)/n * t⁻¹^(2n)`
        have h3 := exterior_dirichlet_le_boundary_integral hφ_diff hφ_inj hφ0 hSN_diff hSN_decay
          ht0 ht1 hψ_open hψ_bdd hψ_disj
        -- Decompose `SN N ∘ φ = ∑_{n=1}^N (z^n / n) ζ⁻¹^n + H(ζ)` with `H` holomorphic on `𝔻`!
        have hex_H : ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 1) ∧
            ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ζ ≠ 0 →
              SN N (φ ζ) = (∑ n ∈ Finset.Icc 1 N, (z ^ n / (n : ℂ)) * ζ⁻¹ ^ n) + H ζ := by
          have hall : ∀ n : ℕ, 1 ≤ n → ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (Metric.ball 0 1) ∧
              ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ζ ≠ 0 → faberPoly φ ξ n (φ ζ) = ζ⁻¹ ^ n + h ζ :=
            fun n hn => faberPoly_laurent_holomorphic hφ_diff hφ_inj hφ0 hn
          let hn_fn : ℕ → ℂ → ℂ := fun n =>
            if hn : 1 ≤ n then Classical.choose (hall n hn) else fun _ => 0
          refine ⟨fun ζ => ∑ n ∈ Finset.Icc 1 N, hn_fn n ζ * (z ^ n / (n : ℂ)), ?_, ?_⟩
          · refine DifferentiableOn.fun_sum (fun n hn => ?_)
            have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            have hd : DifferentiableOn ℂ (hn_fn n) (Metric.ball 0 1) := by
              dsimp [hn_fn]; rw [dite_eq_left h1]; exact (Classical.choose_spec (hall n h1)).1
            exact hd.mul (differentiableOn_const _)
          · intro ζ hζ hζ_ne
            dsimp [SN]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun n hn => ?_)
            have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            have heq : faberPoly φ ξ n (φ ζ) = ζ⁻¹ ^ n + hn_fn n ζ := by
              dsimp [hn_fn]; rw [dite_eq_left h1]; exact (Classical.choose_spec (hall n h1)).2 ζ hζ hζ_ne
            rw [heq]; ring
        obtain ⟨H, hH_diff, hH_eq⟩ := hex_H
        have h4 := parseval_laurent_boundary (N := N) (c := fun n => z ^ n / (n : ℂ)) hH_diff ht0 ht1
        have hcongr_bdry :
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                star (SN N (φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) *
                deriv (fun ζ => SN N (φ ζ)) ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                star ((∑ n ∈ Finset.Icc 1 N, (z ^ n / (n : ℂ)) * ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ n) +
                  H ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
                deriv (fun ζ => (∑ n ∈ Finset.Icc 1 N, (z ^ n / (n : ℂ)) * ζ⁻¹ ^ n) + H ζ)
                  ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
          refine intervalIntegral.integral_congr (fun θ _ => ?_)
          set ζ := (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          have hζ_norm : ‖ζ‖ = t := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0),
              Complex.norm_exp_ofReal_mul_I, mul_one]
          have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := by rw [Metric.mem_ball, dist_zero_right, hζ_norm]; exact ht1
          have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp (by rw [hζ_norm]; exact ht0)
          have hev : (fun u => SN N (φ u)) =ᶠ[𝓝 ζ]
              fun u => (∑ n ∈ Finset.Icc 1 N, (z ^ n / (n : ℂ)) * u⁻¹ ^ n) + H u := by
            have hopen : IsOpen (Metric.ball (0 : ℂ) 1 \ {0}) := Metric.isOpen_ball.sdiff isClosed_singleton
            exact Filter.eventually_of_mem (hopen.mem_nhds ⟨hζ_ball, hζ_ne⟩) (fun u hu => hH_eq u hu.1 hu.2)
          rw [hH_eq ζ hζ_ball hζ_ne, hev.deriv_eq]
        rw [hcongr_bdry] at h3
        have hcomb : Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 * (r ^ (2 * k) - r₀ ^ (2 * k)) ≤
            Real.pi * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖z ^ n / (n : ℂ)‖ ^ 2 * t⁻¹ ^ (2 * n) := by
          linarith [h1, h2, h3, h4]
        have hdiv_pi := le_of_mul_le_mul_left hcomb Real.pi_pos
        refine le_trans hdiv_pi (le_of_eq ?_)
        refine Finset.sum_congr rfl (fun n hn => ?_)
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        rw [norm_div, norm_pow, Complex.norm_natCast, div_pow, ← pow_mul, mul_comm n 2]
        field_simp [hn_ne]
      -- Pass `r₀ ↓ 0`, `r ↑ 1`, `t ↑ 1`!
      have ht_lim : ∀ (r₀ r : ℝ), 0 < r₀ → r₀ < r → r < 1 →
          ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 * (r ^ (2 * k) - r₀ ^ (2 * k)) ≤
            ∑ n ∈ Finset.Icc 1 N, ‖z‖ ^ (2 * n) / (n : ℝ) := by
        intro r₀ r hr₀ hr₀r hr1
        have htend : Tendsto (fun t : ℝ => ∑ n ∈ Finset.Icc 1 N, ‖z‖ ^ (2 * n) / (n : ℝ) * t⁻¹ ^ (2 * n))
            (𝓝[<] 1) (𝓝 (∑ n ∈ Finset.Icc 1 N, ‖z‖ ^ (2 * n) / (n : ℝ))) := by
          refine tendsto_finsetSum (Finset.Icc 1 N) (fun n _ => ?_)
          have hinv : ContinuousAt (fun t : ℝ => t⁻¹ ^ (2 * n)) (1 : ℝ) :=
            (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).pow (2 * n)
          simpa using (tendsto_const_nhds.mul (hinv.tendsto.mono_left nhdsWithin_le_nhds))
        exact ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one)
          (fun t ht => hstep r₀ r t hr₀ hr₀r hr1 ht.1 ht.2))
      have hr₀_lim : ∀ r : ℝ, 0 < r → r < 1 →
          ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 * r ^ (2 * k) ≤
            ∑ n ∈ Finset.Icc 1 N, ‖z‖ ^ (2 * n) / (n : ℝ) := by
        intro r hr0 hr1
        have htend : Tendsto (fun r₀ : ℝ => ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 * (r ^ (2 * k) - r₀ ^ (2 * k)))
            (𝓝[>] 0) (𝓝 (∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 * r ^ (2 * k))) := by
          have hc : Continuous (fun r₀ : ℝ => ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 * (r ^ (2 * k) - r₀ ^ (2 * k))) := by
            fun_prop
          have hval : ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 * (r ^ (2 * k) - (0 : ℝ) ^ (2 * k)) =
              ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 * r ^ (2 * k) := by
            refine Finset.sum_congr rfl (fun k hk => ?_)
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            rw [zero_pow (by omega), sub_zero]
          simpa [hval] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        exact le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT hr0)
          (fun r₀ hr₀ => ht_lim r₀ r hr₀.1 hr₀.2 hr1))
      have htend_r : Tendsto (fun r : ℝ => ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 * r ^ (2 * k))
          (𝓝[<] 1) (𝓝 (∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2)) := by
        have hc : Continuous (fun r : ℝ => ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 * r ^ (2 * k)) := by
          fun_prop
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      exact le_of_tendsto htend_r (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one)
        (fun r hr => hr₀_lim r hr.1 hr.2))
    -- Step 1b: Cauchy–Schwarz on the Taylor series `G v = ∑_{k=1}^∞ aG k * v^k`!
    have hlog_sum : ∀ (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (K : ℕ),
        ∑ k ∈ Finset.Icc 1 K, x ^ k / (k : ℝ) ≤ Real.log (1 / (1 - x)) := by
      intro x hx0 hx1 K
      have h1mx : 0 < 1 - x := sub_pos.mpr hx1
      have hftc : Real.log (1 / (1 - x)) = ∫ s in (0 : ℝ)..x, (1 - s)⁻¹ := by
        have hd : ∀ s ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun t : ℝ => -Real.log (1 - t)) (1 - s)⁻¹ s := by
          intro s hs
          rw [Set.uIcc_of_le hx0] at hs
          have h1ms : 1 - s ≠ 0 := ne_of_gt (by linarith [hs.2])
          have h1 : HasDerivAt (fun t : ℝ => -Real.log (1 - t)) (-(-1 / (1 - s))) s :=
            (((hasDerivAt_id s).const_sub (1 : ℝ)).log h1ms).neg
          refine h1.congr_deriv ?_
          field_simp [h1ms]
        have hc : ContinuousOn (fun s : ℝ => (1 - s)⁻¹) (Set.uIcc 0 x) := by
          rw [Set.uIcc_of_le hx0]
          exact (continuousOn_const.sub continuousOn_id).inv₀ (fun s hs => ne_of_gt (show (0 : ℝ) < 1 - s by linarith [hs.2]))
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
        rw [sub_zero, Real.log_one, neg_zero, sub_zero] at h1
        rw [one_div, Real.log_inv, h1]
      rw [hftc]
      have hgeom_le : ∀ s ∈ Set.Icc (0 : ℝ) x, ∑ k ∈ Finset.range K, s ^ k ≤ (1 - s)⁻¹ := by
        intro s hs
        have h1ms : 0 < 1 - s := by linarith [hs.2]
        rw [geom_sum_eq (ne_of_lt (by linarith [hs.2] : s < 1))]
        have h1 : (s ^ K - 1) / (s - 1) = (1 - s ^ K) / (1 - s) := by
          field_simp [ne_of_gt h1ms, show s - 1 ≠ 0 by linarith]; ring
        rw [h1, inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hs.1 K]) (le_of_lt h1ms)
      have hint_sum : (∫ s in (0 : ℝ)..x, ∑ k ∈ Finset.range K, s ^ k) =
          ∑ k ∈ Finset.Icc 1 K, x ^ k / (k : ℝ) := by
        rw [intervalIntegral.integral_finsetSum (fun k _ => (continuous_pow k).intervalIntegrable _ _)]
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro k₁ _ k₂ _ h; omega
        · intro m hm; rw [Finset.mem_Icc] at hm
          exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _
          rw [integral_pow_real, zero_pow (Nat.succ_ne_zero k), sub_zero]
      rw [← hint_sum]
      exact intervalIntegral.integral_mono_on hx0
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hx0]
          exact (continuousOn_const.sub continuousOn_id).inv₀ (fun s hs => ne_of_gt (show (0 : ℝ) < 1 - s by linarith [hs.2]))))
        hgeom_le
    -- Taylor local sums of `G` at `v` converge to `G v = SN N (ψ v)`
    have hG_sum := Complex.hasSum_taylorSeries_on_ball hG_diff hv
    have hG_partial : Tendsto (fun M => ∑ k ∈ Finset.Icc 1 M, aG k * v ^ k) atTop (𝓝 (G v)) := by
      have hterm : ∀ k : ℕ, ((k.factorial : ℂ)⁻¹ • (v - 0) ^ k • iteratedDeriv k G 0) = aG k * v ^ k := by
        intro k
        dsimp [aG]
        simp only [sub_zero]
        ring
      have h0 : aG 0 = 0 := by simp [aG, hG0]
      have hshift : ∀ M : ℕ,
          ∑ k ∈ Finset.range (M + 1), ((k.factorial : ℂ)⁻¹ • (v - 0) ^ k • iteratedDeriv k G 0) =
          ∑ k ∈ Finset.Icc 1 M, aG k * v ^ k := by
        intro M
        simp_rw [hterm]
        rw [Finset.sum_range_succ', h0, zero_mul, add_zero]
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro k₁ _ k₂ _ h; omega
        · intro m hm; rw [Finset.mem_Icc] at hm
          exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      exact (hG_sum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr hshift
    rw [← hG_eq v hv hv_ne]
    refine le_of_tendsto ((continuous_norm.tendsto _).comp hG_partial) (Filter.Eventually.of_forall (fun M => ?_))
    -- Cauchy–Schwarz on `∑_{k=1}^M ‖aG k‖ * ‖v‖^k`
    have hcs_sq : (∑ k ∈ Finset.Icc 1 M, ‖aG k‖ * ‖v‖ ^ k) ^ 2 ≤
        (∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2) *
          (∑ k ∈ Finset.Icc 1 M, ‖v‖ ^ (2 * k) / (k : ℝ)) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 M)
        (fun k => Real.sqrt (k : ℝ) * ‖aG k‖)
        (fun k => ‖v‖ ^ k / Real.sqrt (k : ℝ))
      have hlhs : ∑ k ∈ Finset.Icc 1 M, (Real.sqrt (k : ℝ) * ‖aG k‖) * (‖v‖ ^ k / Real.sqrt (k : ℝ)) =
          ∑ k ∈ Finset.Icc 1 M, ‖aG k‖ * ‖v‖ ^ k := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hsqne : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hkpos)
        field_simp [hsqne]
      have hrhs1 : ∑ k ∈ Finset.Icc 1 M, (Real.sqrt (k : ℝ) * ‖aG k‖) ^ 2 =
          ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      have hrhs2 : ∑ k ∈ Finset.Icc 1 M, (‖v‖ ^ k / Real.sqrt (k : ℝ)) ^ 2 =
          ∑ k ∈ Finset.Icc 1 M, ‖v‖ ^ (2 * k) / (k : ℝ) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg k), ← pow_mul, mul_comm k 2]
      rw [hlhs, hrhs1, hrhs2] at h1
      exact h1
    have hbound1 : ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 ≤ Real.log (1 / (1 - ‖z‖ ^ 2)) := by
      refine le_trans (hdir_bound M) ?_
      have hpow : ∀ n : ℕ, ‖z‖ ^ (2 * n) / (n : ℝ) = (‖z‖ ^ 2) ^ n / (n : ℝ) := fun n => by
        rw [← pow_mul]
      simp_rw [hpow]
      exact hlog_sum (‖z‖ ^ 2) (sq_nonneg _) (by nlinarith [norm_nonneg z]) N
    have hbound2 : ∑ k ∈ Finset.Icc 1 M, ‖v‖ ^ (2 * k) / (k : ℝ) ≤ Real.log (1 / (1 - ‖v‖ ^ 2)) := by
      have hpow : ∀ k : ℕ, ‖v‖ ^ (2 * k) / (k : ℝ) = (‖v‖ ^ 2) ^ k / (k : ℝ) := fun k => by
        rw [← pow_mul]
      simp_rw [hpow]
      exact hlog_sum (‖v‖ ^ 2) (sq_nonneg _) (by nlinarith [norm_nonneg v]) M
    have htri : ‖∑ k ∈ Finset.Icc 1 M, aG k * v ^ k‖ ≤ ∑ k ∈ Finset.Icc 1 M, ‖aG k‖ * ‖v‖ ^ k := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun k _ => by rw [norm_mul, norm_pow]))
    have hprod_le : (∑ k ∈ Finset.Icc 1 M, ‖aG k‖ * ‖v‖ ^ k) ^ 2 ≤
        Real.log (1 / (1 - ‖z‖ ^ 2)) * Real.log (1 / (1 - ‖v‖ ^ 2)) :=
      le_trans hcs_sq (mul_le_mul hbound1 hbound2
        (Finset.sum_nonneg (fun _ _ => by positivity))
        (Real.log_nonneg (by rw [one_div]; exact one_le_inv₀ (by nlinarith [norm_nonneg z]) |>.mpr (by nlinarith [norm_nonneg z]))))
    exact le_trans htri (Real.le_sqrt_of_sq_le hprod_le)
  -- Step 2: Show `SN N (ψ v) → L` where `exp(-L) = (ψ v - φ z) / (ψ v - ξ)`!
  set L : ℂ := ∫ t in (0 : ℝ)..1, z * deriv φ ((t : ℂ) * z) / (ψ v - φ ((t : ℂ) * z))
  have hSN_lim : Tendsto (fun N => SN N (ψ v)) atTop (𝓝 L) := by
    have hquot_diff : DifferentiableOn ℂ (fun u => deriv φ u / (ψ v - φ u)) (Metric.ball 0 1) :=
      ((hφ_diff.analyticOnNhd Metric.isOpen_ball).deriv.differentiableOn).div
        ((differentiableOn_const (ψ v)).sub hφ_diff) (fun u hu => sub_ne_zero.mpr (hψv_ne_φ u hu))
    set rz : ℝ := (‖z‖ + 1) / 2
    have hrz0 : 0 < rz := by dsimp [rz]; linarith [norm_nonneg z]
    have hrz1 : rz < 1 := by dsimp [rz]; linarith
    -- Uniformly bounded Taylor local sums on `[0, 1]` allow swapping `lim_{N → ∞}` and `∫_0^1`
    obtain ⟨B0, hB0⟩ := ((isCompact_closedBall (0 : ℂ) rz).image_of_continuousOn
      (hquot_diff.continuousOn.mono (Metric.closedBall_subset_ball hrz1))).isBounded.subset_closedBall (0 : ℂ)
    set B := max B0 0
    have hB_nn : 0 ≤ B := le_max_right _ _
    have hz_rz : ‖z‖ / rz < 1 := (div_lt_one hrz0).mpr (by dsimp [rz]; linarith)
    have hSN_int : ∀ N : ℕ, SN N (ψ v) =
        ∫ t in (0 : ℝ)..1, ∑ n ∈ Finset.Icc 1 N, faberPoly φ ξ n (ψ v) * (z ^ n * (t : ℂ) ^ (n - 1)) := by
      intro N
      have hci : ∀ n ∈ Finset.Icc 1 N,
          IntervalIntegrable (fun t : ℝ => faberPoly φ ξ n (ψ v) * (z ^ n * (t : ℂ) ^ (n - 1))) volume 0 1 :=
        fun n _ => (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum hci]
      dsimp [SN]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hpow_int : (∫ t in (0 : ℝ)..1, ((t : ℂ) ^ (n - 1))) = ((n : ℂ))⁻¹ := by
        have hreal : (∫ t in (0 : ℝ)..1, t ^ (n - 1)) = ((n : ℝ))⁻¹ := by
          rw [integral_pow_real, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.sub_add_cancel hn1, one_div]
        have hcomp := Complex.ofRealCLM.intervalIntegral_comp_comm
          ((continuous_pow (n - 1)).intervalIntegrable (μ := volume) (0 : ℝ) 1)
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_pow] at hcomp
        rw [hcomp, hreal, Complex.ofReal_inv, Complex.ofReal_natCast]
      rw [hpow_int]; ring
    simp_rw [hSN_int]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ => ‖z‖ * B / (1 - ‖z‖ / rz)) ?_ ?_ intervalIntegrable_const ?_
    · exact Filter.Eventually.of_forall (fun N => (continuous_finsetSum _ (fun _ _ => by fun_prop)).aestronglyMeasurable)
    · refine Filter.Eventually.of_forall (fun N => Filter.Eventually.of_forall (fun t ht => ?_))
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hfp_le : ∀ n : ℕ, 1 ≤ n → ‖faberPoly φ ξ n (ψ v)‖ ≤ B / rz ^ (n - 1) := by
        intro n hn
        rw [faberPoly_eq_taylor_coeff hφ_diff hφ0 hψv_ne_ξ hn, norm_mul, norm_inv, Complex.norm_natCast]
        have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n - 1) hrz0
          (hquot_diff.diffContOnCl_ball (Metric.closedBall_subset_ball hrz1))
          (fun w hw => le_trans (by
            have h := hB0 ⟨w, Metric.sphere_subset_closedBall hw, rfl⟩
            simpa [Metric.mem_closedBall, dist_zero_right] using h) (le_max_left B0 0))
        have hfac_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n - 1)
        calc
          ((n - 1).factorial : ℝ)⁻¹ * ‖iteratedDeriv (n - 1) (fun u => deriv φ u / (ψ v - φ u)) 0‖
              ≤ ((n - 1).factorial : ℝ)⁻¹ * (((n - 1).factorial : ℝ) * B / rz ^ (n - 1)) :=
                mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hfac_pos))
          _ = B / rz ^ (n - 1) := by field_simp [ne_of_gt hfac_pos]
      calc
        ‖∑ n ∈ Finset.Icc 1 N, faberPoly φ ξ n (ψ v) * (z ^ n * (t : ℂ) ^ (n - 1))‖
            ≤ ∑ n ∈ Finset.Icc 1 N, ‖faberPoly φ ξ n (ψ v) * (z ^ n * (t : ℂ) ^ (n - 1))‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖z‖ * B * (‖z‖ / rz) ^ (n - 1) := by
            refine Finset.sum_le_sum (fun n hn => ?_)
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt ht.1), div_pow]
            have ht_pow : t ^ (n - 1) ≤ 1 := pow_le_one₀ (le_of_lt ht.1) ht.2
            have hz_pow : ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) := by
              conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
              ring
            calc
              ‖faberPoly φ ξ n (ψ v)‖ * (‖z‖ ^ n * t ^ (n - 1))
                  ≤ (B / rz ^ (n - 1)) * (‖z‖ ^ n * 1) :=
                    mul_le_mul (hfp_le n hn1) (mul_le_mul_of_nonneg_left ht_pow (pow_nonneg (norm_nonneg z) n))
                      (mul_nonneg (pow_nonneg (norm_nonneg z) n) (pow_nonneg (le_of_lt ht.1) _))
                      (div_nonneg hB_nn (pow_nonneg (le_of_lt hrz0) _))
              _ = ‖z‖ * B * (‖z‖ ^ (n - 1) / rz ^ (n - 1)) := by rw [hz_pow]; ring
        _ = ‖z‖ * B * ∑ m ∈ Finset.range N, (‖z‖ / rz) ^ m := by
            rw [← Finset.mul_sum]; congr 1
            refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
            · intro n hn; rw [Finset.mem_Icc] at hn; exact Finset.mem_range.mpr (by omega)
            · intro n₁ hn₁ n₂ hn₂ h; rw [Finset.mem_Icc] at hn₁ hn₂; omega
            · intro m hm; rw [Finset.mem_range] at hm
              exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro _ _; rfl
        _ ≤ ‖z‖ * B / (1 - ‖z‖ / rz) := by
            rw [geom_sum_eq (ne_of_lt hz_rz)]
            rw [show ‖z‖ * B / (1 - ‖z‖ / rz) = ‖z‖ * B * (1 - ‖z‖ / rz)⁻¹ from div_eq_mul_inv _ _]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg z) hB_nn)
            have h1m : 0 < 1 - ‖z‖ / rz := sub_pos.mpr hz_rz
            have h1 : ((‖z‖ / rz) ^ N - 1) / (‖z‖ / rz - 1) = (1 - (‖z‖ / rz) ^ N) / (1 - ‖z‖ / rz) := by
              rw [← neg_div_neg_eq]; congr 1 <;> ring
            rw [h1, inv_eq_one_div]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (div_nonneg (norm_nonneg z) (le_of_lt hrz0)) N])
              (le_of_lt h1m)
    · refine Filter.Eventually.of_forall (fun t ht => ?_)
      rw [Set.uIoc_of_le zero_le_one] at ht
      have htz_ball : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt ht.1)]
        nlinarith [ht.2, norm_nonneg z, hz1]
      have hsum_t := Complex.hasSum_taylorSeries_on_ball hquot_diff htz_ball
      have hterm_t : ∀ m : ℕ,
          ((m.factorial : ℂ)⁻¹ • ((t : ℂ) * z - 0) ^ m •
              iteratedDeriv m (fun u => deriv φ u / (ψ v - φ u)) 0) =
            faberPoly φ ξ (m + 1) (ψ v) * ((t : ℂ) * z) ^ m := by
        intro m
        rw [faberPoly_eq_taylor_coeff hφ_diff hφ0 hψv_ne_ξ (Nat.succ_pos m)]
        simp only [Nat.succ_sub_one, sub_zero, smul_eq_mul]
        ring
      have hbij : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, faberPoly φ ξ n (ψ v) * (z ^ n * (t : ℂ) ^ (n - 1)) =
          z * ∑ m ∈ Finset.range N,
            ((m.factorial : ℂ)⁻¹ • ((t : ℂ) * z - 0) ^ m •
              iteratedDeriv m (fun u => deriv φ u / (ψ v - φ u)) 0) := by
        intro N
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
        · intro n hn; rw [Finset.mem_Icc] at hn; exact Finset.mem_range.mpr (by omega)
        · intro n₁ hn₁ n₂ hn₂ h; rw [Finset.mem_Icc] at hn₁ hn₂; omega
        · intro m hm; rw [Finset.mem_range] at hm
          exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          rw [hterm_t (n - 1), Nat.sub_add_cancel hn1, mul_pow]
          have hz_pow : z ^ n = z * z ^ (n - 1) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
            ring
          rw [hz_pow]; ring
      simp_rw [hbij]
      simpa [mul_div_assoc] using hsum_t.tendsto_sum_nat.const_mul z
  -- Step 3: Prove `Complex.exp (-L) = (ψ v - φ z) / (ψ v - ξ)` by differentiating `s ↦ (ψ v - φ(s z)) * exp(L_s)`!
  have hexp_L : Complex.exp (-L) = (ψ v - φ z) / (ψ v - ξ) := by
    let F_seg : ℝ → ℂ := fun s =>
      (ψ v - φ ((s : ℂ) * z)) *
        Complex.exp (∫ t in (0 : ℝ)..s, z * deriv φ ((t : ℂ) * z) / (ψ v - φ ((t : ℂ) * z)))
    have hcont_open : ContinuousOn (fun t : ℝ => z * deriv φ ((t : ℂ) * z) / (ψ v - φ ((t : ℂ) * z)))
        {t : ℝ | |t| * ‖z‖ < 1} := by
      have hmaps : MapsTo (fun t : ℝ => (t : ℂ) * z) {t : ℝ | |t| * ‖z‖ < 1} (Metric.ball 0 1) := fun t ht => by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact ht
      exact (continuousOn_const.mul ((hφ_diff.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn hmaps)).div
        (continuousOn_const.sub (hφ_diff.continuousOn.comp
          (Complex.continuous_ofReal.mul continuous_const).continuousOn hmaps))
        (fun t ht => sub_ne_zero.mpr (hψv_ne_φ _ (hmaps ht)))
    have hopen_set : IsOpen {t : ℝ | |t| * ‖z‖ < 1} :=
      isOpen_lt (continuous_abs.mul continuous_const) continuous_const
    have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ {t : ℝ | |t| * ‖z‖ < 1} := fun t ht => by
      change |t| * ‖z‖ < 1
      rw [abs_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg z, hz1]
    have hcont_int : ContinuousOn (fun t : ℝ => z * deriv φ ((t : ℂ) * z) / (ψ v - φ ((t : ℂ) * z))) (Set.Icc 0 1) :=
      hcont_open.mono hIcc_sub
    have hderiv0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt F_seg 0 (Set.Icc 0 1) s := by
      intro s hs
      have hsz_ball : (s : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        nlinarith [hs.2, norm_nonneg z, hz1]
      have h1 : HasDerivAt (fun t : ℝ => ψ v - φ ((t : ℂ) * z)) (-(deriv φ ((s : ℂ) * z) * z)) s := by
        have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z s := by
          simpa [one_mul] using (hasDerivAt_id s).ofReal_comp.mul_const z
        have hφ_c := (hφ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hsz_ball)).hasDerivAt.complexToReal_fderiv.comp_hasDerivAt s hlin
        simpa [smul_apply, one_apply_eq_self, smul_eq_mul] using hφ_c.const_sub (ψ v)
      have h2_at : HasDerivAt
          (fun u : ℝ => ∫ t in (0 : ℝ)..u, z * deriv φ ((t : ℂ) * z) / (ψ v - φ ((t : ℂ) * z)))
          (z * deriv φ ((s : ℂ) * z) / (ψ v - φ ((s : ℂ) * z))) s := by
        refine intervalIntegral.integral_hasDerivAt_right ?_ ?_
          (hcont_open.continuousAt (hopen_set.mem_nhds (hIcc_sub hs)))
        · exact (hcont_int.mono (by rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc_right hs.2)).intervalIntegrable
        · exact ContinuousOn.stronglyMeasurableAtFilter hopen_set hcont_open s (hIcc_sub hs)
      have h2 := h2_at.hasDerivWithinAt (s := Set.Icc 0 1)
      have h3 := (h1.hasDerivWithinAt).mul h2.cexp
      convert h3 using 1
      have hne : ψ v - φ ((s : ℂ) * z) ≠ 0 := sub_ne_zero.mpr (hψv_ne_φ _ hsz_ball)
      field_simp [hne]
      ring
    have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hderiv0 s hs).differentiableWithinAt)
      (fun s hs => by
        rw [(hderiv0 s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
        ext; simp)
      (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1) (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    have hF1 : F_seg 1 = (ψ v - φ z) * Complex.exp L := by simp [F_seg, L]
    have hF0 : F_seg 0 = ψ v - ξ := by simp [F_seg, hφ0]
    rw [hF1, hF0] at hconst
    have hne : ψ v - ξ ≠ 0 := sub_ne_zero.mpr hψv_ne_ξ
    rw [Complex.exp_neg, eq_div_iff hne]
    calc
      (Complex.exp L)⁻¹ * (ψ v - ξ) = (Complex.exp L)⁻¹ * ((ψ v - φ z) * Complex.exp L) := by rw [← hconst]
      _ = ψ v - φ z := by
            rw [mul_left_comm, inv_mul_cancel₀ (Complex.exp_ne_zero L), mul_one]
  -- Step 4: Conclude `√((1 - |z|²)(1 - |v|²)) ≤ ‖ψ v - φ z‖ / ‖ψ v - ξ‖`!
  have hL_le : ‖L‖ ≤ Real.sqrt (Real.log (1 / (1 - ‖z‖ ^ 2)) * Real.log (1 / (1 - ‖v‖ ^ 2))) :=
    le_of_tendsto ((continuous_norm.tendsto L).comp hSN_lim) (Filter.Eventually.of_forall hSN_bound)
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1v : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have hlogz_nn : 0 ≤ Real.log (1 / (1 - ‖z‖ ^ 2)) :=
    Real.log_nonneg ((one_le_div h1z).mpr (by nlinarith [norm_nonneg z]))
  have hlogv_nn : 0 ≤ Real.log (1 / (1 - ‖v‖ ^ 2)) :=
    Real.log_nonneg ((one_le_div h1v).mpr (by nlinarith [norm_nonneg v]))
  have ham_gm : Real.sqrt (Real.log (1 / (1 - ‖z‖ ^ 2)) * Real.log (1 / (1 - ‖v‖ ^ 2))) ≤
      (Real.log (1 / (1 - ‖z‖ ^ 2)) + Real.log (1 / (1 - ‖v‖ ^ 2))) / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg (Real.log (1 / (1 - ‖z‖ ^ 2)) - Real.log (1 / (1 - ‖v‖ ^ 2)))]
  have hL_amgm : ‖L‖ ≤ Real.log (1 / Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖v‖ ^ 2))) := by
    refine le_trans hL_le (le_trans ham_gm (le_of_eq ?_))
    rw [← Real.log_mul (ne_of_gt (div_pos one_pos h1z)) (ne_of_gt (div_pos one_pos h1v)),
      one_div_mul_one_div, Real.log_div one_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (mul_pos h1z h1v))),
      Real.log_one, zero_sub, Real.log_sqrt (le_of_lt (mul_pos h1z h1v)),
      Real.log_div one_ne_zero (ne_of_gt (mul_pos h1z h1v)), Real.log_one, zero_sub]
    ring
  have hre_ge : -Real.log (1 / Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖v‖ ^ 2))) ≤ (-L).re := by
    rw [Complex.neg_re]
    linarith [Complex.re_le_norm L]
  have hexp_ge : Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖v‖ ^ 2)) ≤ ‖Complex.exp (-L)‖ := by
    rw [Complex.norm_exp]
    have hsqrt_pos : 0 < Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖v‖ ^ 2)) :=
      Real.sqrt_pos.mpr (mul_pos h1z h1v)
    have hlhs : Real.exp (-Real.log (1 / Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖v‖ ^ 2)))) =
        Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖v‖ ^ 2)) := by
      rw [one_div, Real.log_inv, neg_neg, Real.exp_log hsqrt_pos]
    rw [← hlhs]
    exact Real.exp_le_exp.mpr hre_ge
  rwa [hexp_L, norm_div] at hexp_ge

end DualSmale.Proofs
end
