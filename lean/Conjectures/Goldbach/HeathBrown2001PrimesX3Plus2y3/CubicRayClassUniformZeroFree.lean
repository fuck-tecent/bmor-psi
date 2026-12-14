import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRayClassSiegel

/-!
# M-Uniform Siegel-Walfisz Zero-Free Region and Logarithmic Derivative Bounds

This module proves the modulus-uniform zero-free region and logarithmic derivative bounds
for all ray-class Hecke L-functions `rayHeckeLExt χ j k s` of `Q(2^(1/3))`:

1. `landau_logDeriv_disk_two`: Two-zero Landau log-derivative inequality on a disk
   (via one Blaschke factor division + `landau_logDeriv_disk`).
2. `rayHeckeLExt_zero_free_region_uniform`: For every `ε > 0`, there exist `c₀, C_ε > 0`
   such that for all `M >= 1`, `χ : RayChar M`, `(j, k) : ℤ × ℤ`, and `s : ℂ` with
   `χ.isNontrivial ∨ (j, k) ≠ (0, 0) ∨ s ≠ 1`, `rayHeckeLExt χ j k s ≠ 0` whenever
   `1 - min (c₀ / Real.log (M * (|j| + |k| + |s.im| + 4))) (C_ε * M^(-ε)) <= s.re <= 2`.
3. `norm_logDeriv_rayHeckeLExt_uniform`: Corresponding modulus-uniform bounds on
   `‖L'/L(s, χ, j, k)‖` (for nontrivial `(χ, j, k)`) and `‖L'/L(s, χ, 0, 0) + 1/(s - 1)‖`
   (for trivial `χ`) on the half-width zero-free region.
-/

open Complex Filter Topology

namespace HeathBrown2001

noncomputable section

/-! ## Section 1: Two-Zero Landau Inequality on a Disk -/

/-- **Two-Zero Landau Log-Derivative Inequality on a Disk**:
    If `f` is holomorphic on `closedBall s₀ R`, `f s₀ ≠ 0`, `‖f z / f s₀‖ <= M` on `closedBall s₀ R`,
    `f` has no zeros on the right half of `closedBall s₀ (R/2)`, and `ρ₁ ≠ ρ₂` are two distinct zeros
    of `f` in `closedBall s₀ (R/4)`, then
    `-Re(f'(s₀)/f(s₀)) <= 4 * log M / R - (15/16) * (Re((s₀ - ρ₁)⁻¹) + Re((s₀ - ρ₂)⁻¹))`. -/
theorem landau_logDeriv_disk_two {f : ℂ → ℂ} {s₀ ρ₁ ρ₂ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 1 < M)
    (hf_diff : DifferentiableOn ℂ f (Metric.closedBall s₀ R))
    (hf0 : f s₀ ≠ 0)
    (hbound : ∀ z ∈ Metric.closedBall s₀ R, ‖f z / f s₀‖ ≤ M)
    (hright : ∀ z ∈ Metric.closedBall s₀ (R / 2), s₀.re ≤ z.re → f z ≠ 0)
    (hρ₁_mem : ρ₁ ∈ Metric.closedBall s₀ (R / 4)) (hfρ₁ : f ρ₁ = 0)
    (hρ₂_mem : ρ₂ ∈ Metric.closedBall s₀ (R / 4)) (hfρ₂ : f ρ₂ = 0)
    (hρ_ne : ρ₁ ≠ ρ₂) :
    -(deriv f s₀ / f s₀).re ≤
      4 * Real.log M / R - (15 : ℝ) / 16 * (((s₀ - ρ₁)⁻¹).re + ((s₀ - ρ₂)⁻¹).re) := by
  have hρ₁_norm : ‖ρ₁ - s₀‖ ≤ R / 4 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hρ₁_mem
  have hρ₁_lt : ‖ρ₁ - s₀‖ < R := by linarith
  have hρ₁_re : ρ₁.re < s₀.re := by
    by_contra hle
    exact hright ρ₁ (Metric.closedBall_subset_closedBall (by linarith) hρ₁_mem) (not_lt.mp hle) hfρ₁
  have hρ₁_ne_s0 : ρ₁ ≠ s₀ := fun h0 => by rw [h0] at hρ₁_re; exact lt_irrefl _ hρ₁_re
  have hR_ne : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  -- Divide `f` by the single Blaschke factor `B₁(z) = blaschkeFactor s₀ ρ₁ R z`:
  let g : ℂ → ℂ := fun z =>
    dslope f ρ₁ z * (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ₁ - s₀) * (z - s₀)) / (R : ℂ))
  have hf_eq_mul : ∀ z ∈ Metric.closedBall s₀ R, f z = g z * blaschkeFactor s₀ ρ₁ R z := by
    intro z hz
    have hden_ne := blaschkeFactor_den_ne_zero hR hρ₁_lt
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
    by_cases hz1 : z = ρ₁
    · subst hz1; simp [hfρ₁, blaschkeFactor]
    · dsimp only [g, blaschkeFactor]
      rw [dslope_of_ne _ hz1, slope_def_field, hfρ₁, sub_zero]
      have hne : z - ρ₁ ≠ 0 := sub_ne_zero.mpr hz1
      field_simp [hne, hR_ne, hden_ne]
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall s₀ R) := by
    have hopen : IsOpen (Metric.ball s₀ R) := Metric.isOpen_ball
    have hρ₁_ball : ρ₁ ∈ Metric.ball s₀ R := by
      rw [Metric.mem_ball, dist_eq_norm]; exact hρ₁_lt
    -- `dslope f ρ₁` is differentiable on `closedBall s₀ R`:
    have hdslope_diff : DifferentiableOn ℂ (dslope f ρ₁) (Metric.closedBall s₀ R) := by
      intro z hz
      by_cases hz1 : z = ρ₁
      · subst z
        have hds_ball : DifferentiableOn ℂ (dslope f ρ₁) (Metric.ball s₀ R) :=
          (Complex.differentiableOn_dslope (hopen.mem_nhds hρ₁_ball)).mpr
            (hf_diff.mono Metric.ball_subset_closedBall)
        exact (hds_ball ρ₁ hρ₁_ball).differentiableAt (hopen.mem_nhds hρ₁_ball) |>.differentiableWithinAt
      · have hev : dslope f ρ₁ =ᶠ[𝓝 z] fun w => (w - ρ₁)⁻¹ * (f w - f ρ₁) := by
          filter_upwards [isOpen_ne.mem_nhds hz1] with w hw
          rw [dslope_of_ne _ hw, slope_def_field, div_eq_inv_mul]
        have h1 : DifferentiableWithinAt ℂ (fun w => (w - ρ₁)⁻¹ * (f w - f ρ₁)) (Metric.closedBall s₀ R) z :=
          ((differentiableWithinAt_id.sub (differentiableWithinAt_const ρ₁)).inv (sub_ne_zero.mpr hz1)).mul
            ((hf_diff z hz).sub (differentiableWithinAt_const (f ρ₁)))
        exact h1.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds)
          (by rw [dslope_of_ne _ hz1, slope_def_field, div_eq_inv_mul])
    have hlin_diff : DifferentiableOn ℂ
        (fun z => ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ₁ - s₀) * (z - s₀)) / (R : ℂ))
        (Metric.closedBall s₀ R) :=
      (((differentiableOn_const _).sub
        ((differentiableOn_const _).mul (differentiableOn_id.sub (differentiableOn_const _)))).div_const _)
    exact hdslope_diff.mul hlin_diff
  have hB1_s0_ne : blaschkeFactor s₀ ρ₁ R s₀ ≠ 0 := by
    rw [← norm_pos_iff, norm_blaschkeFactor_at_center hR]
    exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hρ₁_ne_s0)) hR
  have hg0 : g s₀ ≠ 0 := by
    intro h0
    have := hf_eq_mul s₀ (Metric.mem_closedBall_self hR.le)
    rw [h0, zero_mul] at this
    exact hf0 this
  have hnorm_g_s0 : ‖f s₀‖ ≤ ‖g s₀‖ := by
    have heq := hf_eq_mul s₀ (Metric.mem_closedBall_self hR.le)
    have hB1_le1 : ‖blaschkeFactor s₀ ρ₁ R s₀‖ ≤ 1 := by
      rw [norm_blaschkeFactor_at_center hR, div_le_one hR]
      exact hρ₁_lt.le
    calc ‖f s₀‖ = ‖g s₀‖ * ‖blaschkeFactor s₀ ρ₁ R s₀‖ := by rw [heq, norm_mul]
      _ ≤ ‖g s₀‖ * 1 := mul_le_mul_of_nonneg_left hB1_le1 (norm_nonneg _)
      _ = ‖g s₀‖ := mul_one _
  have hg_bound : ∀ z ∈ Metric.closedBall s₀ R, ‖g z / g s₀‖ ≤ M := by
    have hfront : ∀ z ∈ frontier (Metric.ball s₀ R), ‖g z‖ ≤ M * ‖f s₀‖ := by
      intro z hz
      have hzs : z ∈ Metric.sphere s₀ R := by
        rw [Metric.mem_sphere]
        have h1 : dist z s₀ ≤ R := Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hz.1)
        have h2 : ¬ dist z s₀ < R := by
          intro hlt
          exact hz.2 ((Metric.isOpen_ball (x := s₀) (ε := R)).interior_eq.symm ▸ Metric.mem_ball.mpr hlt)
        linarith
      have hzn : ‖z - s₀‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hzs
      have hz_cl : z ∈ Metric.closedBall s₀ R := Metric.sphere_subset_closedBall hzs
      have hB1 : ‖blaschkeFactor s₀ ρ₁ R z‖ = 1 :=
        norm_blaschkeFactor_eq_one_on_sphere hR hρ₁_lt hzn
      have heq := hf_eq_mul z hz_cl
      have hfg : ‖g z‖ = ‖f z‖ := by
        have := congrArg norm heq; rw [norm_mul, hB1, mul_one] at this; exact this.symm
      rw [hfg]
      have hb := hbound z hz_cl
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hf0)] at hb
      exact hb
    have hdiff_cl : DiffContOnCl ℂ g (Metric.ball s₀ R) :=
      ⟨hg_diff.mono Metric.ball_subset_closedBall,
       hg_diff.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
    intro z hz
    have hgz : ‖g z‖ ≤ M * ‖f s₀‖ := by
      rw [← closure_ball s₀ hR.ne'] at hz
      exact Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball) hdiff_cl hfront hz
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hg0)]
    calc ‖g z‖ ≤ M * ‖f s₀‖ := hgz
      _ ≤ M * ‖g s₀‖ := mul_le_mul_of_nonneg_left hnorm_g_s0 (by linarith)
  have hg_right : ∀ z ∈ Metric.closedBall s₀ (R / 2), s₀.re ≤ z.re → g z ≠ 0 := by
    intro z hz hre h0
    have := hf_eq_mul z (Metric.closedBall_subset_closedBall (by linarith) hz)
    rw [h0, zero_mul] at this
    exact hright z hz hre this
  have hgρ₂ : g ρ₂ = 0 := by
    have hB1_ne : blaschkeFactor s₀ ρ₁ R ρ₂ ≠ 0 := by
      unfold blaschkeFactor
      have hden_ne := blaschkeFactor_den_ne_zero hR hρ₁_lt
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using
          Metric.closedBall_subset_closedBall (by linarith : R / 4 ≤ R) hρ₂_mem)
      exact div_ne_zero (mul_ne_zero hR_ne (sub_ne_zero.mpr (Ne.symm hρ_ne))) hden_ne
    have := hf_eq_mul ρ₂ (Metric.closedBall_subset_closedBall (by linarith) hρ₂_mem)
    rw [hfρ₂] at this
    exact (mul_eq_zero.mp this.symm).resolve_right hB1_ne
  have hlandau_g := (landau_logDeriv_disk hR hM hg_diff hg0 hg_bound hg_right).2 ρ₂ hρ₂_mem hgρ₂
  -- Relate `deriv f s₀ / f s₀ = deriv g s₀ / g s₀ + deriv B₁ s₀ / B₁ s₀`:
  have hld_eq : deriv f s₀ / f s₀ =
      deriv g s₀ / g s₀ + deriv (blaschkeFactor s₀ ρ₁ R) s₀ / blaschkeFactor s₀ ρ₁ R s₀ := by
    have hev : f =ᶠ[𝓝 s₀] fun z => g z * blaschkeFactor s₀ ρ₁ R z := by
      filter_upwards [Metric.closedBall_mem_nhds s₀ hR] with z hz
      exact hf_eq_mul z hz
    have hdg : DifferentiableAt ℂ g s₀ :=
      hg_diff.differentiableAt (Metric.closedBall_mem_nhds s₀ hR)
    have hdB : DifferentiableAt ℂ (blaschkeFactor s₀ ρ₁ R) s₀ :=
      (blaschkeFactor_differentiableOn hR hρ₁_lt).differentiableAt (Metric.closedBall_mem_nhds s₀ hR)
    have hdf : deriv f s₀ = deriv g s₀ * blaschkeFactor s₀ ρ₁ R s₀ +
        g s₀ * deriv (blaschkeFactor s₀ ρ₁ R) s₀ := by
      rw [hev.deriv_eq]
      exact (hdg.hasDerivAt.mul hdB.hasDerivAt).deriv
    rw [hdf, hf_eq_mul s₀ (Metric.mem_closedBall_self hR.le)]
    field_simp [hg0, hB1_s0_ne]
  have hB1_re : (15 : ℝ) / 16 * ((s₀ - ρ₁)⁻¹).re ≤
      (deriv (blaschkeFactor s₀ ρ₁ R) s₀ / blaschkeFactor s₀ ρ₁ R s₀).re := by
    rw [logDeriv_blaschkeFactor_center hR hρ₁_ne_s0]
    exact re_logDeriv_blaschkeFactor_ge_quarter hR hρ₁_norm hρ₁_re
  rw [hld_eq, Complex.add_re]
  linarith

/-! ## Section 2: Absolute-Constant Trivial & Uniform Landau Bounds -/

/-- Exact prime-power expansion of `-deriv (rayHeckeL χ j k) s / rayHeckeL χ j k s` on `{Re(s) > 1}`. -/
private lemma neg_log_deriv_rayHeckeL_eq_tsum {M : ℕ} (χ : RayChar M) (j k : ℤ) {s : ℂ}
    (hs : 1 < s.re) :
    -deriv (rayHeckeL χ j k) s / rayHeckeL χ j k s =
      ∑' n : ℕ, if 2 ≤ n then
        ∑ π ∈ primeIdealNormFinset n,
          ∑' m : ℕ, (rayGrossenchar χ j k π * (n : ℂ) ^ (-s)) ^ (m + 1) * (Real.log (n : ℝ) : ℂ)
      else 0 := by
  rw [neg_log_deriv_rayHeckeL χ j k hs]
  unfold rayPrimeDirichlet rayLogDerivDiff
  have hsum1 : Summable (fun n : ℕ => rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) := by
    refine Summable.of_norm_bounded (summable_primeIdealNormCount_log_rpow hs) fun n => ?_
    by_cases hn0 : n = 0
    · subst hn0; simp [rayPrimeCoeff_zero, primeIdealNormCount_zero]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))),
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (norm_rayPrimeCoeff_le χ j k n)
          (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))))
        (Real.rpow_nonneg hn_pos.le _)
  have hsum2 : Summable (fun n : ℕ =>
      ∑ π ∈ primeIdealNormFinset n,
        (rayGrossenchar χ j k π) ^ 2 * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(2 * s)) /
          (1 - rayGrossenchar χ j k π * (n : ℂ) ^ (-s))) := by
    have hdom : Summable (fun n : ℕ =>
        2 * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re)))) :=
      (summable_primeIdealNormCount_log_rpow (by linarith : 1 < 2 * s.re)).mul_left 2
    refine hdom.of_norm_bounded fun n => ?_
    by_cases hn2 : 2 ≤ n
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h2_le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
      have hr_half : (n : ℝ) ^ (-s.re) ≤ 1 / 2 := by
        calc (n : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) h2_le (by linarith)
          _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
      refine (norm_sum_le _ _).trans ?_
      have hle : ∀ π ∈ primeIdealNormFinset n,
          ‖(rayGrossenchar χ j k π) ^ 2 * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(2 * s)) /
            (1 - rayGrossenchar χ j k π * (n : ℂ) ^ (-s))‖ ≤
          2 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re))) := by
        intro π _
        have hz_le : ‖rayGrossenchar χ j k π * (n : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
          rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
          calc ‖rayGrossenchar χ j k π‖ * (n : ℝ) ^ (-s.re)
              ≤ 1 * (n : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right (norm_rayGrossenchar_le_one χ j k π) (by positivity)
            _ = (n : ℝ) ^ (-s.re) := one_mul _
            _ ≤ 1 / 2 := hr_half
        have hden_ge : (1 : ℝ) / 2 ≤ ‖1 - rayGrossenchar χ j k π * (n : ℂ) ^ (-s)‖ := by
          have := norm_sub_norm_le (1 : ℂ) (rayGrossenchar χ j k π * (n : ℂ) ^ (-s))
          rw [norm_one] at this; linarith
        have hnum_le : ‖(rayGrossenchar χ j k π) ^ 2 * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(2 * s))‖ ≤
            Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re)) := by
          rw [norm_mul, norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hlog_nn,
            ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
          have hre2 : (-(2 * s)).re = -(2 * s.re) := by simp
          rw [hre2]
          have h1 : ‖rayGrossenchar χ j k π‖ ^ 2 ≤ 1 := by
            have := norm_rayGrossenchar_le_one χ j k π
            nlinarith [norm_nonneg (rayGrossenchar χ j k π)]
          calc ‖rayGrossenchar χ j k π‖ ^ 2 * Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re))
              ≤ 1 * Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re)) := by gcongr
            _ = Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re)) := by ring
        rw [norm_div]
        calc ‖(rayGrossenchar χ j k π) ^ 2 * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(2 * s))‖ /
              ‖1 - rayGrossenchar χ j k π * (n : ℂ) ^ (-s)‖
            ≤ (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re))) / (1 / 2) :=
              div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
          _ = 2 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re))) := by ring
      calc ∑ π ∈ primeIdealNormFinset n,
            ‖(rayGrossenchar χ j k π) ^ 2 * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(2 * s)) /
              (1 - rayGrossenchar χ j k π * (n : ℂ) ^ (-s))‖
          ≤ ∑ _π ∈ primeIdealNormFinset n, (2 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re)))) :=
            Finset.sum_le_sum hle
        _ = (primeIdealNormCount n : ℝ) * (2 * (Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
        _ = 2 * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-(2 * s.re))) := by ring
    · have hlt : n = 0 ∨ n = 1 := by omega
      rcases hlt with rfl | rfl
      · simp [primeIdealNormFinset_zero, primeIdealNormCount_zero]
      · simp [primeIdealNormFinset_one, primeIdealNormCount_one]
  have hsum1_eq : (fun n : ℕ => rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ s) =
      fun n => rayPrimeCoeff χ j k n * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
    ext n
    by_cases hn0 : n = 0
    · subst hn0; simp [rayPrimeCoeff_zero]
    · rw [div_eq_mul_inv, Complex.cpow_neg]
  have hsum2_eq : (fun n : ℕ => ∑ π ∈ primeIdealNormFinset n,
        (rayGrossenchar χ j k π) ^ 2 * (Real.log (n : ℝ) : ℂ) /
          ((n : ℂ) ^ s * ((n : ℂ) ^ s - rayGrossenchar χ j k π))) =
      fun n => ∑ π ∈ primeIdealNormFinset n,
        (rayGrossenchar χ j k π) ^ 2 * (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-(2 * s)) /
          (1 - rayGrossenchar χ j k π * (n : ℂ) ^ (-s)) := by
    ext n
    by_cases hn2 : 2 ≤ n
    · refine Finset.sum_congr rfl fun π _ => ?_
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hns_ne : (n : ℂ) ^ s ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hn_ne h.1
      have hpow2 : (n : ℂ) ^ (-(2 * s)) = ((n : ℂ) ^ s)⁻¹ * ((n : ℂ) ^ s)⁻¹ := by
        rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ hn_ne]; congr 1; ring
      rw [hpow2, Complex.cpow_neg]
      have hden_ne : (n : ℂ) ^ s - rayGrossenchar χ j k π ≠ 0 := by
        intro h0
        have heq : (n : ℂ) ^ s = rayGrossenchar χ j k π := sub_eq_zero.mp h0
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hnorm : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        have hgt1 : 1 < (n : ℝ) ^ s.re := Real.one_lt_rpow (by exact_mod_cast (show 1 < n by omega)) (by linarith)
        have hle1 : ‖rayGrossenchar χ j k π‖ ≤ 1 := norm_rayGrossenchar_le_one χ j k π
        rw [← heq, hnorm] at hle1; linarith
      have h1mz_ne : 1 - rayGrossenchar χ j k π * ((n : ℂ) ^ s)⁻¹ ≠ 0 := by
        intro h0
        apply hden_ne
        have := congrArg (· * (n : ℂ) ^ s) h0
        simp only [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hns_ne, mul_one, zero_mul] at this
        exact this
      field_simp [hns_ne, hden_ne, h1mz_ne]
    · have hlt : n = 0 ∨ n = 1 := by omega
      rcases hlt with rfl | rfl <;> simp [primeIdealNormFinset_zero, primeIdealNormFinset_one]
  rw [hsum1_eq, hsum2_eq, ← hsum1.tsum_add hsum2]
  congr 1; ext n
  by_cases hn2 : 2 ≤ n
  · simp only [hn2, ↓reduceIte]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h2_le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    unfold rayPrimeCoeff
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    set z : ℂ := rayGrossenchar χ j k π * (n : ℂ) ^ (-s)
    have hz_lt1 : ‖z‖ < 1 := by
      dsimp only [z]
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
      have h1 : (n : ℝ) ^ (-s.re) < 1 := by
        rw [Real.rpow_neg hn_pos.le]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by linarith))
      calc ‖rayGrossenchar χ j k π‖ * (n : ℝ) ^ (-s.re)
          ≤ 1 * (n : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right (norm_rayGrossenchar_le_one χ j k π) (by positivity)
        _ = (n : ℝ) ^ (-s.re) := one_mul _
        _ < 1 := h1
    have hgeom : ∑' m : ℕ, z ^ m = (1 - z)⁻¹ := tsum_geometric_of_norm_lt_one hz_lt1
    have h1mz : 1 - z ≠ 0 := by
      intro h0
      have : z = 1 := (sub_eq_zero.mp h0).symm
      rw [this, norm_one] at hz_lt1; linarith
    have hpow2 : (n : ℂ) ^ (-(2 * s)) = ((n : ℂ) ^ (-s)) ^ 2 := by
      rw [sq, ← Complex.cpow_add _ _ (by exact_mod_cast hn_pos.ne')]
      congr 1; ring
    have hsum_m : ∑' m : ℕ, z ^ (m + 1) * (Real.log (n : ℝ) : ℂ) =
        z * (Real.log (n : ℝ) : ℂ) / (1 - z) := by
      have h1 : (fun m : ℕ => z ^ (m + 1) * (Real.log (n : ℝ) : ℂ)) =
          fun m => (z * (Real.log (n : ℝ) : ℂ)) * z ^ m := by
        ext m; rw [pow_succ']; ring
      rw [h1, tsum_mul_left, hgeom, div_eq_mul_inv]
    rw [hsum_m, hpow2]
    dsimp only [z]
    have h1mz' : 1 - rayGrossenchar χ j k π * (n : ℂ) ^ (-s) ≠ 0 := h1mz
    field_simp [h1mz']
    ring
  · simp only [hn2, ↓reduceIte]
    have hlt : n = 0 ∨ n = 1 := by omega
    rcases hlt with rfl | rfl
    · simp [rayPrimeCoeff_zero, primeIdealNormFinset_zero]
    · simp [rayPrimeCoeff_one, primeIdealNormFinset_one]

/-- Shared summability helper for the prime-power log-derivative series at real `σ > 1`. -/
private lemma summable_neg_log_deriv_terms {M : ℕ} (χ : RayChar M) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ =>
      if 2 ≤ n then
        ∑ π ∈ primeIdealNormFinset n,
          ∑' m : ℕ, (rayGrossenchar χ 0 0 π * (n : ℂ) ^ (-(σ : ℂ))) ^ (m + 1) *
            (Real.log (n : ℝ) : ℂ)
      else 0) := by
  have hdom : Summable (fun n : ℕ => 2 * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-σ))) :=
    (summable_primeIdealNormCount_log_rpow hσ).mul_left 2
  refine hdom.of_norm_bounded fun n => ?_
  by_cases hn2 : 2 ≤ n
  · simp only [hn2, ↓reduceIte]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hr_half : (n : ℝ) ^ (-σ) ≤ 1 / 2 := by
      calc (n : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hn2) (by linarith)
        _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
    refine (norm_sum_le _ _).trans ?_
    have hle : ∀ π ∈ primeIdealNormFinset n,
        ‖∑' m : ℕ, (rayGrossenchar χ 0 0 π * (n : ℂ) ^ (-(σ : ℂ))) ^ (m + 1) *
          (Real.log (n : ℝ) : ℂ)‖ ≤ 2 * (Real.log (n : ℝ) * (n : ℝ) ^ (-σ)) := by
      intro π _
      set z : ℂ := rayGrossenchar χ 0 0 π * (n : ℂ) ^ (-(σ : ℂ))
      have hz_le : ‖z‖ ≤ (n : ℝ) ^ (-σ) := by
        dsimp only [z]
        rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.neg_re, Complex.ofReal_re]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hn_pos.le _) (norm_rayGrossenchar_le_one _ 0 0 π)
      have h1 : (fun m : ℕ => z ^ (m + 1) * (Real.log (n : ℝ) : ℂ)) =
          fun m => (z * (Real.log (n : ℝ) : ℂ)) * z ^ m := by ext m; rw [pow_succ']; ring
      rw [h1, tsum_mul_left, tsum_geometric_of_norm_lt_one (by linarith : ‖z‖ < 1), norm_mul,
        norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
      have hden : (1 : ℝ) / 2 ≤ ‖1 - z‖ := by
        have := norm_sub_norm_le (1 : ℂ) z; rw [norm_one] at this; linarith
      have hinv : ‖1 - z‖⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
      calc ‖z‖ * Real.log (n : ℝ) * ‖1 - z‖⁻¹
          ≤ (n : ℝ) ^ (-σ) * Real.log (n : ℝ) * 2 := by gcongr
        _ = 2 * (Real.log (n : ℝ) * (n : ℝ) ^ (-σ)) := by ring
    calc ∑ π ∈ primeIdealNormFinset n,
          ‖∑' m : ℕ, (rayGrossenchar χ 0 0 π * (n : ℂ) ^ (-(σ : ℂ))) ^ (m + 1) *
            (Real.log (n : ℝ) : ℂ)‖
        ≤ ∑ _π ∈ primeIdealNormFinset n, (2 * (Real.log (n : ℝ) * (n : ℝ) ^ (-σ))) :=
          Finset.sum_le_sum hle
      _ = 2 * ((primeIdealNormCount n : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (-σ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; unfold primeIdealNormCount; ring
  · simp only [hn2, ↓reduceIte, norm_zero]; positivity

/-- Evaluation of `rayGrossenchar (RayChar.trivial M') 0 0 π` on nonzero `π` with `0 < sigmaReal π`. -/
private lemma rayGrossenchar_trivial_eq (M' : ℕ) {π : CubicInt} (hpos : 0 < sigmaReal π) :
    rayGrossenchar (RayChar.trivial M') 0 0 π =
      if Nat.Coprime π.norm.natAbs M' then 1 else 0 := by
  have hπ0 : π ≠ 0 := by
    intro h0; subst h0; rw [sigmaReal, map_zero] at hpos; exact lt_irrefl _ hpos
  unfold rayGrossenchar grossencharReal
  have hth : thetaOf (RayChar.trivial M') = 0 := by
    unfold thetaOf
    have hcop : Nat.Coprime CubicInt.fundUnit.norm.natAbs M' := by
      rw [CubicInt.norm_fundUnit]; simp
    have hval : (RayChar.trivial M').val CubicInt.fundUnit = 1 := by
      simp [RayChar.trivial, hcop]
    rw [hval, Complex.arg_one]; norm_num
  have hdel : deltaOf (RayChar.trivial M') = false := by
    unfold deltaOf
    have hval : (RayChar.trivial M').val (-1 : CubicInt) = 1 := by
      have : (-1 : CubicInt).norm = -1 := by decide
      simp [RayChar.trivial, this]
    rw [hval]
    have hne : (1 : ℂ) ≠ -1 := by norm_num
    simp [hne]
  rw [hth, hdel]
  simp [RayChar.trivial, hπ0]

/-- For any modulus `M >= 1` and real `σ > 1`, `-Re((L'/L)(σ, χ₀(M))) <= -Re((ζ_K'/ζ_K)(σ))`. -/
private lemma neg_logDeriv_trivial_le_zeta {M : ℕ} (hM : 1 ≤ M) {σ : ℝ} (hσ : 1 < σ) :
    -(deriv (rayHeckeL (RayChar.trivial M) 0 0) (σ : ℂ) /
        rayHeckeL (RayChar.trivial M) 0 0 (σ : ℂ)).re ≤
      -(deriv (rayHeckeL (RayChar.trivial 1) 0 0) (σ : ℂ) /
        rayHeckeL (RayChar.trivial 1) 0 0 (σ : ℂ)).re := by
  have hs : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hrew : ∀ (χ : RayChar M) (s : ℂ), -(deriv (rayHeckeL χ 0 0) s / rayHeckeL χ 0 0 s).re =
      (-deriv (rayHeckeL χ 0 0) s / rayHeckeL χ 0 0 s).re := fun χ s => by
    rw [neg_div, Complex.neg_re]
  have hrew1 : -(deriv (rayHeckeL (RayChar.trivial 1) 0 0) (σ : ℂ) /
        rayHeckeL (RayChar.trivial 1) 0 0 (σ : ℂ)).re =
      (-deriv (rayHeckeL (RayChar.trivial 1) 0 0) (σ : ℂ) /
        rayHeckeL (RayChar.trivial 1) 0 0 (σ : ℂ)).re := by
    rw [neg_div, Complex.neg_re]
  rw [hrew, hrew1,
    neg_log_deriv_rayHeckeL_eq_tsum (RayChar.trivial M) 0 0 hs,
    neg_log_deriv_rayHeckeL_eq_tsum (RayChar.trivial 1) 0 0 hs]
  have hsumm_c : ∀ (M' : ℕ), Summable (fun n : ℕ =>
      if 2 ≤ n then
        ∑ π ∈ primeIdealNormFinset n,
          ∑' m : ℕ, (rayGrossenchar (RayChar.trivial M') 0 0 π * (n : ℂ) ^ (-(σ : ℂ))) ^ (m + 1) *
            (Real.log (n : ℝ) : ℂ)
      else 0) := fun M' => summable_neg_log_deriv_terms (RayChar.trivial M') hσ
  have hsumm : ∀ (M' : ℕ), Summable (fun n : ℕ =>
      (if 2 ≤ n then
        ∑ π ∈ primeIdealNormFinset n,
          ∑' m : ℕ, (rayGrossenchar (RayChar.trivial M') 0 0 π * (n : ℂ) ^ (-(σ : ℂ))) ^ (m + 1) *
            (Real.log (n : ℝ) : ℂ)
      else 0).re) := fun M' => Complex.reCLM.summable (hsumm_c M')
  rw [Complex.re_tsum (hsumm_c M), Complex.re_tsum (hsumm_c 1)]
  refine Summable.tsum_le_tsum (fun n => ?_) (hsumm M) (hsumm 1)
  by_cases hn2 : 2 ≤ n
  · simp only [hn2, ↓reduceIte, Complex.re_sum]
    refine Finset.sum_le_sum fun π hπ => ?_
    have ⟨hcp, _⟩ := mem_primeIdealNormFinset_iff.mp hπ
    have hpos : 0 < sigmaReal π := hcp.1.1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have htriv1 : rayGrossenchar (RayChar.trivial 1) 0 0 π = 1 := by
      rw [rayGrossenchar_trivial_eq 1 hpos, ite_eq_left_iff]; intro h; exact absurd (Nat.coprime_one_right _) h
    by_cases hcop : Nat.Coprime π.norm.natAbs M
    · have htrivM : rayGrossenchar (RayChar.trivial M) 0 0 π = 1 := by
        rw [rayGrossenchar_trivial_eq M hpos, ite_eq_left_iff]; intro h; exact absurd hcop h
      simp_rw [htrivM, htriv1]
      exact le_rfl
    · have htrivM : rayGrossenchar (RayChar.trivial M) 0 0 π = 0 := by
        rw [rayGrossenchar_trivial_eq M hpos, ite_eq_right_iff]; intro h; exact absurd h hcop
      simp_rw [htrivM, htriv1, zero_mul, one_mul, zero_pow (Nat.succ_ne_zero _), zero_mul, tsum_zero, Complex.zero_re]
      have hr_lt1 : (n : ℝ) ^ (-σ) < 1 := by
        calc (n : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hn2) (by linarith)
          _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
          _ = 1 := Real.rpow_zero 2
      have hcpow : (n : ℂ) ^ (-(σ : ℂ)) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hn_pos.le]
      have hsm : Summable (fun m : ℕ => ((n : ℂ) ^ (-(σ : ℂ))) ^ (m + 1) * (Real.log (n : ℝ) : ℂ)) := by
        have h1 : Summable (fun m : ℕ => ((n : ℝ) ^ (-σ)) ^ (m + 1) * Real.log (n : ℝ)) :=
          ((summable_nat_add_iff 1).mpr
            (summable_geometric_of_lt_one (Real.rpow_nonneg hn_pos.le _) hr_lt1)).mul_right _
        refine h1.of_norm_bounded fun m => ?_
        rw [hcpow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [Complex.re_tsum hsm]
      refine tsum_nonneg fun m => ?_
      rw [hcpow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      positivity
  · simp [hn2]

/-- For a real quadratic character `χ : RayChar M` and real `σ > 1`,
    `0 <= -Re((L'/L)(σ, χ₀(M))) + -Re((L'/L)(σ, χ))`. -/
private lemma neg_logDeriv_trivial_add_realQuad_nonneg {M : ℕ} (hM : 1 ≤ M)
    {χ : RayChar M} (hrq : χ.isRealQuad) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ -(deriv (rayHeckeL (RayChar.trivial M) 0 0) (σ : ℂ) /
          rayHeckeL (RayChar.trivial M) 0 0 (σ : ℂ)).re +
        -(deriv (rayHeckeL χ 0 0) (σ : ℂ) /
          rayHeckeL χ 0 0 (σ : ℂ)).re := by
  have hs : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hrew : ∀ (χ' : RayChar M), -(deriv (rayHeckeL χ' 0 0) (σ : ℂ) / rayHeckeL χ' 0 0 (σ : ℂ)).re =
      (-deriv (rayHeckeL χ' 0 0) (σ : ℂ) / rayHeckeL χ' 0 0 (σ : ℂ)).re := fun χ' => by
    rw [neg_div, Complex.neg_re]
  rw [hrew (RayChar.trivial M), hrew χ,
    neg_log_deriv_rayHeckeL_eq_tsum (RayChar.trivial M) 0 0 hs,
    neg_log_deriv_rayHeckeL_eq_tsum χ 0 0 hs]
  have hsumm_c : ∀ (χ' : RayChar M), Summable (fun n : ℕ =>
      if 2 ≤ n then
        ∑ π ∈ primeIdealNormFinset n,
          ∑' m : ℕ, (rayGrossenchar χ' 0 0 π * (n : ℂ) ^ (-(σ : ℂ))) ^ (m + 1) *
            (Real.log (n : ℝ) : ℂ)
      else 0) := fun χ' => summable_neg_log_deriv_terms χ' hσ
  rw [← Complex.add_re, ← (hsumm_c (RayChar.trivial M)).tsum_add (hsumm_c χ),
    Complex.re_tsum ((hsumm_c (RayChar.trivial M)).add (hsumm_c χ))]
  refine tsum_nonneg fun n => ?_
  by_cases hn2 : 2 ≤ n
  · simp only [hn2, ↓reduceIte, Complex.add_re, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun π hπ => ?_
    have ⟨hcp, _⟩ := mem_primeIdealNormFinset_iff.mp hπ
    have hpos : 0 < sigmaReal π := hcp.1.1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hcpow : (n : ℂ) ^ (-(σ : ℂ)) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hn_pos.le]
    have hr_lt1 : (n : ℝ) ^ (-σ) < 1 := by
      calc (n : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hn2) (by linarith)
        _ < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
        _ = 1 := Real.rpow_zero 2
    have hsm : ∀ (χ' : RayChar M), Summable (fun m : ℕ =>
        (rayGrossenchar χ' 0 0 π * (n : ℂ) ^ (-(σ : ℂ))) ^ (m + 1) * (Real.log (n : ℝ) : ℂ)) := by
      intro χ'
      have h1 : Summable (fun m : ℕ => ((n : ℝ) ^ (-σ)) ^ (m + 1) * Real.log (n : ℝ)) :=
        ((summable_nat_add_iff 1).mpr
          (summable_geometric_of_lt_one (Real.rpow_nonneg hn_pos.le _) hr_lt1)).mul_right _
      refine h1.of_norm_bounded fun m => ?_
      rw [norm_mul, Complex.norm_pow, norm_mul, hcpow, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), Complex.norm_real, Real.norm_of_nonneg hlog_nn]
      gcongr
      exact mul_le_of_le_one_left (Real.rpow_nonneg hn_pos.le _) (norm_rayGrossenchar_le_one χ' 0 0 π)
    rw [← Complex.add_re, ← (hsm (RayChar.trivial M)).tsum_add (hsm χ),
      Complex.re_tsum ((hsm (RayChar.trivial M)).add (hsm χ))]
    refine tsum_nonneg fun m => ?_
    have hgr0 : rayGrossenchar (RayChar.trivial M) 0 0 π =
        if Nat.Coprime π.norm.natAbs M then 1 else 0 := rayGrossenchar_trivial_eq M hpos
    by_cases hcop : Nat.Coprime π.norm.natAbs M
    · have h1 := rayGrossenchar_eq_val_of_isRealQuad hM hrq hpos
      have hval := χ.val_eq_one_or_neg_one_of_isRealQuad hM hrq π hcop
      rw [hgr0, if_pos hcop, h1, hcpow]
      rcases hval with hv | hv
      · rw [hv, one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
        positivity
      · rw [hv, one_mul, neg_one_mul, neg_pow, ← Complex.ofReal_pow,
          show (-1 : ℂ) ^ (m + 1) = (((-1 : ℝ) ^ (m + 1) : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
        have hneg1 : -1 ≤ (-1 : ℝ) ^ (m + 1) := by
          rcases Nat.even_or_odd (m + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
          · rw [hk, ← two_mul, pow_mul]; norm_num
          · rw [hk, pow_add, pow_mul]; norm_num
        have hfac : ((n : ℝ) ^ (-σ)) ^ (m + 1) * Real.log (n : ℝ) +
            (-1 : ℝ) ^ (m + 1) * ((n : ℝ) ^ (-σ)) ^ (m + 1) * Real.log (n : ℝ) =
            (1 + (-1 : ℝ) ^ (m + 1)) * (((n : ℝ) ^ (-σ)) ^ (m + 1) * Real.log (n : ℝ)) := by ring
        rw [hfac]
        exact mul_nonneg (by linarith) (by positivity)
    · have hχ0 : rayGrossenchar χ 0 0 π = 0 := by
        unfold rayGrossenchar; rw [χ.eq_zero_of_not_coprime π hcop, zero_mul]
      rw [hgr0, if_neg hcop, hχ0]
      simp
  · simp [hn2]

/-- Absolute-constant pole bound for the Dedekind zeta function of `Q(2^(1/3))` (`M = 1`):
    `-(ζ_K'/ζ_K)(σ) <= 1 / (σ - 1) + K₁` for all `σ ∈ (1, 1 + 1/16]`. -/
private lemma neg_logDeriv_zeta_le_pole :
    ∃ K₁ : ℝ, 1 ≤ K₁ ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 1 + 1 / 16 →
      -(deriv (rayHeckeL (RayChar.trivial 1) 0 0) (σ : ℂ) /
          rayHeckeL (RayChar.trivial 1) 0 0 (σ : ℂ)).re ≤
        1 / (σ - 1) + K₁ := by
  obtain ⟨c₁, C₁, hc₁_pos, _, hC₁_pos, _, htriv1⟩ := norm_logDeriv_rayHeckeLExt_le (by norm_num : 1 ≤ 1)
  refine ⟨C₁ * (Real.log 4) ^ 2 + 1, by
    have : 0 ≤ C₁ * (Real.log 4) ^ 2 := by positivity
    linarith, fun σ hσ1 hσ2 => ?_⟩
  have htriv_not : ¬ (RayChar.trivial 1).isNontrivial := by
    rintro ⟨r, hr, hne⟩; exact hne (by simp [RayChar.trivial, (Finset.mem_filter.mp hr).2])
  have hσ_ne1 : (σ : ℂ) ≠ 1 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hre_lo : 1 - c₁ / Real.log (|((σ : ℂ)).im| + 4) ≤ ((σ : ℂ)).re := by
    simp only [Complex.ofReal_im, abs_zero, zero_add, Complex.ofReal_re]
    have : 0 ≤ c₁ / Real.log 4 := div_nonneg hc₁_pos.le hlog4_pos.le
    linarith
  have hbd := htriv1 (RayChar.trivial 1) (σ : ℂ) htriv_not hσ_ne1 hre_lo (by simp; linarith)
  simp only [Complex.ofReal_im, abs_zero, zero_add] at hbd
  have hev : rayHeckeLExt (RayChar.trivial 1) 0 0 =ᶠ[𝓝 (σ : ℂ)] rayHeckeL (RayChar.trivial 1) 0 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hσ1)] with z hz
    exact rayHeckeLExt_eq_of_re_gt_one (by norm_num) (RayChar.trivial 1) 0 0 hz
  rw [hev.deriv_eq, hev.self_of_nhds] at hbd
  have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans hbd)).1
  rw [Complex.add_re] at hre
  have hpole_re : (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) := by
    have hsub : (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, one_div, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  rw [hpole_re] at hre
  linarith

set_option maxHeartbeats 1200000 in
/-- **M-Uniform Landau Bounds at `s₀ = σ + iγ`** (`1 < σ <= 1 + 1/16`), with an
    **absolute** constant `K₀ >= 1` independent of `M, χ, j, k, σ, γ`! -/
private lemma landau_bound_at_s0_uniform :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧
      -- (1) Nontrivial `(χ, j, k)`: 0-zero, 1-zero, and 2-zero Landau bounds
      (∀ {M : ℕ}, 1 ≤ M → ∀ (χ : RayChar M) (j k : ℤ) (σ γ : ℝ),
        (χ.isNontrivial ∨ (j, k) ≠ (0, 0)) →
        1 < σ → σ ≤ 1 + 1 / 16 →
        let s₀ : ℂ := (σ : ℂ) + (γ : ℂ) * I;
        let H : ℝ := (M : ℝ) * ((|j| : ℝ) + (|k| : ℝ) + |γ| + 4);
        -(deriv (rayHeckeL χ j k) s₀ / rayHeckeL χ j k s₀).re ≤
          K₀ * Real.log (H / (σ - 1)) ∧
        (∀ ρ ∈ Metric.closedBall s₀ (1 / 16), rayHeckeLExt χ j k ρ = 0 →
          -(deriv (rayHeckeL χ j k) s₀ / rayHeckeL χ j k s₀).re ≤
            K₀ * Real.log (H / (σ - 1)) - (15 : ℝ) / 16 * ((s₀ - ρ)⁻¹).re) ∧
        (∀ ρ₁ ∈ Metric.closedBall s₀ (1 / 16), rayHeckeLExt χ j k ρ₁ = 0 →
          ∀ ρ₂ ∈ Metric.closedBall s₀ (1 / 16), rayHeckeLExt χ j k ρ₂ = 0 →
          ρ₁ ≠ ρ₂ →
          -(deriv (rayHeckeL χ j k) s₀ / rayHeckeL χ j k s₀).re ≤
            K₀ * Real.log (H / (σ - 1)) -
              (15 : ℝ) / 16 * (((s₀ - ρ₁)⁻¹).re + ((s₀ - ρ₂)⁻¹).re))) ∧
      -- (2) Trivial `χ` with `(j, k) = (0, 0)` at ANY `s₀ = σ + iγ` (`1 < σ <= 1 + 1/16`):
      (∀ {M : ℕ}, 1 ≤ M → ∀ (χ : RayChar M) (σ γ : ℝ),
        ¬ χ.isNontrivial →
        1 < σ → σ ≤ 1 + 1 / 16 →
        let s₀ : ℂ := (σ : ℂ) + (γ : ℂ) * I;
        let H : ℝ := (M : ℝ) * (|γ| + 4);
        -(deriv (rayHeckeL χ 0 0) s₀ / rayHeckeL χ 0 0 s₀).re ≤
          ((s₀ - 1)⁻¹).re + K₀ * Real.log (H / (σ - 1))) := by
  obtain ⟨C_ext, hCext_pos, hCext_nt, hCext_triv⟩ := norm_rayHeckeLExt_polyM
  obtain ⟨C_inv, hCinv_pos, hCinv⟩ := norm_inv_rayHeckeL_le
  set A : ℝ := max 2 (C_ext * C_inv + 1)
  have hA_gt1 : 1 < A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hA_ge : C_ext * C_inv ≤ A := le_trans (by linarith) (le_max_right _ _)
  set K₀ : ℝ := 16 * Real.log A + 160
  have hK0_ge1 : 1 ≤ K₀ := by
    have : 0 < Real.log A := Real.log_pos hA_gt1
    dsimp only [K₀]; linarith
  have hderiv_eq : ∀ {M : ℕ}, 1 ≤ M → ∀ (χ : RayChar M) (j k : ℤ) (s : ℂ), 1 < s.re →
      deriv (rayHeckeLExt χ j k) s / rayHeckeLExt χ j k s =
        deriv (rayHeckeL χ j k) s / rayHeckeL χ j k s := by
    intro M hM χ j k s hs
    have hev : rayHeckeLExt χ j k =ᶠ[𝓝 s] rayHeckeL χ j k := by
      filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds hs] with z hz
      exact rayHeckeLExt_eq_of_re_gt_one hM χ j k hz
    rw [hev.deriv_eq, hev.self_of_nhds]
  refine ⟨K₀, hK0_ge1, ?_, ?_⟩
  · -- Part 1: Nontrivial `(χ, j, k)`
    intro M hM χ j k σ γ hnt hσ1 hσ2 s₀ H
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hH_ge4 : 4 ≤ H := by
      dsimp only [H]
      have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
      have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
      have h3 : (4 : ℝ) ≤ (|j| : ℝ) + (|k| : ℝ) + |γ| + 4 := by linarith [abs_nonneg γ]
      nlinarith
    have hH_div_ge : 4 ≤ H / (σ - 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hlogH_ge1 : 1 ≤ Real.log (H / (σ - 1)) := by
      have hexp : Real.exp 1 ≤ H / (σ - 1) := Real.exp_one_lt_d9.le.trans (by linarith)
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (H / (σ - 1)) := Real.log_le_log (Real.exp_pos 1) hexp
    have hs0_re : s₀.re = σ := by simp [s₀]
    have hball_re : ∀ z ∈ Metric.closedBall s₀ (1 / 4), (3 : ℝ) / 4 ≤ z.re ∧ z.re ≤ 2 := by
      intro z hz
      have hdz : ‖z - s₀‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hre : |z.re - σ| ≤ 1 / 4 := by
        have := Complex.abs_re_le_norm (z - s₀); simp [s₀] at this; linarith
      exact ⟨by linarith [(abs_le.mp hre).1], by linarith [(abs_le.mp hre).2]⟩
    have hf_diff : DifferentiableOn ℂ (rayHeckeLExt χ j k) (Metric.closedBall s₀ (1 / 4)) :=
      fun z hz => (differentiableAt_rayHeckeLExt_nontrivial hM χ j k hnt
        (by linarith [(hball_re z hz).1])).differentiableWithinAt
    have hf0_ne : rayHeckeLExt χ j k s₀ ≠ 0 := by
      rw [rayHeckeLExt_eq_of_re_gt_one hM χ j k (by rw [hs0_re]; exact hσ1)]
      exact rayHeckeL_ne_zero_of_re_gt_one χ j k (by rw [hs0_re]; exact hσ1)
    set M_bnd : ℝ := A * (H / (σ - 1)) ^ 8
    have hMbnd_gt1 : 1 < M_bnd := by
      have h1 : (1 : ℝ) ≤ (H / (σ - 1)) ^ 8 := one_le_pow₀ (by linarith)
      dsimp only [M_bnd]; nlinarith
    have hbound : ∀ z ∈ Metric.closedBall s₀ (1 / 4),
        ‖rayHeckeLExt χ j k z / rayHeckeLExt χ j k s₀‖ ≤ M_bnd := by
      intro z hz
      have hdz : ‖z - s₀‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have ⟨hz_lo, hz_hi⟩ := hball_re z hz
      have hnorm_s0 : ‖s₀‖ ≤ σ + |γ| := by
        calc ‖s₀‖ ≤ ‖(σ : ℂ)‖ + ‖(γ : ℂ) * I‖ := norm_add_le _ _
          _ = σ + |γ| := by
              rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I,
                mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h1z_le : 1 + ‖z‖ ≤ H := by
        have htri : ‖z‖ ≤ ‖z - s₀‖ + ‖s₀‖ := by
          calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
            _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
        have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
        have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
        have hbase : 1 + ‖z‖ ≤ (|j| : ℝ) + (|k| : ℝ) + |γ| + 4 := by linarith
        dsimp only [H]
        exact hbase.trans (le_mul_of_one_le_left (by linarith [abs_nonneg γ]) hM1)
      have h1jk_le : 1 + (|j| : ℝ) + (|k| : ℝ) ≤ H := by
        have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
        have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
        have hbase : 1 + (|j| : ℝ) + (|k| : ℝ) ≤ (|j| : ℝ) + (|k| : ℝ) + |γ| + 4 := by
          linarith [abs_nonneg γ]
        dsimp only [H]
        exact hbase.trans (le_mul_of_one_le_left (by linarith [abs_nonneg γ]) hM1)
      have hM_le_H : (M : ℝ) ≤ H := by
        have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
        have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
        have hge1 : (1 : ℝ) ≤ (|j| : ℝ) + (|k| : ℝ) + |γ| + 4 := by linarith [abs_nonneg γ]
        dsimp only [H]
        exact le_mul_of_one_le_right (by linarith) hge1
      have hnum : ‖rayHeckeLExt χ j k z‖ ≤ C_ext * H ^ 8 := by
        calc ‖rayHeckeLExt χ j k z‖
            ≤ C_ext * (M : ℝ) ^ 6 * (1 + (|j| : ℝ) + (|k| : ℝ)) * (1 + ‖z‖) :=
              hCext_nt hM χ j k z hnt hz_lo hz_hi
          _ ≤ C_ext * H ^ 6 * H * H := by gcongr
          _ = C_ext * H ^ 8 := by ring
      have hinv : ‖(rayHeckeLExt χ j k s₀)⁻¹‖ ≤ C_inv / (σ - 1) := by
        rw [rayHeckeLExt_eq_of_re_gt_one hM χ j k (by rw [hs0_re]; exact hσ1)]
        exact hCinv M χ j k σ γ hσ1 (by linarith)
      have hpow_le : H ^ 8 / (σ - 1) ≤ (H / (σ - 1)) ^ 8 := by
        rw [div_pow, div_le_div_iff₀ (by linarith) (by positivity)]
        have h1 : (σ - 1) ^ 7 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have hH8_nn : 0 ≤ H ^ 8 * (σ - 1) := by positivity
        calc H ^ 8 * (σ - 1) ^ 8 = (H ^ 8 * (σ - 1)) * (σ - 1) ^ 7 := by ring
          _ ≤ (H ^ 8 * (σ - 1)) * 1 := mul_le_mul_of_nonneg_left h1 hH8_nn
          _ = H ^ 8 * (σ - 1) := mul_one _
      rw [div_eq_mul_inv, norm_mul]
      calc ‖rayHeckeLExt χ j k z‖ * ‖(rayHeckeLExt χ j k s₀)⁻¹‖
          ≤ (C_ext * H ^ 8) * (C_inv / (σ - 1)) := by gcongr
        _ = (C_ext * C_inv) * (H ^ 8 / (σ - 1)) := by ring
        _ ≤ A * (H / (σ - 1)) ^ 8 := by gcongr
    have hright : ∀ z ∈ Metric.closedBall s₀ ((1 / 4) / 2), s₀.re ≤ z.re → rayHeckeLExt χ j k z ≠ 0 := by
      intro z _ hzre
      have hz_gt1 : 1 < z.re := by linarith
      rw [rayHeckeLExt_eq_of_re_gt_one hM χ j k hz_gt1]
      exact rayHeckeL_ne_zero_of_re_gt_one χ j k hz_gt1
    have h4log : 4 * Real.log M_bnd / (1 / 4) ≤ K₀ * Real.log (H / (σ - 1)) := by
      have hlogM : Real.log M_bnd = Real.log A + 8 * Real.log (H / (σ - 1)) := by
        dsimp only [M_bnd]
        rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; push_cast; ring
      have hlogA_nn : 0 ≤ Real.log A := (Real.log_pos hA_gt1).le
      calc 4 * Real.log M_bnd / (1 / 4)
          = 16 * Real.log A + 128 * Real.log (H / (σ - 1)) := by rw [hlogM]; ring
        _ ≤ (16 * Real.log A) * Real.log (H / (σ - 1)) + 160 * Real.log (H / (σ - 1)) := by nlinarith
        _ = K₀ * Real.log (H / (σ - 1)) := by dsimp only [K₀]; ring
    have hld := landau_logDeriv_disk (by norm_num : (0 : ℝ) < 1 / 4) hMbnd_gt1 hf_diff hf0_ne hbound hright
    rw [← hderiv_eq hM χ j k s₀ (by rw [hs0_re]; exact hσ1)]
    refine ⟨hld.1.trans h4log, fun ρ hρ hzero => ?_, fun ρ₁ hρ₁ hz1 ρ₂ hρ₂ hz2 hne => ?_⟩
    · have hρ' : ρ ∈ Metric.closedBall s₀ ((1 / 4) / 4) := by
        rw [show ((1 : ℝ) / 4) / 4 = 1 / 16 by norm_num]; exact hρ
      linarith [hld.2 ρ hρ' hzero]
    · have hρ₁' : ρ₁ ∈ Metric.closedBall s₀ ((1 / 4) / 4) := by
        rw [show ((1 : ℝ) / 4) / 4 = 1 / 16 by norm_num]; exact hρ₁
      have hρ₂' : ρ₂ ∈ Metric.closedBall s₀ ((1 / 4) / 4) := by
        rw [show ((1 : ℝ) / 4) / 4 = 1 / 16 by norm_num]; exact hρ₂
      have h2 := landau_logDeriv_disk_two (by norm_num : (0 : ℝ) < 1 / 4) hMbnd_gt1
        hf_diff hf0_ne hbound hright hρ₁' hz1 hρ₂' hz2 hne
      linarith
  · -- Part 2: Trivial `χ` with `(j, k) = (0, 0)` via `f(z) = rayTrivProd χ z`
    intro M hM χ σ γ htriv hσ1 hσ2 s₀ H
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hH_ge4 : 4 ≤ H := by
      dsimp only [H]
      have : (4 : ℝ) ≤ |γ| + 4 := by linarith [abs_nonneg γ]
      nlinarith
    have hH_div_ge : 4 ≤ H / (σ - 1) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hlogH_ge1 : 1 ≤ Real.log (H / (σ - 1)) := by
      have hexp : Real.exp 1 ≤ H / (σ - 1) := by linarith [Real.exp_one_lt_d9, hH_div_ge]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (H / (σ - 1)) := Real.log_le_log (Real.exp_pos 1) hexp
    have hs0_re : s₀.re = σ := by simp [s₀]
    have hs0_ne1 : s₀ ≠ 1 := by
      intro h0; have := congrArg Complex.re h0; simp [s₀] at this; linarith
    have hball_re : ∀ z ∈ Metric.closedBall s₀ (1 / 4), (3 : ℝ) / 4 ≤ z.re ∧ z.re ≤ 2 := by
      intro z hz
      have hdz : ‖z - s₀‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hre : |z.re - σ| ≤ 1 / 4 := by
        have := Complex.abs_re_le_norm (z - s₀); simp [s₀] at this; linarith
      exact ⟨by linarith [(abs_le.mp hre).1], by linarith [(abs_le.mp hre).2]⟩
    have hf_diff : DifferentiableOn ℂ (rayTrivProd χ) (Metric.closedBall s₀ (1 / 4)) :=
      (differentiableOn_rayTrivProd hM χ htriv).mono fun z hz => by
        change (2 : ℝ) / 3 < z.re; linarith [(hball_re z hz).1]
    have hf0_ne : rayTrivProd χ s₀ ≠ 0 := by
      simp only [rayTrivProd, hs0_ne1, ↓reduceIte]
      refine mul_ne_zero (sub_ne_zero.mpr hs0_ne1) ?_
      rw [rayHeckeLExt_eq_of_re_gt_one hM χ 0 0 (by rw [hs0_re]; exact hσ1)]
      exact rayHeckeL_ne_zero_of_re_gt_one χ 0 0 (by rw [hs0_re]; exact hσ1)
    set M_bnd : ℝ := A * (H / (σ - 1)) ^ 8
    have hMbnd_gt1 : 1 < M_bnd := by
      have h1 : (1 : ℝ) ≤ (H / (σ - 1)) ^ 8 := one_le_pow₀ (by linarith)
      dsimp only [M_bnd]; nlinarith
    have hbound : ∀ z ∈ Metric.closedBall s₀ (1 / 4),
        ‖rayTrivProd χ z / rayTrivProd χ s₀‖ ≤ M_bnd := by
      intro z hz
      have hdz : ‖z - s₀‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have ⟨hz_lo, hz_hi⟩ := hball_re z hz
      have hnorm_s0 : ‖s₀‖ ≤ σ + |γ| := by
        calc ‖s₀‖ ≤ ‖(σ : ℂ)‖ + ‖(γ : ℂ) * I‖ := norm_add_le _ _
          _ = σ + |γ| := by
              rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I,
                mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h1z_le : 1 + ‖z‖ ≤ H := by
        have htri : ‖z‖ ≤ ‖z - s₀‖ + ‖s₀‖ := by
          calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
            _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
        have hbase : 1 + ‖z‖ ≤ |γ| + 4 := by linarith
        exact hbase.trans (le_mul_of_one_le_left (by linarith [abs_nonneg γ]) hM1)
      have hM_le_H : (M : ℝ) ≤ H :=
        le_mul_of_one_le_right (by linarith) (by linarith [abs_nonneg γ])
      have hnum : ‖rayTrivProd χ z‖ ≤ C_ext * H ^ 8 := by
        by_cases hz1 : z = 1
        · subst hz1
          have h1 : ‖rayTrivProd χ 1‖ = rayPrincipalResidue M := by
            simp only [rayTrivProd, ↓reduceIte, Complex.norm_real,
              Real.norm_of_nonneg (rayPrincipalResidue_pos hM).le]
          rw [h1]
          have hres_le : rayPrincipalResidue M ≤ C_ext * (M : ℝ) ^ 6 * (1 + ‖(1 : ℂ)‖) ^ 2 := by
            -- By continuity at `z = 1` from `hCext_triv`:
            have hlim : Tendsto (fun t : ℝ => ‖((1 + (t : ℂ)) - 1) * rayHeckeLExt χ 0 0 (1 + (t : ℂ))‖)
                (𝓝[>] (0 : ℝ)) (𝓝 (rayPrincipalResidue M)) := by
              have hcont : ContinuousAt (fun w => ‖rayTrivProd χ w‖) 1 :=
                ((differentiableOn_rayTrivProd hM χ htriv).differentiableAt
                  ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num))).continuousAt.norm
              have hcomp : Tendsto (fun t : ℝ => (1 : ℂ) + (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
                have h0 : ContinuousAt (fun t : ℝ => (1 : ℂ) + (t : ℂ)) 0 :=
                  continuousAt_const.add Complex.continuous_ofReal.continuousAt
                simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
              have ht := (hcont.tendsto.comp hcomp)
              have hval1 : ‖rayTrivProd χ 1‖ = rayPrincipalResidue M := h1
              rw [hval1] at ht
              refine ht.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with t ht_pos
              have hne1 : (1 : ℂ) + (t : ℂ) ≠ 1 := by
                intro h0; have := congrArg Complex.re h0; simp at this; linarith [Set.mem_Ioi.mp ht_pos]
              simp [rayTrivProd, hne1]
            have hev_le : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
                ‖((1 + (t : ℂ)) - 1) * rayHeckeLExt χ 0 0 (1 + (t : ℂ))‖ ≤
                  C_ext * (M : ℝ) ^ 6 * (1 + ‖(1 : ℂ) + (t : ℂ)‖) ^ 2 := by
              filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
              exact hCext_triv hM χ (1 + (t : ℂ)) htriv (by simp; linarith [ht.1]) (by simp; linarith [ht.2])
            have hlim_rhs : Tendsto (fun t : ℝ => C_ext * (M : ℝ) ^ 6 * (1 + ‖(1 : ℂ) + (t : ℂ)‖) ^ 2)
                (𝓝[>] (0 : ℝ)) (𝓝 (C_ext * (M : ℝ) ^ 6 * (1 + ‖(1 : ℂ)‖) ^ 2)) := by
              have hc : ContinuousAt (fun t : ℝ => C_ext * (M : ℝ) ^ 6 * (1 + ‖(1 : ℂ) + (t : ℂ)‖) ^ 2) 0 := by
                fun_prop
              simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
            exact le_of_tendsto_of_tendsto hlim hlim_rhs hev_le
          calc rayPrincipalResidue M ≤ C_ext * (M : ℝ) ^ 6 * (1 + ‖(1 : ℂ)‖) ^ 2 := hres_le
            _ ≤ C_ext * H ^ 6 * H ^ 2 := by gcongr
            _ = C_ext * H ^ 8 := by ring
        · simp only [rayTrivProd, hz1, ↓reduceIte]
          calc ‖(z - 1) * rayHeckeLExt χ 0 0 z‖
              ≤ C_ext * (M : ℝ) ^ 6 * (1 + ‖z‖) ^ 2 := hCext_triv hM χ z htriv hz_lo hz_hi
            _ ≤ C_ext * H ^ 6 * H ^ 2 := by gcongr
            _ = C_ext * H ^ 8 := by ring
      have hinv : ‖(rayTrivProd χ s₀)⁻¹‖ ≤ C_inv / (σ - 1) ^ 2 := by
        simp only [rayTrivProd, hs0_ne1, ↓reduceIte, mul_inv, norm_mul, norm_inv]
        have hs0_m1 : σ - 1 ≤ ‖s₀ - 1‖ := by
          have := Complex.abs_re_le_norm (s₀ - 1)
          simp only [Complex.sub_re, hs0_re, Complex.one_re, abs_of_pos (sub_pos.mpr hσ1)] at this
          exact this
        have h1 : ‖s₀ - 1‖⁻¹ ≤ (σ - 1)⁻¹ :=
          (inv_le_inv₀ (by linarith) (by linarith)).mpr hs0_m1
        have h2 : ‖rayHeckeLExt χ 0 0 s₀‖⁻¹ ≤ C_inv / (σ - 1) := by
          rw [← norm_inv, rayHeckeLExt_eq_of_re_gt_one hM χ 0 0 (by rw [hs0_re]; exact hσ1)]
          exact hCinv M χ 0 0 σ γ hσ1 (by linarith)
        calc ‖s₀ - 1‖⁻¹ * ‖rayHeckeLExt χ 0 0 s₀‖⁻¹
            ≤ (σ - 1)⁻¹ * (C_inv / (σ - 1)) := by gcongr
          _ = C_inv / (σ - 1) ^ 2 := by field_simp [show σ - 1 ≠ 0 by linarith]
      have hpow_le : H ^ 8 / (σ - 1) ^ 2 ≤ (H / (σ - 1)) ^ 8 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (σ - 1) ^ 6 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        calc H ^ 8 * (σ - 1) ^ 8 = H ^ 8 * (σ - 1) ^ 2 * (σ - 1) ^ 6 := by ring
          _ ≤ H ^ 8 * (σ - 1) ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = H ^ 8 * (σ - 1) ^ 2 := mul_one _
      rw [div_eq_mul_inv, norm_mul]
      calc ‖rayTrivProd χ z‖ * ‖(rayTrivProd χ s₀)⁻¹‖
          ≤ (C_ext * H ^ 8) * (C_inv / (σ - 1) ^ 2) := by gcongr
        _ = (C_ext * C_inv) * (H ^ 8 / (σ - 1) ^ 2) := by ring
        _ ≤ A * (H / (σ - 1)) ^ 8 := by gcongr
    have hright : ∀ z ∈ Metric.closedBall s₀ ((1 / 4) / 2), s₀.re ≤ z.re → rayTrivProd χ z ≠ 0 := by
      intro z _ hzre
      have hz_gt1 : 1 < z.re := by linarith
      have hz_ne1 : z ≠ 1 := by intro h0; rw [h0, Complex.one_re] at hz_gt1; linarith
      simp only [rayTrivProd, hz_ne1, ↓reduceIte]
      refine mul_ne_zero (sub_ne_zero.mpr hz_ne1) ?_
      rw [rayHeckeLExt_eq_of_re_gt_one hM χ 0 0 hz_gt1]
      exact rayHeckeL_ne_zero_of_re_gt_one χ 0 0 hz_gt1
    have hld := (landau_logDeriv_disk (by norm_num : (0 : ℝ) < 1 / 4) hMbnd_gt1 hf_diff hf0_ne hbound hright).1
    have h4log : 4 * Real.log M_bnd / (1 / 4) ≤ K₀ * Real.log (H / (σ - 1)) := by
      have hlogM : Real.log M_bnd = Real.log A + 8 * Real.log (H / (σ - 1)) := by
        dsimp only [M_bnd]
        rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]; push_cast; ring
      have hlogA_nn : 0 ≤ Real.log A := (Real.log_pos hA_gt1).le
      calc 4 * Real.log M_bnd / (1 / 4)
          = 16 * Real.log A + 128 * Real.log (H / (σ - 1)) := by rw [hlogM]; ring
        _ ≤ (16 * Real.log A) * Real.log (H / (σ - 1)) + 160 * Real.log (H / (σ - 1)) := by nlinarith
        _ = K₀ * Real.log (H / (σ - 1)) := by dsimp only [K₀]; ring
    have hld_prod : deriv (rayTrivProd χ) s₀ / rayTrivProd χ s₀ =
        (s₀ - 1)⁻¹ + deriv (rayHeckeL χ 0 0) s₀ / rayHeckeL χ 0 0 s₀ := by
      have hev : rayTrivProd χ =ᶠ[𝓝 s₀] fun z => (z - 1) * rayHeckeL χ 0 0 z := by
        filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds
          (show (1 : ℝ) < s₀.re by rw [hs0_re]; exact hσ1)] with z hz
        have hz_ne1 : z ≠ 1 := by intro h0; rw [h0, Complex.one_re] at hz; linarith
        simp only [rayTrivProd, hz_ne1, ↓reduceIte, rayHeckeLExt_eq_of_re_gt_one hM χ 0 0 hz]
      have hd1 : DifferentiableAt ℂ (fun z : ℂ => z - 1) s₀ :=
        differentiableAt_id.sub (differentiableAt_const 1)
      have hdL : DifferentiableAt ℂ (rayHeckeL χ 0 0) s₀ := by
        have hevL : rayHeckeLExt χ 0 0 =ᶠ[𝓝 s₀] rayHeckeL χ 0 0 := by
          filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) Complex.continuous_re).mem_nhds
            (show (1 : ℝ) < s₀.re by rw [hs0_re]; exact hσ1)] with z hz
          exact rayHeckeLExt_eq_of_re_gt_one hM χ 0 0 hz
        exact (differentiableAt_rayHeckeLExt hM χ 0 0 (by linarith) hs0_ne1).congr_of_eventuallyEq hevL.symm
      have hL_ne : rayHeckeL χ 0 0 s₀ ≠ 0 := rayHeckeL_ne_zero_of_re_gt_one χ 0 0 (by rw [hs0_re]; exact hσ1)
      rw [hev.deriv_eq, hev.self_of_nhds, deriv_fun_mul hd1 hdL]
      have hd1_val : deriv (fun z : ℂ => z - 1) s₀ = 1 := by
        simpa using ((hasDerivAt_id s₀).sub_const (1 : ℂ)).deriv
      rw [hd1_val, one_mul]
      field_simp [sub_ne_zero.mpr hs0_ne1, hL_ne]
    rw [hld_prod, Complex.add_re] at hld
    linarith

/-! ## Section 3: Modulus-Uniform Siegel-Walfisz Zero-Free Region -/

set_option maxHeartbeats 800000 in
/-- **Modulus-Uniform Siegel-Walfisz Zero-Free Region** for all ray-class Hecke L-functions
    of `Q(2^(1/3))`: for every `ε > 0`, there exist `c₀, C_ε > 0` such that for all `M >= 1`,
    `χ : RayChar M`, `(j, k) : ℤ × ℤ`, and `s : ℂ` with `(χ.isNontrivial ∨ (j, k) ≠ (0, 0) ∨ s ≠ 1)`,
    `rayHeckeLExt χ j k s ≠ 0` whenever
    `1 - min (c₀ / Real.log (M * (|j| + |k| + |s.im| + 4))) (C_ε * M^(-ε)) <= s.re <= 2`. -/
private lemma rayHeckeLExt_eq_trivial_of_not_isNontrivial {M : ℕ} (hM : 1 ≤ M)
    (χ : RayChar M) (htriv : ¬ χ.isNontrivial) (s : ℂ) :
    rayHeckeLExt χ 0 0 s = rayHeckeLExt (RayChar.trivial M) 0 0 s := by
  have htriv_M : ¬ (RayChar.trivial M).isNontrivial := by
    rintro ⟨r, hr, hne⟩; exact hne (by simp [RayChar.trivial, (Finset.mem_filter.mp hr).2])
  have hgr : ∀ z : CubicInt, rayGrossenchar χ 0 0 z = rayGrossenchar (RayChar.trivial M) 0 0 z :=
    fun z => rayGrossenchar_eq_trivial_of_not_isNontrivial hM htriv 0 0 z
  unfold rayHeckeLExt rayHeckeLRemainder
  simp only [htriv, htriv_M, not_true_eq_false, false_or, ↓reduceIte, hgr]

set_option maxHeartbeats 800000 in
theorem rayHeckeLExt_zero_free_region_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ (c₀ C_ε : ℝ), 0 < c₀ ∧ c₀ ≤ 1 / 32 ∧ 0 < C_ε ∧ C_ε ≤ 1 / 32 ∧
      ∀ {M : ℕ}, 1 ≤ M → ∀ (χ : RayChar M) (j k : ℤ) (s : ℂ),
        (χ.isNontrivial ∨ (j, k) ≠ (0, 0) ∨ s ≠ 1) →
        1 - min (c₀ / Real.log ((M : ℝ) * ((|j| : ℝ) + (|k| : ℝ) + |s.im| + 4)))
                (C_ε * (M : ℝ) ^ (-ε)) ≤ s.re →
        s.re ≤ 2 →
        rayHeckeLExt χ j k s ≠ 0 := by
  obtain ⟨c_1, hc1_pos, hc1_le32, hzf_1⟩ := rayHeckeLExt_zero_free_region (by norm_num : 1 ≤ 1)
  obtain ⟨C_sig, hCsig_pos, hsig⟩ := rayHeckeLExt_siegel_real_zero_free ε hε
  obtain ⟨K₁, hK1_ge1, hzeta_pole⟩ := neg_logDeriv_zeta_le_pole
  obtain ⟨K₀, hK0_ge1, hL_nt, hL_triv⟩ := landau_bound_at_s0_uniform
  set K3 : ℝ := (200 * (K₀ + K₁) + 200) ^ 2
  have hK3_ge : 400 ≤ K3 := by dsimp only [K3]; nlinarith
  set c₀ : ℝ := min c_1 (1 / (4000 * K3))
  set C_ε : ℝ := min (1 / 32) C_sig
  have hc0_pos : 0 < c₀ := lt_min hc1_pos (by positivity)
  have hc0_le32 : c₀ ≤ 1 / 32 := (min_le_left _ _).trans hc1_le32
  have hCε_pos : 0 < C_ε := lt_min (by norm_num) hCsig_pos
  have hCε_le32 : C_ε ≤ 1 / 32 := min_le_left _ _
  refine ⟨c₀, C_ε, hc0_pos, hc0_le32, hCε_pos, hCε_le32, fun {M} hM χ j k s hs_ne1 hs_lo hs_hi => ?_⟩
  by_cases hs_gt1 : 1 < s.re
  · rw [rayHeckeLExt_eq_of_re_gt_one hM χ j k hs_gt1]
    exact rayHeckeL_ne_zero_of_re_gt_one χ j k hs_gt1
  · have hs_le1 : s.re ≤ 1 := not_lt.mp hs_gt1
    set β : ℝ := s.re
    set γ : ℝ := s.im
    have hs_eq : s = (β : ℂ) + (γ : ℂ) * I := Complex.ext (by simp [β]) (by simp [γ])
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    set H : ℝ := (M : ℝ) * ((|j| : ℝ) + (|k| : ℝ) + |γ| + 4)
    have hH_ge4 : 4 ≤ H := by
      dsimp only [H]
      have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
      have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
      have h3 : (4 : ℝ) ≤ (|j| : ℝ) + (|k| : ℝ) + |γ| + 4 := by linarith [abs_nonneg γ]
      nlinarith
    have hβ_def : β = s.re := rfl
    have hγ_def : γ = s.im := rfl
    have hlogH_ge1 : 1 ≤ Real.log H := by
      have hexp : Real.exp 1 ≤ H := Real.exp_one_lt_d9.le.trans (by linarith)
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log H := Real.log_le_log (Real.exp_pos 1) hexp
    have h1mβ_le_c0 : 1 - β ≤ c₀ / Real.log H := by
      have := (min_le_left (c₀ / Real.log H) (C_ε * (M : ℝ) ^ (-ε)))
      linarith
    have h1mβ_le_Cε : 1 - β ≤ C_ε * (M : ℝ) ^ (-ε) := by
      have := (min_le_right (c₀ / Real.log H) (C_ε * (M : ℝ) ^ (-ε)))
      linarith
    have hβ_ge32 : 1 - 1 / 32 ≤ β := by
      have : c₀ / Real.log H ≤ 1 / 32 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    -- **Case 1**: Trivial character with `(j, k) = (0, 0)` → reduce to `M = 1`!
    by_cases hcase1 : ¬ χ.isNontrivial ∧ (j, k) = (0, 0)
    · obtain ⟨htriv, hjk⟩ := hcase1
      have hj0 : j = 0 := (Prod.mk.inj hjk).1
      have hk0 : k = 0 := (Prod.mk.inj hjk).2
      subst hj0; subst hk0
      have hs_ne1_c : s ≠ 1 := by
        rcases hs_ne1 with h | h | h
        · exact absurd h htriv
        · exact absurd rfl h
        · exact h
      rw [ne_eq, rayHeckeLExt_eq_trivial_of_not_isNontrivial hM χ htriv s,
        rayHeckeLExt_trivial_eq_zero_iff_one hM (by linarith [hβ_def, hβ_ge32]) hs_ne1_c]
      have hlog_le : Real.log ((|(0 : ℤ)| : ℝ) + (|(0 : ℤ)| : ℝ) + |s.im| + 4) ≤ Real.log H := by
        apply Real.log_le_log (by simp only [abs_zero, Int.cast_zero, zero_add]; linarith [abs_nonneg s.im])
        dsimp only [H]
        simp only [abs_zero, Int.cast_zero, zero_add, hγ_def]
        exact le_mul_of_one_le_left (by linarith [abs_nonneg s.im]) hM1
      have hlog_pos : 0 < Real.log ((|(0 : ℤ)| : ℝ) + (|(0 : ℤ)| : ℝ) + |s.im| + 4) := by
        simp only [abs_zero, Int.cast_zero, zero_add]
        exact Real.log_pos (by linarith [abs_nonneg s.im])
      have hre1 : 1 - c_1 / Real.log ((|(0 : ℤ)| : ℝ) + (|(0 : ℤ)| : ℝ) + |s.im| + 4) ≤ s.re := by
        have h1 : c₀ / Real.log H ≤ c_1 / Real.log ((|(0 : ℤ)| : ℝ) + (|(0 : ℤ)| : ℝ) + |s.im| + 4) := by
          calc c₀ / Real.log H ≤ c_1 / Real.log H :=
                div_le_div_of_nonneg_right (min_le_left _ _) (by linarith)
            _ ≤ c_1 / Real.log ((|(0 : ℤ)| : ℝ) + (|(0 : ℤ)| : ℝ) + |s.im| + 4) :=
                div_le_div_of_nonneg_left hc1_pos.le hlog_pos hlog_le
        linarith
      exact hzf_1 (RayChar.trivial 1) 0 0 s (Or.inr (Or.inr hs_ne1_c)) hre1 hs_hi
    -- Now `(χ, j, k)` is nontrivial!
    have hnt_jk : χ.isNontrivial ∨ (j, k) ≠ (0, 0) := by
      by_contra h
      push Not at h
      exact hcase1 h
    -- **Case 2**: Real quadratic character with `(j, k) = (0, 0)` and `γ = 0` → Siegel's Theorem!
    by_cases hcase2 : χ.isRealQuad ∧ (j, k) = (0, 0) ∧ γ = 0
    · obtain ⟨hrq, hjk, hγ0⟩ := hcase2
      have hj0 : j = 0 := (Prod.mk.inj hjk).1
      have hk0 : k = 0 := (Prod.mk.inj hjk).2
      subst hj0; subst hk0
      have hs_real : s = (β : ℂ) := by rw [hs_eq, hγ0]; simp
      rw [hs_real]
      have hβ_lo : 1 - C_sig * (M : ℝ) ^ (-ε) ≤ β := by
        have h1 : C_ε * (M : ℝ) ^ (-ε) ≤ C_sig * (M : ℝ) ^ (-ε) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (by linarith) _)
        linarith
      exact hsig hM χ β hrq hβ_lo hs_le1
    -- Set `η = 1 / (200 * K3 * log H)` and `σ = 1 + η`:
    intro hzero
    set η : ℝ := 1 / (200 * K3 * Real.log H)
    have hη_pos : 0 < η := by positivity
    have hη_le32 : η ≤ 1 / 32 := by
      dsimp only [η]; rw [div_le_iff₀ (by positivity)]; nlinarith
    set σ : ℝ := 1 + η
    have hσ_def : σ = 1 + η := rfl
    have hσ1 : 1 < σ := by linarith
    have hσ2 : σ ≤ 1 + 1 / 16 := by linarith
    have h1mβ_le_η20 : 1 - β ≤ η / 20 := by
      have hc0_le : c₀ ≤ 1 / (4000 * K3) := min_le_right _ _
      calc 1 - β ≤ c₀ / Real.log H := h1mβ_le_c0
        _ ≤ (1 / (4000 * K3)) / Real.log H := div_le_div_of_nonneg_right hc0_le (by linarith)
        _ = η / 20 := by dsimp only [η]; ring
    -- Key log bound: `log (H / η) <= 2 * (log (200 * K3) + 2) * log H`, and `K3` dominates `K₀, K₁`:
    have hlog_H_η : Real.log (H / η) ≤ (Real.log (200 * K3) + 2) * Real.log H := by
      have hdiv : H / η = H * (200 * K3 * Real.log H) := by dsimp only [η]; field_simp
      rw [hdiv, Real.log_mul (by linarith) (by positivity),
        Real.log_mul (by positivity) (by linarith : 0 < Real.log H).ne']
      have hll : Real.log (Real.log H) ≤ Real.log H := by
        have := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log H); linarith
      have hlogK3_nn : 0 ≤ Real.log (200 * K3) := Real.log_nonneg (by linarith)
      nlinarith only [hll, hlogK3_nn, hlogH_ge1]
    have hK3_dom : 3 * K₁ + 6 * K₀ * (Real.log (200 * K3) + 2) < 14 * K3 := by
      have hlog_sqrt : Real.log (200 * K3) ≤ 200 + 2 * (200 * (K₀ + K₁) + 200) := by
        have h1 : Real.log (200 * K3) = Real.log 200 + 2 * Real.log (200 * (K₀ + K₁) + 200) := by
          dsimp only [K3]
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        have h2 : Real.log 200 ≤ 200 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        have h3 : Real.log (200 * (K₀ + K₁) + 200) ≤ 200 * (K₀ + K₁) + 200 - 1 :=
          Real.log_le_sub_one_of_pos (by linarith)
        linarith only [h1, h2, h3]
      dsimp only [K3]
      nlinarith only [hlog_sqrt, hK0_ge1, hK1_ge1]
    -- **Case 3**: Real quadratic character with `(j, k) = (0, 0)` and `0 < |γ| <= η / 2` → 2-zero Landau!
    by_cases hcase3 : χ.isRealQuad ∧ (j, k) = (0, 0) ∧ |γ| ≤ η / 2
    · obtain ⟨hrq, hjk, hγ_le⟩ := hcase3
      have hj0 : j = 0 := (Prod.mk.inj hjk).1
      have hk0 : k = 0 := (Prod.mk.inj hjk).2
      subst hj0; subst hk0
      have hγ_ne0 : γ ≠ 0 := fun h0 => hcase2 ⟨hrq, rfl, h0⟩
      set ρ₁ : ℂ := s
      set ρ₂ : ℂ := starRingEnd ℂ s
      have hρ_ne : ρ₁ ≠ ρ₂ := by
        intro heq
        have := congrArg Complex.im heq
        simp only [ρ₁, ρ₂, Complex.conj_im] at this
        exact hγ_ne0 (by linarith)
      have hzero2 : rayHeckeLExt χ 0 0 ρ₂ = 0 := by
        dsimp only [ρ₂]
        rw [rayHeckeLExt_conj_of_isRealQuad hM hrq s, hzero, map_zero]
      have hρ₁_mem : ρ₁ ∈ Metric.closedBall ((σ : ℂ) + (0 : ℝ) * I) (1 / 16) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : ρ₁ - ((σ : ℂ) + (0 : ℝ) * I) = ((β - σ : ℝ) : ℂ) + (γ : ℂ) * I :=
          Complex.ext (by simp [ρ₁, β]) (by simp [ρ₁, γ])
        rw [hsub]
        calc ‖((β - σ : ℝ) : ℂ) + (γ : ℂ) * I‖
            ≤ ‖((β - σ : ℝ) : ℂ)‖ + ‖(γ : ℂ) * I‖ := norm_add_le _ _
          _ = |β - σ| + |γ| := by
              rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
                Complex.norm_real, Real.norm_eq_abs]
          _ = (σ - β) + |γ| := by rw [abs_of_nonpos (by linarith)]; ring
          _ ≤ 1 / 16 := by linarith
      have hρ₂_mem : ρ₂ ∈ Metric.closedBall ((σ : ℂ) + (0 : ℝ) * I) (1 / 16) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : ρ₂ - ((σ : ℂ) + (0 : ℝ) * I) = ((β - σ : ℝ) : ℂ) - (γ : ℂ) * I :=
          Complex.ext (by simp [ρ₂, β]) (by simp [ρ₂, γ])
        rw [hsub]
        calc ‖((β - σ : ℝ) : ℂ) - (γ : ℂ) * I‖
            ≤ ‖((β - σ : ℝ) : ℂ)‖ + ‖(γ : ℂ) * I‖ := norm_sub_le _ _
          _ = |β - σ| + |γ| := by
              rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
                Complex.norm_real, Real.norm_eq_abs]
          _ = (σ - β) + |γ| := by rw [abs_of_nonpos (by linarith)]; ring
          _ ≤ 1 / 16 := by linarith
      have h2zero := (hL_nt hM χ 0 0 σ 0 (Or.inl hrq.1) hσ1 hσ2).2.2
        ρ₁ hρ₁_mem hzero ρ₂ hρ₂_mem hzero2 hρ_ne
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2zero
      have hH0_le : (M : ℝ) * ((|(0 : ℤ)| : ℝ) + (|(0 : ℤ)| : ℝ) + |(0 : ℝ)| + 4) ≤ H := by
        simp only [abs_zero, Int.cast_zero, zero_add]
        dsimp only [H]; simp only [abs_zero, Int.cast_zero, zero_add]
        gcongr; linarith [abs_nonneg γ]
      have hlog0_le : Real.log ((M : ℝ) * ((|(0 : ℤ)| : ℝ) + (|(0 : ℤ)| : ℝ) + |(0 : ℝ)| + 4) / (σ - 1)) ≤
          Real.log (H / η) := by
        have hsub : σ - 1 = η := by dsimp only [σ]; ring
        rw [hsub]
        exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hH0_le hη_pos.le)
      -- Lower bound `Re((σ - ρ₁)⁻¹) + Re((σ - ρ₂)⁻¹) >= (8/5) / (σ - β)`:
      have hinv1 : (4 : ℝ) / 5 / (σ - β) ≤ (((σ : ℂ) - ρ₁)⁻¹).re := by
        rw [Complex.inv_re]
        have hre_sub : ((σ : ℂ) - ρ₁).re = σ - β := by simp [ρ₁, β]
        have him_sub : ((σ : ℂ) - ρ₁).im = -γ := by simp [ρ₁, γ]
        have hnsq : Complex.normSq ((σ : ℂ) - ρ₁) = (σ - β) ^ 2 + γ ^ 2 := by
          rw [Complex.normSq_apply, hre_sub, him_sub]; ring
        rw [hre_sub, hnsq]
        have hγ2 : γ ^ 2 ≤ (σ - β) ^ 2 / 4 := by
          have h1 : |γ| ≤ (σ - β) / 2 := by linarith
          have h2 : |γ| ^ 2 ≤ ((σ - β) / 2) ^ 2 := sq_le_sq' (by linarith [abs_nonneg γ]) h1
          rw [sq_abs] at h2; linarith
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        nlinarith
      have hinv2 : (4 : ℝ) / 5 / (σ - β) ≤ (((σ : ℂ) - ρ₂)⁻¹).re := by
        rw [Complex.inv_re]
        have hre_sub : ((σ : ℂ) - ρ₂).re = σ - β := by simp [ρ₂, β]
        have him_sub : ((σ : ℂ) - ρ₂).im = γ := by simp [ρ₂, γ]
        have hnsq : Complex.normSq ((σ : ℂ) - ρ₂) = (σ - β) ^ 2 + γ ^ 2 := by
          rw [Complex.normSq_apply, hre_sub, him_sub]; ring
        rw [hre_sub, hnsq]
        have hγ2 : γ ^ 2 ≤ (σ - β) ^ 2 / 4 := by
          have h1 : |γ| ≤ (σ - β) / 2 := by linarith
          have h2 : |γ| ^ 2 ≤ ((σ - β) / 2) ^ 2 := sq_le_sq' (by linarith [abs_nonneg γ]) h1
          rw [sq_abs] at h2; linarith
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        nlinarith
      have hsum_nn := neg_logDeriv_trivial_add_realQuad_nonneg hM hrq hσ1
      have htriv_le := (neg_logDeriv_trivial_le_zeta hM hσ1).trans (hzeta_pole σ hσ1 hσ2)
      have hsub_eq : σ - 1 = η := by dsimp only [σ]; ring
      rw [hsub_eq] at htriv_le
      have h32_ge : (10 : ℝ) / 7 / η ≤ (3 : ℝ) / 2 / (σ - β) := by
        rw [div_le_div_iff₀ hη_pos (by linarith)]; linarith
      have hcontrad : (3 : ℝ) / 7 / η ≤ K₁ + K₀ * Real.log (H / η) := by
        have h1 : K₀ * Real.log ((M : ℝ) * ((|(0 : ℤ)| : ℝ) + (|(0 : ℤ)| : ℝ) + |(0 : ℝ)| + 4) / (σ - 1)) ≤
            K₀ * Real.log (H / η) := mul_le_mul_of_nonneg_left hlog0_le (by linarith)
        have hrew1 : (3 : ℝ) / 2 / (σ - β) =
            (15 : ℝ) / 16 * ((4 : ℝ) / 5 / (σ - β) + (4 : ℝ) / 5 / (σ - β)) := by ring
        have h2 : (3 : ℝ) / 2 / (σ - β) ≤
            (15 : ℝ) / 16 * ((((σ : ℂ) - ρ₁)⁻¹).re + (((σ : ℂ) - ρ₂)⁻¹).re) := by
          linarith only [hrew1, hinv1, hinv2]
        have hrew2 : (3 : ℝ) / 7 / η = (10 : ℝ) / 7 / η - 1 / η := by ring
        linarith only [hsum_nn, htriv_le, h2zero, h1, h2, h32_ge, hrew2]
      have hlhs_val : (3 : ℝ) / 7 / η = (600 : ℝ) / 7 * K3 * Real.log H := by
        dsimp only [η]; field_simp; ring
      rw [hlhs_val] at hcontrad
      have hK0_log : K₀ * Real.log (H / η) ≤ K₀ * (Real.log (200 * K3) + 2) * Real.log H := by
        calc K₀ * Real.log (H / η) ≤ K₀ * ((Real.log (200 * K3) + 2) * Real.log H) :=
              mul_le_mul_of_nonneg_left hlog_H_η (by linarith)
          _ = K₀ * (Real.log (200 * K3) + 2) * Real.log H := by ring
      have hK1_log : K₁ ≤ K₁ * Real.log H := le_mul_of_one_le_right (by linarith) hlogH_ge1
      have hrhs_le : K₁ + K₀ * Real.log (H / η) ≤ 14 * K3 * Real.log H := by
        have hlog200_nn : 0 ≤ Real.log (200 * K3) := Real.log_nonneg (by linarith)
        have hdom_le : K₁ + K₀ * (Real.log (200 * K3) + 2) ≤ 14 * K3 := by
          have hmul_nn : 0 ≤ K₀ * (Real.log (200 * K3) + 2) := mul_nonneg (by linarith) (by linarith)
          linarith only [hK3_dom, hK1_ge1, hmul_nn]
        have hsum_le : K₁ * Real.log H + K₀ * (Real.log (200 * K3) + 2) * Real.log H =
            (K₁ + K₀ * (Real.log (200 * K3) + 2)) * Real.log H := by ring
        have hdom_mul : (K₁ + K₀ * (Real.log (200 * K3) + 2)) * Real.log H ≤ 14 * K3 * Real.log H :=
          mul_le_mul_of_nonneg_right hdom_le (by linarith)
        linarith only [hK0_log, hK1_log, hsum_le, hdom_mul]
      have hK3_pos : 0 < K3 * Real.log H := mul_pos (by linarith) (by linarith)
      linarith only [hcontrad, hrhs_le, hK3_pos]
    -- **Case 4**: General 3-4-1 contradiction!
    have h341 := three_four_one_neg_logDeriv_ge_zero hM χ j k hσ1 γ
    have hrew_neg : ∀ (χ' : RayChar M) (j' k' : ℤ) (z : ℂ),
        (-deriv (rayHeckeL χ' j' k') z / rayHeckeL χ' j' k' z).re =
          -(deriv (rayHeckeL χ' j' k') z / rayHeckeL χ' j' k' z).re := fun χ' j' k' z => by
      rw [neg_div, Complex.neg_re]
    rw [hrew_neg, hrew_neg, hrew_neg] at h341
    -- Term 1: `-(L'/L)(σ, χ₀(M)) <= 1 / η + K₁`
    have ht1 : -(deriv (rayHeckeL (RayChar.trivial M) 0 0) (σ : ℂ) /
        rayHeckeL (RayChar.trivial M) 0 0 (σ : ℂ)).re ≤ 1 / η + K₁ := by
      have h1 := (neg_logDeriv_trivial_le_zeta hM hσ1).trans (hzeta_pole σ hσ1 hσ2)
      rwa [show σ - 1 = η by dsimp only [σ]; ring] at h1
    -- Term 2: `-(L'/L)(σ + iγ, χ, j, k) <= K₀ * log(H / η) - (15/16) / (σ - β)`
    have ht2 : -(deriv (rayHeckeL χ j k) ((σ : ℂ) + (γ : ℂ) * I) /
        rayHeckeL χ j k ((σ : ℂ) + (γ : ℂ) * I)).re ≤
        K₀ * Real.log (H / η) - (15 : ℝ) / 16 / (σ - β) := by
      have hs_mem : s ∈ Metric.closedBall ((σ : ℂ) + (γ : ℂ) * I) (1 / 16) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : s - ((σ : ℂ) + (γ : ℂ) * I) = ((β - σ : ℝ) : ℂ) :=
          Complex.ext (by simp [β]) (by simp [γ])
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        linarith
      have h2 := (hL_nt hM χ j k σ γ hnt_jk hσ1 hσ2).2.1 s hs_mem hzero
      have hinv : ((((σ : ℂ) + (γ : ℂ) * I) - s)⁻¹).re = 1 / (σ - β) := by
        have hsub : ((σ : ℂ) + (γ : ℂ) * I) - s = ((σ - β : ℝ) : ℂ) :=
          Complex.ext (by simp [β]) (by simp [γ])
        rw [hsub, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
      rw [hinv, show σ - 1 = η by dsimp only [σ]; ring] at h2
      linarith [show (15 : ℝ) / 16 * (1 / (σ - β)) = (15 : ℝ) / 16 / (σ - β) by ring]
    -- Term 3: `-(L'/L)(σ + 2iγ, χ², 2j + sqShift χ, 2k) <= 1 / (2 η) + K₀ * log(3 H / η)`
    have hlog3H : Real.log (3 * H / η) ≤ (Real.log (200 * K3) + 4) * Real.log H := by
      rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
      have hlog3 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      linarith only [hlog3, hlog_H_η, hlogH_ge1]
    have ht3 : -(deriv (rayHeckeL χ.sq (2 * j + sqShift χ) (2 * k)) ((σ : ℂ) + (2 * γ : ℂ) * I) /
        rayHeckeL χ.sq (2 * j + sqShift χ) (2 * k) ((σ : ℂ) + (2 * γ : ℂ) * I)).re ≤
        1 / (2 * η) + K₀ * Real.log (3 * H / η) := by
      have h2γ_cast : ((2 * γ : ℝ) : ℂ) = (2 * γ : ℂ) := by push_cast; rfl
      rw [← h2γ_cast]
      by_cases hnt2 : χ.sq.isNontrivial ∨ (2 * j + sqShift χ, 2 * k) ≠ (0, 0)
      · have h3 := (hL_nt hM χ.sq (2 * j + sqShift χ) (2 * k) σ (2 * γ) hnt2 hσ1 hσ2).1
        have hH2_le : (M : ℝ) * ((|2 * j + sqShift χ| : ℝ) + (|2 * k| : ℝ) + |2 * γ| + 4) ≤ 3 * H := by
          have hsh : (|sqShift χ| : ℝ) ≤ 1 := by
            unfold sqShift; split_ifs <;> norm_num
          have habs1 : (|2 * j + sqShift χ| : ℝ) ≤ 2 * (|j| : ℝ) + 1 := by
            have htri : |2 * j + sqShift χ| ≤ |2 * j| + |sqShift χ| := abs_add_le _ _
            have htriR : (|2 * j + sqShift χ| : ℝ) ≤ (|2 * j| : ℝ) + (|sqShift χ| : ℝ) := by
              exact_mod_cast htri
            have h2j : (|2 * j| : ℝ) = 2 * (|j| : ℝ) := by
              rw [abs_mul]; push_cast; norm_num
            linarith
          have habs2 : (|2 * k| : ℝ) = 2 * (|k| : ℝ) := by
            rw [abs_mul]; push_cast; norm_num
          have habs3 : |2 * γ| = 2 * |γ| := by rw [abs_mul, abs_of_pos (by norm_num)]
          dsimp only [H]
          have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
          have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
          nlinarith [abs_nonneg γ]
        have hlog2_le : Real.log ((M : ℝ) * ((|2 * j + sqShift χ| : ℝ) + (|2 * k| : ℝ) + |2 * γ| + 4) / (σ - 1)) ≤
            Real.log (3 * H / η) := by
          rw [show σ - 1 = η by dsimp only [σ]; ring]
          exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hH2_le hη_pos.le)
        have hpos_pole : 0 ≤ 1 / (2 * η) := by positivity
        have hK0_mul := mul_le_mul_of_nonneg_left hlog2_le (by linarith : (0 : ℝ) ≤ K₀)
        push_cast at h3
        rw [h2γ_cast]
        linarith only [h3, hK0_mul, hpos_pole]
      · push Not at hnt2
        obtain ⟨hsq_triv, hjk2⟩ := hnt2
        have hk0 : k = 0 := by
          have := (Prod.mk.inj hjk2).2; omega
        have hsh0 : sqShift χ = 0 := by
          have h1 : 2 * j + sqShift χ = 0 := (Prod.mk.inj hjk2).1
          unfold sqShift at h1 ⊢; split_ifs at h1 ⊢ <;> omega
        have hj0 : j = 0 := by
          have h1 : 2 * j + sqShift χ = 0 := (Prod.mk.inj hjk2).1; omega
        have hχ_nt : χ.isNontrivial := by
          rcases hnt_jk with h | h
          · exact h
          · exact absurd (Prod.ext hj0 hk0) h
        have hrq : χ.isRealQuad := ⟨hχ_nt, hsq_triv, hsh0⟩
        have hγ_gt : η / 2 < |γ| := by
          by_contra hle
          exact hcase3 ⟨hrq, Prod.ext hj0 hk0, not_lt.mp hle⟩
        have h3 := hL_triv hM χ.sq σ (2 * γ) hsq_triv hσ1 hσ2
        rw [show 2 * j + sqShift χ = 0 by omega, show 2 * k = 0 by omega]
        have hH2_le : (M : ℝ) * (|2 * γ| + 4) ≤ 3 * H := by
          have habs3 : |2 * γ| = 2 * |γ| := by rw [abs_mul, abs_of_pos (by norm_num)]
          dsimp only [H]
          have h1 : (0 : ℝ) ≤ (|j| : ℝ) := by exact_mod_cast abs_nonneg j
          have h2 : (0 : ℝ) ≤ (|k| : ℝ) := by exact_mod_cast abs_nonneg k
          nlinarith [abs_nonneg γ]
        have hlog2_le : Real.log ((M : ℝ) * (|2 * γ| + 4) / (σ - 1)) ≤ Real.log (3 * H / η) := by
          rw [show σ - 1 = η by dsimp only [σ]; ring]
          exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hH2_le hη_pos.le)
        have hpole_le : ((((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * I) - 1)⁻¹).re ≤ 1 / (2 * η) := by
          rw [Complex.inv_re]
          have hre_sub : (((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * I) - 1).re = η := by simp [σ]
          have him_sub : (((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * I) - 1).im = 2 * γ := by simp
          have hnsq : Complex.normSq (((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * I) - 1) = η ^ 2 + (2 * γ) ^ 2 := by
            rw [Complex.normSq_apply, hre_sub, him_sub]; ring
          rw [hre_sub, hnsq, div_le_div_iff₀ (by positivity) (by positivity)]
          have h2γ_sq : η ^ 2 ≤ (2 * γ) ^ 2 := by
            have h1 : η ≤ |2 * γ| := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
            have h2 := sq_le_sq' (by linarith) h1
            rwa [sq_abs] at h2
          nlinarith
        linarith [mul_le_mul_of_nonneg_left hlog2_le (by linarith : (0 : ℝ) ≤ K₀)]
    -- Combine Term 1, Term 2, Term 3 into the final contradiction!
    have h15_4 : (25 : ℝ) / 7 / η ≤ (15 : ℝ) / 4 / (σ - β) := by
      rw [div_le_div_iff₀ hη_pos (by linarith)]; linarith
    have hcomb : (1 : ℝ) / 14 / η ≤ 3 * K₁ + 4 * K₀ * Real.log (H / η) + K₀ * Real.log (3 * H / η) := by
      have h415 : 4 * ((15 : ℝ) / 16 / (σ - β)) = (15 : ℝ) / 4 / (σ - β) := by ring
      have hη_arith : (1 : ℝ) / 14 / η = (25 : ℝ) / 7 / η - 3 * (1 / η) - 1 / (2 * η) := by ring
      linarith only [h341, ht1, ht2, ht3, h15_4, h415, hη_arith]
    have hlhs_val : (1 : ℝ) / 14 / η = (100 : ℝ) / 7 * K3 * Real.log H := by
      dsimp only [η]; field_simp; ring
    rw [hlhs_val] at hcomb
    have hK3_dom' : 3 * K₁ + 4 * K₀ * ((Real.log (200 * K3) + 2) * Real.log H) +
        K₀ * ((Real.log (200 * K3) + 4) * Real.log H) < (100 : ℝ) / 7 * K3 * Real.log H := by
      have hlogK3_nn : 0 ≤ Real.log (200 * K3) := Real.log_nonneg (by linarith)
      have hsum_le : 3 * K₁ + 4 * K₀ * (Real.log (200 * K3) + 2) + K₀ * (Real.log (200 * K3) + 4) ≤
          3 * K₁ + 6 * K₀ * (Real.log (200 * K3) + 2) := by
        nlinarith only [hlogK3_nn, hK0_ge1]
      nlinarith only [hsum_le, hK3_dom, hK1_ge1, hK0_ge1, hlogH_ge1, hK3_ge]
    nlinarith only [hcomb, hK3_dom', hlog_H_η, hlog3H, hK0_ge1]


end

end HeathBrown2001
