import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5ZeroFree1

/-!
# Zero-Free Region and Strip Logarithmic-Derivative Bounds for 3-Parameter Hecke L-Functions

Combines `Cyc5ZeroFree1` and `Cyc5AnalyticTools` to prove:
* `zf_zero_free_region`: Uniform zero-free region `{1 - η_zf ≤ Re s, |Im s| ≤ T + 1}` for
  `hecke_LFunction_mul_sub_one 1` (principal) and `hecke_LFunction q χ m k1 k2` (non-principal),
  assuming `SiegelLowerProp`.
* `hecke_logDeriv_strip_of_siegel : SiegelLowerProp → HeckeLogDerivStripProp`: Uniform
  analyticity and `O(q^ε (log Q)^3)` upper bounds for `-L'/L` (and `-((s-1)L)'/((s-1)L)`)
  on `[1 - η, 2] × [-T, T]`.
-/

namespace Cyc5Mitsui

open Complex Real

/-! ### Section 1: Uniform Bounds on `hecke_LFunction_mul_sub_one` and Near `s = 1` -/

lemma zf_LFunction_mul_sub_one_bound :
    ∃ C_F : ℝ, 0 < C_F ∧
      ∀ (q : ℕ) [NeZero q] (s : ℂ), 7 / 8 ≤ s.re →
        ‖hecke_LFunction_mul_sub_one q s‖ ≤ C_F * (q : ℝ) ^ 4 * (1 + ‖s‖) ^ 2 := by
  obtain ⟨C_reg, hC_reg, hreg⟩ := hecke_LFunction_reg_bound
  have hrho := cyc5Rho_pos
  refine ⟨cyc5Rho + C_reg, by linarith, fun q _ s hs => ?_⟩
  have hrel : hecke_LFunction_mul_sub_one q s =
      hecke_mainCoeff q 1 0 0 0 + (s - 1) * hecke_LFunction_reg q s := by
    unfold hecke_LFunction_mul_sub_one hecke_LFunction_reg; ring
  rw [hrel]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq4 : (1 : ℝ) ≤ (q : ℝ) ^ 4 := one_le_pow₀ hq1
  have hmc : ‖hecke_mainCoeff q 1 0 0 0‖ ≤ cyc5Rho := by
    rw [hecke_mainCoeff_principal, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htot_le : (cTotientNat q : ℝ) ≤ (q : ℝ) ^ 4 := by exact_mod_cast hecke_cTotientNat_le q
    have hdiv : (cTotientNat q : ℝ) / (q : ℝ) ^ 4 ≤ 1 := (div_le_one (by positivity)).mpr htot_le
    nlinarith
  have hs1 : ‖s - 1‖ ≤ 1 + ‖s‖ := by
    calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le s 1
      _ = 1 + ‖s‖ := by rw [norm_one]; ring
  have hrb := hreg q s hs
  have hP1 : 1 ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
  calc ‖hecke_mainCoeff q 1 0 0 0 + (s - 1) * hecke_LFunction_reg q s‖
      ≤ ‖hecke_mainCoeff q 1 0 0 0‖ + ‖s - 1‖ * ‖hecke_LFunction_reg q s‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_mul])
    _ ≤ cyc5Rho + (1 + ‖s‖) * (C_reg * (q : ℝ) ^ 4 * (1 + ‖s‖)) := by
        have h2 := mul_le_mul hs1 hrb (norm_nonneg _) (by positivity)
        linarith
    _ ≤ cyc5Rho * (q : ℝ) ^ 4 * (1 + ‖s‖) ^ 2 + C_reg * (q : ℝ) ^ 4 * (1 + ‖s‖) ^ 2 := by
        have h1 : cyc5Rho ≤ cyc5Rho * (q : ℝ) ^ 4 * (1 + ‖s‖) ^ 2 := by
          have : 1 ≤ (q : ℝ) ^ 4 * (1 + ‖s‖) ^ 2 := by nlinarith
          nlinarith
        linarith
    _ = (cyc5Rho + C_reg) * (q : ℝ) ^ 4 * (1 + ‖s‖) ^ 2 := by ring

lemma zf_principal_one_ball_nonzero :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 16 ∧
      ∀ z ∈ Metric.closedBall (1 : ℂ) r₀, hecke_LFunction_mul_sub_one 1 z ≠ 0 := by
  have hcont : ContinuousAt (hecke_LFunction_mul_sub_one 1) (1 : ℂ) :=
    ((hecke_LFunction_mul_sub_one_differentiableOn 1).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))).continuousAt
  have hval : hecke_LFunction_mul_sub_one 1 1 = (cyc5Rho : ℂ) := by
    rw [hecke_LFunction_mul_sub_one_at_one, hecke_mainCoeff_principal]
    have htot1 : cTotientNat 1 = 1 := by
      have := hecke_cTotientNat_pos (q := 1) le_rfl
      have := hecke_cTotientNat_le 1; omega
    simp [htot1]
  have hrho := cyc5Rho_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (cyc5Rho / 2) (by linarith)
  refine ⟨min (1 / 16) (δ / 2), by positivity, min_le_left _ _, fun z hz h0 => ?_⟩
  have hlt : dist z (1 : ℂ) < δ :=
    (Metric.mem_closedBall.mp hz).trans_lt (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hdist := hδ hlt
  rw [h0, hval, dist_eq_norm, zero_sub, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hrho.le] at hdist
  linarith

/-! ### Section 2: Uniform Zero-Free Region -/

private lemma zf_LFunction_ne_zero_of_re_gt_one (q : ℕ) [NeZero q] (χ : hecke_Char q)
    (m k1 k2 : ℤ) {s : ℂ} (hs : 1 < s.re) :
    hecke_LFunction q χ m k1 k2 s ≠ 0 := by
  rw [hecke_LFunction_eq_LSeries q χ m k1 k2 hs]
  exact hecke_LSeries_ne_zero q χ m k1 k2 hs

private lemma zf_LFunction_mul_sub_one_ne_zero_of_re_gt_one (q : ℕ) [NeZero q]
    {s : ℂ} (hs : 1 < s.re) :
    hecke_LFunction_mul_sub_one q s ≠ 0 := by
  have hs1 : s ≠ 1 := by intro h; rw [h, Complex.one_re] at hs; linarith
  rw [← hecke_mul_sub_one_LFunction_eq q hs1]
  exact mul_ne_zero (sub_ne_zero.mpr hs1) (zf_LFunction_ne_zero_of_re_gt_one q 1 0 0 0 hs)

private lemma zf_diffContOnCl_of_ball_re_gt {f : ℂ → ℂ} {s₀ : ℂ} {R : ℝ}
    (hdiff : DifferentiableOn ℂ f {z : ℂ | 3 / 4 < z.re})
    (hre : 3 / 4 < s₀.re - R) :
    DiffContOnCl ℂ f (Metric.ball s₀ R) := by
  have hsub : Metric.closedBall s₀ R ⊆ {z : ℂ | 3 / 4 < z.re} := by
    intro z hz
    have hd : ‖z - s₀‖ ≤ R := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
    have h1 : |z.re - s₀.re| ≤ R := by
      calc |z.re - s₀.re| = |(z - s₀).re| := by simp
        _ ≤ ‖z - s₀‖ := Complex.abs_re_le_norm _
        _ ≤ R := hd
    show 3 / 4 < z.re
    linarith [(abs_le.mp h1).1]
  have hcl : closure (Metric.ball s₀ R) ⊆ {z : ℂ | 3 / 4 < z.re} :=
    (Metric.closure_ball_subset_closedBall).trans hsub
  exact ⟨hdiff.mono (Metric.ball_subset_closedBall.trans hsub), (hdiff.continuousOn).mono hcl⟩

private lemma zf_LFunction_mul_sub_one_eventuallyEq (q : ℕ) [NeZero q] {s₀ : ℂ} (hs₀ : 1 < s₀.re) :
    hecke_LFunction_mul_sub_one q =ᶠ[nhds s₀] (fun z => (z - 1) * hecke_LFunction q 1 0 0 0 z) := by
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hopen.mem_nhds hs₀] with z hz
  have hz1 : z ≠ 1 := by intro h; rw [h, Complex.one_re] at hz; linarith
  exact (hecke_mul_sub_one_LFunction_eq q hz1).symm

set_option maxHeartbeats 1600000 in
/-- **Uniform Zero-Free Region**: Under `SiegelLowerProp`, for every `ε > 0`, there is `c_zf ∈ (0, 1/16]`
such that for all `q, χ, m, k1, k2` and `T ≥ 2`, letting `Q = max 4 (q * (1 + |m| + |k1| + |k2| + T))`
and `eta_zf = c_zf / (q^ε * (log Q)^2)`:
* `hecke_LFunction_mul_sub_one 1 s ≠ 0` on `{1 - eta_zf ≤ Re s, |Im s| ≤ T + 1}`,
* if `¬(χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0)`, `hecke_LFunction q χ m k1 k2 s ≠ 0` on
  `{1 - eta_zf ≤ Re s, |Im s| ≤ T + 1}`. -/
theorem zf_zero_free_region (hSiegel : SiegelLowerProp) {ε : ℝ} (hε : 0 < ε) :
    ∃ c_zf : ℝ, 0 < c_zf ∧ c_zf ≤ 1 / 16 ∧
      ∀ (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) (T : ℝ),
        2 ≤ T →
        let Q : ℝ := max 4 ((q : ℝ) * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T))
        let eta_zf : ℝ := c_zf / ((q : ℝ) ^ ε * (Real.log Q) ^ 2)
        ∀ s : ℂ, 1 - eta_zf ≤ s.re → |s.im| ≤ T + 1 →
          (χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0 → hecke_LFunction_mul_sub_one 1 s ≠ 0) ∧
          (¬(χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0) → hecke_LFunction q χ m k1 k2 s ≠ 0) := by
  obtain ⟨c_lo, hc_lo, hL_lo⟩ := zf_LFunction_lower_gt_one
  obtain ⟨C_L, hC_L, hL_up⟩ := hecke_LFunction_bound
  obtain ⟨C_F, hC_F, hF_up⟩ := zf_LFunction_mul_sub_one_bound
  obtain ⟨r₀, hr₀_pos, hr₀_le, hr₀_nz⟩ := zf_principal_one_ball_nonzero
  obtain ⟨C_bl, hC_bl, hbl⟩ := zf_LFunction_ball_one_log_bound
  obtain ⟨c_s, hc_s, hS⟩ := hSiegel ε hε
  -- Universal constants for R = 1/16 and M = C_M * Q^12
  let R : ℝ := 1 / 16
  have hR : 0 < R := by norm_num
  let C_top : ℝ := max C_L C_F
  have hC_top : 0 < C_top := lt_of_lt_of_le hC_L (le_max_left _ _)
  let A_coef : ℝ := 100 * C_top * (300 / R) ^ 2 / c_lo
  have hA_coef : 0 < A_coef := by dsimp [A_coef]; positivity
  let C_M : ℝ := max (max (Real.exp 1) (Real.exp (20 * R / (300 * r₀)))) ((16 * A_coef) ^ 2)
  have hCM_exp : Real.exp 1 ≤ C_M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCM_r0 : Real.exp (20 * R / (300 * r₀)) ≤ C_M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCM_A : (16 * A_coef) ^ 2 ≤ C_M := le_max_right _ _
  have hCM_pos : 0 < C_M := lt_of_lt_of_le (Real.exp_pos 1) hCM_exp
  let K_log : ℝ := Real.log C_M + 12
  have hK_log : 1 ≤ K_log := by
    have : 1 ≤ Real.log C_M := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log C_M := Real.log_le_log (Real.exp_pos 1) hCM_exp
    dsimp [K_log]; linarith
  -- Choose c_zf small enough to satisfy all 4 branches
  let c_zf : ℝ := min (min (1 / 16) (R / (1500 * K_log)))
    (min (1 / 64) (c_s / (256 * C_bl)))
  have hc_zf_pos : 0 < c_zf := by
    have h1 : 0 < R / (1500 * K_log) := by positivity
    have h2 : 0 < c_s / (256 * C_bl) := by positivity
    dsimp [c_zf]; positivity
  have hc_zf_le16 : c_zf ≤ 1 / 16 := (min_le_left _ _).trans (min_le_left _ _)
  have hc_zf_1500 : c_zf ≤ R / (1500 * K_log) := (min_le_left _ _).trans (min_le_right _ _)
  have hc_zf_64 : c_zf ≤ 1 / 64 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_zf_siegel : c_zf ≤ c_s / (256 * C_bl) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c_zf, hc_zf_pos, hc_zf_le16, fun q _ χ m k1 k2 T hT => ?_⟩
  dsimp only
  set Q : ℝ := max 4 ((q : ℝ) * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T))
  set eta_zf : ℝ := c_zf / ((q : ℝ) ^ ε * (Real.log Q) ^ 2)
  intro s hs_re hs_im
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq_eps : (1 : ℝ) ≤ (q : ℝ) ^ ε := Real.one_le_rpow hq1 hε.le
  have hQ4 : (4 : ℝ) ≤ Q := le_max_left _ _
  have hQ1 : (1 : ℝ) ≤ Q := by linarith
  have hQ_pos : (0 : ℝ) < Q := by linarith
  have hq_le_Q : (q : ℝ) ≤ Q := by
    have h1 : (q : ℝ) * 1 ≤ (q : ℝ) * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (m : ℝ), abs_nonneg (k1 : ℝ), abs_nonneg (k2 : ℝ)])
        (by linarith)
    linarith [le_max_right (4 : ℝ) ((q : ℝ) * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T))]
  have hparam_le_Q : 1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T ≤ Q := by
    have h1 : 1 * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T) ≤
        (q : ℝ) * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T) :=
      mul_le_mul_of_nonneg_right hq1 (by linarith [abs_nonneg (m : ℝ), abs_nonneg (k1 : ℝ), abs_nonneg (k2 : ℝ)])
    linarith [le_max_right (4 : ℝ) ((q : ℝ) * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T))]
  have hlogQ_ge1 : (1 : ℝ) ≤ Real.log Q := by
    have he4 : Real.exp 1 ≤ Q := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log Q := Real.log_le_log (Real.exp_pos 1) he4
  -- Define M = C_M * Q^12
  let M : ℝ := C_M * Q ^ (12 : ℕ)
  have hM_exp : Real.exp 1 ≤ M := by
    have : (1 : ℝ) ≤ Q ^ (12 : ℕ) := one_le_pow₀ hQ1
    dsimp [M]; nlinarith [Real.exp_pos 1]
  have hM1 : 1 ≤ M := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hM_exp
  have hlogM_ge1 : 1 ≤ Real.log M := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos 1) hM_exp
  have hlogM_le : Real.log M ≤ K_log * Real.log Q := by
    dsimp only [M, K_log]
    rw [Real.log_mul hCM_pos.ne' (pow_pos hQ_pos 12).ne', Real.log_pow]
    have h1 : Real.log C_M ≤ Real.log C_M * Real.log Q :=
      le_mul_of_one_le_right (Real.log_nonneg (le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hCM_exp)) hlogQ_ge1
    push_cast; linarith
  have hlogM_r0 : 20 * R / (300 * r₀) ≤ Real.log M := by
    have hle : Real.exp (20 * R / (300 * r₀)) ≤ M := by
      have : (1 : ℝ) ≤ Q ^ (12 : ℕ) := one_le_pow₀ hQ1
      dsimp [M]; nlinarith [Real.exp_pos (20 * R / (300 * r₀))]
    calc 20 * R / (300 * r₀) = Real.log (Real.exp (20 * R / (300 * r₀))) := (Real.log_exp _).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos _) hle
  -- Note eta_zf ≤ R / (1500 * log M) ≤ R / (600 * log M) ≤ R / (200 * log M)
  have heta_le_1500 : eta_zf ≤ R / (1500 * Real.log M) := by
    have hden : 1500 * Real.log M ≤ 1500 * K_log * ((q : ℝ) ^ ε * (Real.log Q) ^ 2) := by
      have h1 : Real.log Q ≤ (q : ℝ) ^ ε * (Real.log Q) ^ 2 := by
        have hsq : Real.log Q ≤ (Real.log Q) ^ 2 := by nlinarith
        nlinarith
      nlinarith
    calc eta_zf = c_zf / ((q : ℝ) ^ ε * (Real.log Q) ^ 2) := rfl
      _ ≤ (R / (1500 * K_log)) / ((q : ℝ) ^ ε * (Real.log Q) ^ 2) :=
          div_le_div_of_nonneg_right hc_zf_1500 (by positivity)
      _ = R / (1500 * K_log * ((q : ℝ) ^ ε * (Real.log Q) ^ 2)) := by rw [div_div]
      _ ≤ R / (1500 * Real.log M) := div_le_div_of_nonneg_left hR.le (by positivity) hden
  have heta_le_16 : eta_zf ≤ 1 / 16 := by
    have hden : (1 : ℝ) ≤ (q : ℝ) ^ ε * (Real.log Q) ^ 2 := by nlinarith
    calc eta_zf = c_zf / ((q : ℝ) ^ ε * (Real.log Q) ^ 2) := rfl
      _ ≤ c_zf / 1 := div_le_div_of_nonneg_left hc_zf_pos.le zero_lt_one hden
      _ = c_zf := div_one _
      _ ≤ 1 / 16 := hc_zf_le16
  -- Reusable ratio-bound helpers on closedBall ((1 + δ) + u*I) R for R/(300 log M) ≤ δ ≤ 1/16, |u| ≤ 2(T+1)
  have hnorm_ball : ∀ {δ u : ℝ} {z : ℂ}, 0 < δ → δ ≤ 1 / 16 → |u| ≤ 2 * (T + 1) →
      z ∈ Metric.closedBall (((1 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I) R →
      7 / 8 ≤ z.re ∧ 1 + ‖z‖ ≤ 5 * Q := by
    intro δ u z hδ0 hδ1 hu hz
    have hd : ‖z - (((1 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤ R := by
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
    have hre : 7 / 8 ≤ z.re := by
      have h1 : |z.re - (1 + δ)| ≤ R := by
        calc |z.re - (1 + δ)| = |(z - (((1 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I)).re| := by simp
          _ ≤ ‖z - (((1 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
          _ ≤ R := hd
      dsimp [R] at *; linarith [(abs_le.mp h1).1]
    have hnorm : 1 + ‖z‖ ≤ 5 * Q := by
      have hc : ‖(((1 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ ≤ 1 + δ + |u| := by
        calc ‖(((1 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖
            ≤ ‖((1 + δ : ℝ) : ℂ)‖ + ‖(u : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = 1 + δ + |u| := by
              rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul,
                Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      have hz_le : ‖z‖ ≤ 1 + δ + |u| + R := by
        have := norm_sub_norm_le z (((1 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I)
        linarith
      dsimp [R] at *
      linarith [abs_nonneg (m : ℝ), abs_nonneg (k1 : ℝ), abs_nonneg (k2 : ℝ)]
    exact ⟨hre, hnorm⟩
  have hbound_F : ∀ (r : ℕ) [NeZero r], (r : ℝ) ≤ Q →
      ∀ {δ u : ℝ}, R / (300 * Real.log M) ≤ δ → δ ≤ 1 / 16 → |u| ≤ 2 * (T + 1) →
      ∀ z ∈ Metric.closedBall (((1 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I) R,
        ‖hecke_LFunction_mul_sub_one r z‖ ≤
          M * ‖hecke_LFunction_mul_sub_one r (((1 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ := by
    intro r _ hr δ u hδ_lo hδ_hi hu z hz
    have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
    obtain ⟨hre, hzn⟩ := hnorm_ball hδ0 hδ_hi hu hz
    set w₀ : ℂ := ((1 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I
    have hw₀_re : w₀.re = 1 + δ := by simp [w₀]
    have hw₀_ne1 : w₀ ≠ 1 := by intro h; rw [h, Complex.one_re] at hw₀_re; linarith
    have hlo_L := hL_lo r 1 0 0 0 w₀ (by linarith) (by linarith)
    rw [hw₀_re, show 1 + δ - 1 = δ by ring] at hlo_L
    have hsub_ge : δ ≤ ‖w₀ - 1‖ := by
      have : |w₀.re - 1| ≤ ‖w₀ - 1‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w₀ - 1)
      rw [hw₀_re, show 1 + δ - 1 = δ by ring, abs_of_pos hδ0] at this; exact this
    have hlo_F : c_lo * δ ^ 2 ≤ ‖hecke_LFunction_mul_sub_one r w₀‖ := by
      rw [← hecke_mul_sub_one_LFunction_eq r hw₀_ne1, norm_mul]
      calc c_lo * δ ^ 2 = δ * (c_lo * δ) := by ring
        _ ≤ ‖w₀ - 1‖ * ‖hecke_LFunction r 1 0 0 0 w₀‖ :=
            mul_le_mul hsub_ge hlo_L (by positivity) (norm_nonneg _)
    have hup_F : ‖hecke_LFunction_mul_sub_one r z‖ ≤ 25 * C_top * Q ^ 6 := by
      have h1 := hF_up r z hre
      have hr4 : (r : ℝ) ^ 4 ≤ Q ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg r) hr 4
      have hz2 : (1 + ‖z‖) ^ 2 ≤ (5 * Q) ^ 2 := pow_le_pow_left₀ (by positivity) hzn 2
      have hCF : C_F ≤ C_top := le_max_right _ _
      calc ‖hecke_LFunction_mul_sub_one r z‖
          ≤ C_F * (r : ℝ) ^ 4 * (1 + ‖z‖) ^ 2 := h1
        _ ≤ C_top * Q ^ 4 * (5 * Q) ^ 2 := by gcongr
        _ = 25 * C_top * Q ^ 6 := by ring
    have hAM : (16 * (A_coef * Q ^ 6)) ^ 2 ≤ M := by
      dsimp only [M]
      have : (16 * (A_coef * Q ^ 6)) ^ 2 = (16 * A_coef) ^ 2 * Q ^ 12 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hCM_A (by positivity)
    have hself := zf_self_bound_log_sq (A := A_coef * Q ^ 6) (by positivity) hM1 hAM
    have hδ_inv : 1 / δ ^ 2 ≤ (300 / R) ^ 2 * (Real.log M) ^ 2 := by
      have h1 : 1 / δ ≤ (300 / R) * Real.log M := by
        rw [div_le_iff₀ hδ0]
        have := mul_le_mul_of_nonneg_left hδ_lo (by positivity : 0 ≤ (300 / R) * Real.log M)
        have hsimp : (300 / R) * Real.log M * (R / (300 * Real.log M)) = 1 := by
          field_simp [hR.ne', (by linarith : Real.log M ≠ 0)]
        linarith
      calc 1 / δ ^ 2 = (1 / δ) ^ 2 := by ring
        _ ≤ ((300 / R) * Real.log M) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = (300 / R) ^ 2 * (Real.log M) ^ 2 := by ring
    have hratio : 25 * C_top * Q ^ 6 ≤ M * (c_lo * δ ^ 2) := by
      have hmul : 25 * C_top * Q ^ 6 / (c_lo * δ ^ 2) ≤ M := by
        calc 25 * C_top * Q ^ 6 / (c_lo * δ ^ 2)
            = (25 * C_top * Q ^ 6 / c_lo) * (1 / δ ^ 2) := by ring
          _ ≤ (25 * C_top * Q ^ 6 / c_lo) * ((300 / R) ^ 2 * (Real.log M) ^ 2) :=
              mul_le_mul_of_nonneg_left hδ_inv (by positivity)
          _ ≤ (A_coef * Q ^ 6) * (Real.log M) ^ 2 := by
              have hle1 : 25 * C_top * Q ^ 6 / c_lo * (300 / R) ^ 2 =
                  25 * (C_top * Q ^ 6 * (300 / R) ^ 2 / c_lo) := by ring
              have hle2 : A_coef * Q ^ 6 = 100 * (C_top * Q ^ 6 * (300 / R) ^ 2 / c_lo) := by
                dsimp [A_coef]; ring
              have hpos : 0 ≤ C_top * Q ^ 6 * (300 / R) ^ 2 / c_lo := by positivity
              have : 25 * C_top * Q ^ 6 / c_lo * (300 / R) ^ 2 ≤ A_coef * Q ^ 6 := by
                linarith only [hle1, hle2, hpos]
              nlinarith [sq_nonneg (Real.log M)]
          _ ≤ M := hself
      rwa [div_le_iff₀ (by positivity)] at hmul
    exact hup_F.trans (hratio.trans (mul_le_mul_of_nonneg_left hlo_F (by linarith)))
  have hbound_L : ∀ (ψ : hecke_Char q) (m' k1' k2' : ℤ),
      ¬(ψ = 1 ∧ m' = 0 ∧ k1' = 0 ∧ k2' = 0) →
      1 + |(m' : ℝ)| + |(k1' : ℝ)| + |(k2' : ℝ)| ≤ 5 * Q →
      ∀ {δ u : ℝ}, R / (300 * Real.log M) ≤ δ → δ ≤ 1 / 16 → |u| ≤ 2 * (T + 1) →
      ∀ z ∈ Metric.closedBall (((1 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I) R,
        ‖hecke_LFunction q ψ m' k1' k2' z‖ ≤
          M * ‖hecke_LFunction q ψ m' k1' k2' (((1 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ := by
    intro ψ m' k1' k2' hne' hm' δ u hδ_lo hδ_hi hu z hz
    have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
    obtain ⟨hre, hzn⟩ := hnorm_ball hδ0 hδ_hi hu hz
    set w₀ : ℂ := ((1 + δ : ℝ) : ℂ) + (u : ℂ) * Complex.I
    have hw₀_re : w₀.re = 1 + δ := by simp [w₀]
    have hlo_L : c_lo * δ ≤ ‖hecke_LFunction q ψ m' k1' k2' w₀‖ := by
      have := hL_lo q ψ m' k1' k2' w₀ (by linarith) (by linarith)
      rwa [hw₀_re, show 1 + δ - 1 = δ by ring] at this
    have hup_L : ‖hecke_LFunction q ψ m' k1' k2' z‖ ≤ 100 * C_top * Q ^ 6 := by
      have h1 := hL_up q ψ m' k1' k2' z hne' hre
      have hq4 : (q : ℝ) ^ 4 ≤ Q ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le_Q 4
      have hP : 1 + ‖z‖ + |(m' : ℝ)| + |(k1' : ℝ)| + |(k2' : ℝ)| ≤ 10 * Q := by linarith
      have hP2 : (1 + ‖z‖ + |(m' : ℝ)| + |(k1' : ℝ)| + |(k2' : ℝ)|) ^ 2 ≤ (10 * Q) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hP 2
      have hCL : C_L ≤ C_top := le_max_left _ _
      calc ‖hecke_LFunction q ψ m' k1' k2' z‖
          ≤ C_L * (q : ℝ) ^ 4 * (1 + ‖z‖ + |(m' : ℝ)| + |(k1' : ℝ)| + |(k2' : ℝ)|) ^ 2 := h1
        _ ≤ C_top * Q ^ 4 * (10 * Q) ^ 2 := by gcongr
        _ = 100 * C_top * Q ^ 6 := by ring
    have hAM : (16 * (A_coef * Q ^ 6)) ^ 2 ≤ M := by
      dsimp only [M]
      have : (16 * (A_coef * Q ^ 6)) ^ 2 = (16 * A_coef) ^ 2 * Q ^ 12 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hCM_A (by positivity)
    have hself := zf_self_bound_log_sq (A := A_coef * Q ^ 6) (by positivity) hM1 hAM
    have hδ_inv : 1 / δ ≤ (300 / R) ^ 2 * (Real.log M) ^ 2 := by
      have h1 : 1 / δ ≤ (300 / R) * Real.log M := by
        rw [div_le_iff₀ hδ0]
        have := mul_le_mul_of_nonneg_left hδ_lo (by positivity : 0 ≤ (300 / R) * Real.log M)
        have hsimp : (300 / R) * Real.log M * (R / (300 * Real.log M)) = 1 := by
          field_simp [hR.ne', (by linarith : Real.log M ≠ 0)]
        linarith
      have h300 : (1 : ℝ) ≤ (300 / R) * Real.log M := by dsimp [R]; nlinarith
      calc 1 / δ ≤ (300 / R) * Real.log M := h1
        _ ≤ ((300 / R) * Real.log M) ^ 2 := by nlinarith
        _ = (300 / R) ^ 2 * (Real.log M) ^ 2 := by ring
    have hratio : 100 * C_top * Q ^ 6 ≤ M * (c_lo * δ) := by
      have hmul : 100 * C_top * Q ^ 6 / (c_lo * δ) ≤ M := by
        calc 100 * C_top * Q ^ 6 / (c_lo * δ)
            = (100 * C_top * Q ^ 6 / c_lo) * (1 / δ) := by ring
          _ ≤ (100 * C_top * Q ^ 6 / c_lo) * ((300 / R) ^ 2 * (Real.log M) ^ 2) :=
              mul_le_mul_of_nonneg_left hδ_inv (by positivity)
          _ = (A_coef * Q ^ 6) * (Real.log M) ^ 2 := by dsimp [A_coef]; ring
          _ ≤ M := hself
      rwa [div_le_iff₀ (by positivity)] at hmul
    exact hup_L.trans (hratio.trans (mul_le_mul_of_nonneg_left hlo_L (by linarith)))
  -- Split into s.re > 1 (immediate from Euler product) and s.re ≤ 1
  by_cases hs1 : 1 < s.re
  · exact ⟨fun _ => zf_LFunction_mul_sub_one_ne_zero_of_re_gt_one 1 hs1,
      fun _ => zf_LFunction_ne_zero_of_re_gt_one q χ m k1 k2 hs1⟩
  · push Not at hs1
    set β : ℝ := s.re
    set t : ℝ := s.im
    have hs_eq : s = (β : ℂ) + (t : ℂ) * Complex.I := (Complex.re_add_im s).symm
    have hβ_lo : 1 - R / (1500 * Real.log M) ≤ β := by linarith
    constructor
    · -- Case 1: Principal (q = 1)
      intro _
      rw [hs_eq]
      set δ : ℝ := R / (300 * Real.log M)
      have hδ_pos : 0 < δ := by positivity
      have hδ_le : δ ≤ 1 / 16 := by
        dsimp [δ, R]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have h10δ_le : 10 * δ ≤ r₀ / 2 := by
        dsimp only [δ]
        have := mul_le_mul_of_nonneg_left hlogM_r0 (by positivity : 0 ≤ 300 * r₀)
        have h1 : 300 * r₀ * (20 * R / (300 * r₀)) = 20 * R := by field_simp [hr₀_pos.ne']
        rw [h1] at this
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      by_cases ht_small : |t| < 10 * δ
      · apply hr₀_nz
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : ((β : ℂ) + (t : ℂ) * Complex.I) - 1 = ((β - 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
          push_cast; ring
        rw [hsub]
        have hβ_gap : |β - 1| ≤ r₀ / 2 := by
          rw [abs_of_nonpos (by linarith)]
          have : R / (1500 * Real.log M) = δ / 5 := by dsimp [δ]; ring
          linarith
        calc ‖((β - 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I‖
            ≤ ‖((β - 1 : ℝ) : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |β - 1| + |t| := by
              rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
                Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ r₀ / 2 + r₀ / 2 := by linarith
          _ = r₀ := by ring
      · push Not at ht_small
        set s₀ : ℂ := ((1 + δ : ℝ) : ℂ)
        have hs0_re : s₀.re = 1 + δ := Complex.ofReal_re (1 + δ)
        have hs1_re : (s₀ + (t : ℂ) * Complex.I).re = 1 + δ := by
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, hs0_re]
        have hs0_form : s₀ = ((1 + δ : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I := by
          simp only [s₀, Complex.ofReal_zero, zero_mul, add_zero]
        have hs2_form : s₀ + (2 * t : ℂ) * Complex.I = ((1 + δ : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I := by
          simp only [s₀, Complex.ofReal_mul, Complex.ofReal_ofNat]
        have hs2_re : (s₀ + (2 * t : ℂ) * Complex.I).re = 1 + δ := by
          rw [hs2_form]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
        have hs0_gt : 1 < s₀.re := by linarith only [hs0_re, hδ_pos]
        have hs1_gt : 1 < (s₀ + (t : ℂ) * Complex.I).re := by linarith only [hs1_re, hδ_pos]
        have hs2_gt : 1 < (s₀ + (2 * t : ℂ) * Complex.I).re := by linarith only [hs2_re, hδ_pos]
        have h341 := hecke_three_four_one 1 1 0 0 0 (σ := 1 + δ) (by linarith only [hδ_pos]) t
        have h341' : 0 ≤ 3 * (-(deriv (hecke_LFunction 1 1 0 0 0) s₀ / hecke_LFunction 1 1 0 0 0 s₀).re) +
            4 * (-(deriv (hecke_LFunction 1 1 0 0 0) (s₀ + (t : ℂ) * Complex.I) /
              hecke_LFunction 1 1 0 0 0 (s₀ + (t : ℂ) * Complex.I)).re) +
            (-(deriv (hecke_LFunction 1 1 0 0 0) (s₀ + (2 * t : ℂ) * Complex.I) /
              hecke_LFunction 1 1 0 0 0 (s₀ + (2 * t : ℂ) * Complex.I)).re) := by
          have hsq1 : ((1 : hecke_Char 1) ^ 2) = 1 := one_pow 2
          have hsqM : hecke_sqM (1 : hecke_Char 1) 0 0 = 0 := by
            unfold hecke_sqM hecke_mulM
            have h0 : hecke_alpha (1 : hecke_Char 1) 0 = 0 := hecke_alpha_principal_zero 1
            have h11 : hecke_alpha ((1 : hecke_Char 1) * 1) (0 + 0) = 0 := by rw [mul_one, add_zero, h0]
            have hd := (Classical.choose_spec (hecke_alpha_mul_int (1 : hecke_Char 1) 1 0 0)).2
            have hd0 : Classical.choose (hecke_alpha_mul_int (1 : hecke_Char 1) 1 0 0) = 0 := by
              have : ((Classical.choose (hecke_alpha_mul_int (1 : hecke_Char 1) 1 0 0) : ℤ) : ℝ) = 0 := by
                linarith only [hd, h0, h11]
              exact_mod_cast this
            rw [hd0]; simp
          have hsqK1 : hecke_sqK1 (1 : hecke_Char 1) 0 0 = 0 := by
            have ha := hecke_a1_sq_param (1 : hecke_Char 1) 0 0
            rw [one_pow, show hecke_sqK2 0 = 0 from rfl, hecke_a1_principal_zero, mul_zero] at ha
            unfold hecke_a1 at ha; rw [hecke_c_principal_zero, add_zero] at ha; omega
          have hsqK2 : hecke_sqK2 0 = 0 := rfl
          rw [hsq1, hsqM, hsqK1, hsqK2] at h341
          rw [← hs2_form] at h341
          rw [zf_deriv_LFunction_eq_LSeries 1 1 0 0 0 hs0_gt,
            hecke_LFunction_eq_LSeries 1 1 0 0 0 hs0_gt,
            zf_deriv_LFunction_eq_LSeries 1 1 0 0 0 hs1_gt,
            hecke_LFunction_eq_LSeries 1 1 0 0 0 hs1_gt,
            zf_deriv_LFunction_eq_LSeries 1 1 0 0 0 hs2_gt,
            hecke_LFunction_eq_LSeries 1 1 0 0 0 hs2_gt]
          simpa only [Complex.neg_re] using h341
        have hF_diff := hecke_LFunction_mul_sub_one_differentiableOn 1
        have hL_diff_at : ∀ z : ℂ, 1 < z.re → DifferentiableAt ℂ (hecke_LFunction 1 1 0 0 0) z := fun z hz => by
          have hev : hecke_LFunction 1 1 0 0 0 =ᶠ[nhds z] hecke_LSeries 1 1 0 0 0 :=
            Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨{w : ℂ | 1 < w.re}, (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz,
                fun _ hw => hecke_LFunction_eq_LSeries 1 1 0 0 0 hw⟩
          exact ((hecke_LSeries_hasDerivAt 1 1 0 0 0 hz).differentiableAt).congr_of_eventuallyEq hev
        have hF_z : ∀ w : ℂ, hecke_LFunction_mul_sub_one 1 w = 0 → w.re ≤ 1 := fun w hw => by
          by_contra hgt; push Not at hgt
          exact zf_LFunction_mul_sub_one_ne_zero_of_re_gt_one 1 hgt hw
        have hre_R : 3 / 4 < (1 + δ) - R := by dsimp [R]; linarith only [hδ_pos]
        have h0_le : |(0 : ℝ)| ≤ 2 * (T + 1) := by rw [abs_zero]; linarith only [hT]
        have ht_le : |t| ≤ 2 * (T + 1) := by linarith only [hs_im, hT]
        have h2t_le : |(2 * t : ℝ)| ≤ 2 * (T + 1) := by rw [abs_mul, abs_of_pos two_pos]; linarith only [hs_im]
        refine zf_zero_free_principal_nonreal (s₀ := s₀) hR hM_exp ht_small hβ_lo hs1 rfl
          (zf_diffContOnCl_of_ball_re_gt hF_diff (by rw [hs0_re]; exact hre_R))
          (zf_LFunction_mul_sub_one_eventuallyEq 1 hs0_gt)
          (hL_diff_at s₀ hs0_gt) (zf_LFunction_ne_zero_of_re_gt_one 1 1 0 0 0 hs0_gt)
          (fun z hz => by rw [hs0_form] at hz ⊢; exact hbound_F 1 (by simpa using hQ1) le_rfl hδ_le h0_le z hz)
          (fun w _ hw => hF_z w hw)
          (zf_diffContOnCl_of_ball_re_gt hF_diff (by rw [hs1_re]; exact hre_R))
          (zf_LFunction_mul_sub_one_eventuallyEq 1 hs1_gt)
          (hL_diff_at _ hs1_gt) (zf_LFunction_ne_zero_of_re_gt_one 1 1 0 0 0 hs1_gt)
          (fun z hz => hbound_F 1 (by simpa using hQ1) le_rfl hδ_le ht_le z hz)
          (fun w _ hw => hF_z w hw)
          (zf_diffContOnCl_of_ball_re_gt hF_diff (by rw [hs2_re]; exact hre_R))
          (zf_LFunction_mul_sub_one_eventuallyEq 1 hs2_gt)
          (hL_diff_at _ hs2_gt) (zf_LFunction_ne_zero_of_re_gt_one 1 1 0 0 0 hs2_gt)
          (fun z hz => by rw [hs2_form] at hz ⊢; exact hbound_F 1 (by simpa using hQ1) le_rfl hδ_le h2t_le z hz)
          (fun w _ hw => hF_z w hw)
          h341'
    · -- Case 2 & Case 3: Non-principal (χ, m, k1, k2) ≠ (1, 0, 0, 0)
      intro hne
      rw [hs_eq]
      have hL1_diff := hecke_LFunction_differentiableOn q χ m k1 k2 hne
      have hF0_diff := hecke_LFunction_mul_sub_one_differentiableOn q
      have hL0_diff_at : ∀ z : ℂ, 1 < z.re → DifferentiableAt ℂ (hecke_LFunction q 1 0 0 0) z := fun z hz => by
        have hev : hecke_LFunction q 1 0 0 0 =ᶠ[nhds z] hecke_LSeries q 1 0 0 0 :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨{w : ℂ | 1 < w.re}, (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz,
              fun _ hw => hecke_LFunction_eq_LSeries q 1 0 0 0 hw⟩
        exact ((hecke_LSeries_hasDerivAt q 1 0 0 0 hz).differentiableAt).congr_of_eventuallyEq hev
      have hF0_z : ∀ w : ℂ, hecke_LFunction_mul_sub_one q w = 0 → w.re ≤ 1 := fun w hw => by
        by_contra hgt; push Not at hgt
        exact zf_LFunction_mul_sub_one_ne_zero_of_re_gt_one q hgt hw
      have hL1_z : ∀ w : ℂ, hecke_LFunction q χ m k1 k2 w = 0 → w.re ≤ 1 := fun w hw => by
        by_contra hgt; push Not at hgt
        exact zf_LFunction_ne_zero_of_re_gt_one q χ m k1 k2 hgt hw
      have hparam1 : 1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| ≤ 5 * Q := by
        linarith only [hparam_le_Q, hT, hQ4]
      by_cases hsq_princ : χ ^ 2 = 1 ∧ hecke_sqM χ m k2 = 0 ∧ hecke_sqK1 χ k1 k2 = 0 ∧ hecke_sqK2 k2 = 0
      · -- Case 3: Real quadratic unit-trivial character with m = k1 = k2 = 0!
        obtain ⟨hχ_ne, hsq, hm0, hk10, hk20, hunit⟩ := (zf_sq_eq_principal_iff χ m k1 k2 hne).mp hsq_princ
        rw [hm0, hk10, hk20] at hne hL1_diff hL1_z hsq_princ ⊢
        have hparam0 : 1 + |((0 : ℤ) : ℝ)| + |((0 : ℤ) : ℝ)| + |((0 : ℤ) : ℝ)| ≤ 5 * Q := by
          simp only [Int.cast_zero, abs_zero, add_zero]; linarith only [hQ4]
        have hneg := hunit negZeta isUnit_negZeta
        have hphi := hunit Cyc5.phiUnit isUnit_phiUnit
        by_cases ht_big : R / (300 * Real.log M) ≤ |t|
        · -- Subcase 3a: |t| ≥ R / (300 * log M)
          set δ : ℝ := R / (300 * Real.log M)
          have hδ_pos : 0 < δ := by positivity
          have hδ_le : δ ≤ 1 / 16 := by
            dsimp [δ, R]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hlogM_ge1]
          set s₀ : ℂ := ((1 + δ : ℝ) : ℂ)
          have hs0_re : s₀.re = 1 + δ := Complex.ofReal_re (1 + δ)
          have hs1_re : (s₀ + (t : ℂ) * Complex.I).re = 1 + δ := by
            simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, hs0_re]
          have hs0_form : s₀ = ((1 + δ : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I := by
            simp only [s₀, Complex.ofReal_zero, zero_mul, add_zero]
          have hs2_form : s₀ + (2 * t : ℂ) * Complex.I = ((1 + δ : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I := by
            simp only [s₀, Complex.ofReal_mul, Complex.ofReal_ofNat]
          have hs2_re : (s₀ + (2 * t : ℂ) * Complex.I).re = 1 + δ := by
            rw [hs2_form]
            simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
          have hs0_gt : 1 < s₀.re := by linarith only [hs0_re, hδ_pos]
          have hs1_gt : 1 < (s₀ + (t : ℂ) * Complex.I).re := by linarith only [hs1_re, hδ_pos]
          have hs2_gt : 1 < (s₀ + (2 * t : ℂ) * Complex.I).re := by linarith only [hs2_re, hδ_pos]
          have h341 := hecke_three_four_one q χ 0 0 0 (σ := 1 + δ) (by linarith only [hδ_pos]) t
          rcases hsq_princ with ⟨hsq', hM', hK1', hK2'⟩
          rw [hsq', hM', hK1', hK2'] at h341
          rw [← hs2_form] at h341
          have h341' : 0 ≤ 3 * (-(deriv (hecke_LFunction q 1 0 0 0) s₀ / hecke_LFunction q 1 0 0 0 s₀).re) +
              4 * (-(deriv (hecke_LFunction q χ 0 0 0) (s₀ + (t : ℂ) * Complex.I) /
                hecke_LFunction q χ 0 0 0 (s₀ + (t : ℂ) * Complex.I)).re) +
              (-(deriv (hecke_LFunction q 1 0 0 0) (s₀ + (2 * t : ℂ) * Complex.I) /
                hecke_LFunction q 1 0 0 0 (s₀ + (2 * t : ℂ) * Complex.I)).re) := by
            rw [zf_deriv_LFunction_eq_LSeries q 1 0 0 0 hs0_gt, hecke_LFunction_eq_LSeries q 1 0 0 0 hs0_gt,
              zf_deriv_LFunction_eq_LSeries q χ 0 0 0 hs1_gt, hecke_LFunction_eq_LSeries q χ 0 0 0 hs1_gt,
              zf_deriv_LFunction_eq_LSeries q 1 0 0 0 hs2_gt, hecke_LFunction_eq_LSeries q 1 0 0 0 hs2_gt]
            simpa only [Complex.neg_re] using h341
          have hre_R : 3 / 4 < (1 + δ) - R := by dsimp [R]; linarith only [hδ_pos]
          have h0_le : |(0 : ℝ)| ≤ 2 * (T + 1) := by rw [abs_zero]; linarith only [hT]
          have ht_le : |t| ≤ 2 * (T + 1) := by linarith only [hs_im, hT]
          have h2t_le : |(2 * t : ℝ)| ≤ 2 * (T + 1) := by rw [abs_mul, abs_of_pos two_pos]; linarith only [hs_im]
          refine zf_zero_free_341_real_quad_nonreal (s₀ := s₀) hR hM_exp ht_big hβ_lo hs1 rfl
            (zf_diffContOnCl_of_ball_re_gt hF0_diff (by rw [hs0_re]; exact hre_R))
            (zf_LFunction_mul_sub_one_eventuallyEq q hs0_gt)
            (hL0_diff_at s₀ hs0_gt) (zf_LFunction_ne_zero_of_re_gt_one q 1 0 0 0 hs0_gt)
            (fun z hz => by rw [hs0_form] at hz ⊢; exact hbound_F q hq_le_Q le_rfl hδ_le h0_le z hz)
            (fun w _ hw => hF0_z w hw)
            (zf_diffContOnCl_of_ball_re_gt hL1_diff (by rw [hs1_re]; exact hre_R))
            (zf_LFunction_ne_zero_of_re_gt_one q χ 0 0 0 hs1_gt)
            (fun z hz => hbound_L χ 0 0 0 hne hparam0 le_rfl hδ_le ht_le z hz)
            (fun w _ hw => hL1_z w hw)
            (zf_diffContOnCl_of_ball_re_gt hF0_diff (by rw [hs2_re]; exact hre_R))
            (zf_LFunction_mul_sub_one_eventuallyEq q hs2_gt)
            (hL0_diff_at _ hs2_gt) (zf_LFunction_ne_zero_of_re_gt_one q 1 0 0 0 hs2_gt)
            (fun z hz => by rw [hs2_form] at hz ⊢; exact hbound_F q hq_le_Q le_rfl hδ_le h2t_le z hz)
            (fun w _ hw => hF0_z w hw)
            h341'
        · push Not at ht_big
          by_cases ht0 : t ≠ 0
          · -- Subcase 3b: 0 < |t| < R / (300 * log M) ≤ R / (200 * log M)
            set δ : ℝ := R / (40 * Real.log M)
            have hδ_pos : 0 < δ := by positivity
            have hδ_lo : R / (300 * Real.log M) ≤ δ := by
              dsimp [δ]; exact div_le_div_of_nonneg_left hR.le (by positivity) (by linarith only [hlogM_ge1])
            have hδ_hi : δ ≤ 1 / 16 := by
              dsimp [δ, R]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hlogM_ge1]
            set s₀ : ℂ := ((1 + δ : ℝ) : ℂ)
            have hs0_re : s₀.re = 1 + δ := Complex.ofReal_re (1 + δ)
            have hs0_gt : 1 < s₀.re := by linarith only [hs0_re, hδ_pos]
            have hs0_form : s₀ = ((1 + δ : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I := by
              simp only [s₀, Complex.ofReal_zero, zero_mul, add_zero]
            have ht_hi : |t| ≤ R / (200 * Real.log M) :=
              ht_big.le.trans (div_le_div_of_nonneg_left hR.le (by positivity) (by linarith only [hlogM_ge1]))
            have hβ_lo2 : 1 - R / (200 * Real.log M) ≤ β := by
              have hle : R / (1500 * Real.log M) ≤ R / (200 * Real.log M) :=
                div_le_div_of_nonneg_left hR.le (by positivity) (by linarith only [hlogM_ge1])
              linarith only [hβ_lo, hle]
            have hre_R : 3 / 4 < (1 + δ) - R := by dsimp [R]; linarith only [hδ_pos]
            have h0_le : |(0 : ℝ)| ≤ 2 * (T + 1) := by rw [abs_zero]; linarith only [hT]
            refine zf_zero_free_real_quad_small_t (s₀ := s₀) hR hM_exp ht0 ht_hi hβ_lo2 hs1 rfl
              (zf_diffContOnCl_of_ball_re_gt hF0_diff (by rw [hs0_re]; exact hre_R))
              (zf_LFunction_mul_sub_one_eventuallyEq q hs0_gt)
              (hL0_diff_at s₀ hs0_gt) (zf_LFunction_ne_zero_of_re_gt_one q 1 0 0 0 hs0_gt)
              (fun z hz => by rw [hs0_form] at hz ⊢; exact hbound_F q hq_le_Q hδ_lo hδ_hi h0_le z hz)
              (fun w _ hw => hF0_z w hw)
              (zf_diffContOnCl_of_ball_re_gt hL1_diff (by rw [hs0_re]; exact hre_R))
              (zf_LFunction_ne_zero_of_re_gt_one q χ 0 0 0 hs0_gt)
              (fun z hz => by rw [hs0_form] at hz ⊢; exact hbound_L χ 0 0 0 hne hparam0 hδ_lo hδ_hi h0_le z hz)
              (fun w _ hw => hL1_z w hw)
              (fun z hz => zf_LFunction_conj_symm χ hsq hneg hphi hz)
              (by linarith only [hs_re, heta_le_16])
              (zf_twoFactor_logderiv_re_nonpos χ hsq hneg hphi (by linarith only [hδ_pos]))
          · -- Subcase 3c: t = 0 (real zero β ≤ 1) via Siegel lower bound + ball-near-1 log bound!
            push Not at ht0
            rw [ht0, Complex.ofReal_zero, zero_mul, add_zero]
            intro hzero
            let r_b : ℝ := 1 / (32 * Real.log ((q : ℝ) + 2))
            have hq2_le_Q : (q : ℝ) + 2 ≤ Q := by
              have h3q : (q : ℝ) + 2 ≤ (q : ℝ) * 3 := by linarith only [hq1]
              have h3 : (q : ℝ) * 3 ≤ (q : ℝ) * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T) :=
                mul_le_mul_of_nonneg_left
                  (by linarith only [abs_nonneg (m : ℝ), abs_nonneg (k1 : ℝ), abs_nonneg (k2 : ℝ), hT])
                  (by linarith only [hq1])
              have hmax := le_max_right (4 : ℝ) ((q : ℝ) * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T))
              exact h3q.trans (h3.trans hmax)
            have hlog_q2_pos : 0 < Real.log ((q : ℝ) + 2) :=
              Real.log_pos (by linarith only [hq1])
            have hlog_q2_le : Real.log ((q : ℝ) + 2) ≤ Real.log Q :=
              Real.log_le_log (by linarith only [hq1]) hq2_le_Q
            have hr_b_pos : 0 < r_b := by dsimp [r_b]; positivity
            have hr_b_le : r_b ≤ 1 / 32 := by
              have hlog3 : (1 : ℝ) ≤ Real.log ((q : ℝ) + 2) := by
                calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
                  _ ≤ Real.log ((q : ℝ) + 2) :=
                      Real.log_le_log (Real.exp_pos 1) (by linarith only [hq1, Real.exp_one_lt_d9])
              dsimp [r_b]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hlog3]
            have heta_le_rb : eta_zf ≤ r_b / 2 := by
              have h1 : eta_zf ≤ (1 / 64) / Real.log Q := by
                have hden : Real.log Q ≤ (q : ℝ) ^ ε * (Real.log Q) ^ 2 := by
                  have hsq_l : Real.log Q ≤ (Real.log Q) ^ 2 := by nlinarith only [hlogQ_ge1]
                  nlinarith only [hq_eps, hsq_l, hlogQ_ge1]
                calc eta_zf = c_zf / ((q : ℝ) ^ ε * (Real.log Q) ^ 2) := rfl
                  _ ≤ (1 / 64) / ((q : ℝ) ^ ε * (Real.log Q) ^ 2) :=
                      div_le_div_of_nonneg_right hc_zf_64 (by positivity)
                  _ ≤ (1 / 64) / Real.log Q :=
                      div_le_div_of_nonneg_left (by norm_num) (by linarith only [hlogQ_ge1]) hden
              calc eta_zf ≤ (1 / 64) / Real.log Q := h1
                _ ≤ (1 / 64) / Real.log ((q : ℝ) + 2) :=
                    div_le_div_of_nonneg_left (by norm_num) hlog_q2_pos hlog_q2_le
                _ = r_b / 2 := by dsimp [r_b]; ring
            have hball_sub : Metric.ball (1 : ℂ) r_b ⊆ {z : ℂ | 3 / 4 < z.re} := by
              intro z hz
              have hd : ‖z - 1‖ < r_b := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hz
              have h1 : |z.re - 1| ≤ ‖z - 1‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - 1)
              show 3 / 4 < z.re
              linarith only [(abs_le.mp (h1.trans hd.le)).1, hr_b_le]
            have hgap := at_real_zero_gap_of_lower_bound hr_b_pos (by positivity : 0 < C_bl * Real.log ((q : ℝ) + 2))
              (by linarith only [hs_re, heta_le_rb] : 1 - r_b / 2 ≤ β) hs1 (hL1_diff.mono hball_sub)
              (fun z hz => hbl q χ hχ_ne z hz) hzero (hS q χ hχ_ne hsq hunit)
            have hgap_ge : c_s / (128 * C_bl * (q : ℝ) ^ ε * (Real.log Q) ^ 2) ≤ 1 - β := by
              have hsimp : (c_s / (q : ℝ) ^ ε) * r_b / (4 * (C_bl * Real.log ((q : ℝ) + 2))) =
                  c_s / (128 * C_bl * (q : ℝ) ^ ε * (Real.log ((q : ℝ) + 2)) ^ 2) := by
                dsimp [r_b]; ring
              rw [hsimp] at hgap
              have hden : 128 * C_bl * (q : ℝ) ^ ε * (Real.log ((q : ℝ) + 2)) ^ 2 ≤
                  128 * C_bl * (q : ℝ) ^ ε * (Real.log Q) ^ 2 := by
                have hsq_l : (Real.log ((q : ℝ) + 2)) ^ 2 ≤ (Real.log Q) ^ 2 :=
                  pow_le_pow_left₀ hlog_q2_pos.le hlog_q2_le 2
                gcongr
              exact (div_le_div_of_nonneg_left hc_s.le (by positivity) hden).trans hgap
            have heta_lt : eta_zf < c_s / (128 * C_bl * (q : ℝ) ^ ε * (Real.log Q) ^ 2) := by
              have hpos_half : 0 < c_s / (256 * C_bl * (q : ℝ) ^ ε * (Real.log Q) ^ 2) := by positivity
              calc eta_zf = c_zf / ((q : ℝ) ^ ε * (Real.log Q) ^ 2) := rfl
                _ ≤ (c_s / (256 * C_bl)) / ((q : ℝ) ^ ε * (Real.log Q) ^ 2) :=
                    div_le_div_of_nonneg_right hc_zf_siegel (by positivity)
                _ = c_s / (256 * C_bl * (q : ℝ) ^ ε * (Real.log Q) ^ 2) := by ring
                _ < c_s / (128 * C_bl * (q : ℝ) ^ ε * (Real.log Q) ^ 2) := by
                    have htwo : c_s / (128 * C_bl * (q : ℝ) ^ ε * (Real.log Q) ^ 2) =
                        2 * (c_s / (256 * C_bl * (q : ℝ) ^ ε * (Real.log Q) ^ 2)) := by ring
                    linarith only [hpos_half, htwo]
            linarith only [hs_re, hgap_ge, heta_lt]
      · -- Case 2: Squared tuple is NON-PRINCIPAL, so L₂ is holomorphic on Re s > 3/4!
        set δ : ℝ := R / (120 * Real.log M)
        have hδ_pos : 0 < δ := by positivity
        have hδ_lo : R / (300 * Real.log M) ≤ δ := by
          dsimp [δ]; exact div_le_div_of_nonneg_left hR.le (by positivity) (by linarith only [hlogM_ge1])
        have hδ_hi : δ ≤ 1 / 16 := by
          dsimp [δ, R]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hlogM_ge1]
        set s₀ : ℂ := ((1 + δ : ℝ) : ℂ)
        have hs0_re : s₀.re = 1 + δ := Complex.ofReal_re (1 + δ)
        have hs1_re : (s₀ + (t : ℂ) * Complex.I).re = 1 + δ := by
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, hs0_re]
        have hs0_form : s₀ = ((1 + δ : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I := by
          simp only [s₀, Complex.ofReal_zero, zero_mul, add_zero]
        have hs2_form : s₀ + (2 * t : ℂ) * Complex.I = ((1 + δ : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I := by
          simp only [s₀, Complex.ofReal_mul, Complex.ofReal_ofNat]
        have hs2_re : (s₀ + (2 * t : ℂ) * Complex.I).re = 1 + δ := by
          rw [hs2_form]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
        have hs0_gt : 1 < s₀.re := by linarith only [hs0_re, hδ_pos]
        have hs1_gt : 1 < (s₀ + (t : ℂ) * Complex.I).re := by linarith only [hs1_re, hδ_pos]
        have hs2_gt : 1 < (s₀ + (2 * t : ℂ) * Complex.I).re := by linarith only [hs2_re, hδ_pos]
        have hβ_lo2 : 1 - R / (600 * Real.log M) ≤ β := by
          have hle : R / (1500 * Real.log M) ≤ R / (600 * Real.log M) :=
            div_le_div_of_nonneg_left hR.le (by positivity) (by linarith only [hlogM_ge1])
          linarith only [hβ_lo, hle]
        have hL2_diff := hecke_LFunction_differentiableOn q (χ ^ 2)
          (hecke_sqM χ m k2) (hecke_sqK1 χ k1 k2) (hecke_sqK2 k2) hsq_princ
        have hL2_z : ∀ w : ℂ, hecke_LFunction q (χ ^ 2) (hecke_sqM χ m k2) (hecke_sqK1 χ k1 k2)
            (hecke_sqK2 k2) w = 0 → w.re ≤ 1 := fun w hw => by
          by_contra hgt; push Not at hgt
          exact zf_LFunction_ne_zero_of_re_gt_one q (χ ^ 2) _ _ _ hgt hw
        have hparam2 : 1 + |(hecke_sqM χ m k2 : ℝ)| + |(hecke_sqK1 χ k1 k2 : ℝ)| +
            |(hecke_sqK2 k2 : ℝ)| ≤ 5 * Q := by
          have hm2 : |(hecke_sqM χ m k2 : ℝ)| ≤ 2 * |(m : ℝ)| + 1 := by exact_mod_cast hecke_abs_sqM_le χ m k2
          have hk12 : |(hecke_sqK1 χ k1 k2 : ℝ)| ≤ 2 * |(k1 : ℝ)| + 2 := by exact_mod_cast hecke_abs_sqK1_le χ k1 k2
          have hk22 : |(hecke_sqK2 k2 : ℝ)| = 2 * |(k2 : ℝ)| := by exact_mod_cast hecke_abs_sqK2_eq k2
          linarith only [hm2, hk12, hk22, hparam_le_Q, hT, hQ4]
        have h341 := hecke_three_four_one q χ m k1 k2 (σ := 1 + δ) (by linarith only [hδ_pos]) t
        rw [← hs2_form] at h341
        have h341' : 0 ≤ 3 * (-(deriv (hecke_LFunction q 1 0 0 0) s₀ / hecke_LFunction q 1 0 0 0 s₀).re) +
            4 * (-(deriv (hecke_LFunction q χ m k1 k2) (s₀ + (t : ℂ) * Complex.I) /
              hecke_LFunction q χ m k1 k2 (s₀ + (t : ℂ) * Complex.I)).re) +
            (-(deriv (hecke_LFunction q (χ ^ 2) (hecke_sqM χ m k2) (hecke_sqK1 χ k1 k2) (hecke_sqK2 k2))
                (s₀ + (2 * t : ℂ) * Complex.I) /
              hecke_LFunction q (χ ^ 2) (hecke_sqM χ m k2) (hecke_sqK1 χ k1 k2) (hecke_sqK2 k2)
                (s₀ + (2 * t : ℂ) * Complex.I)).re) := by
          rw [zf_deriv_LFunction_eq_LSeries q 1 0 0 0 hs0_gt, hecke_LFunction_eq_LSeries q 1 0 0 0 hs0_gt,
            zf_deriv_LFunction_eq_LSeries q χ m k1 k2 hs1_gt, hecke_LFunction_eq_LSeries q χ m k1 k2 hs1_gt,
            zf_deriv_LFunction_eq_LSeries q (χ ^ 2) _ _ _ hs2_gt, hecke_LFunction_eq_LSeries q (χ ^ 2) _ _ _ hs2_gt]
          simpa only [Complex.neg_re] using h341
        have hre_R : 3 / 4 < (1 + δ) - R := by dsimp [R]; linarith only [hδ_pos]
        have h0_le : |(0 : ℝ)| ≤ 2 * (T + 1) := by rw [abs_zero]; linarith only [hT]
        have ht_le : |t| ≤ 2 * (T + 1) := by linarith only [hs_im, hT]
        have h2t_le : |(2 * t : ℝ)| ≤ 2 * (T + 1) := by rw [abs_mul, abs_of_pos two_pos]; linarith only [hs_im]
        refine zf_zero_free_341_no_pole (s₀ := s₀) hR hM_exp hβ_lo2 hs1 rfl
          (zf_diffContOnCl_of_ball_re_gt hF0_diff (by rw [hs0_re]; exact hre_R))
          (zf_LFunction_mul_sub_one_eventuallyEq q hs0_gt)
          (hL0_diff_at s₀ hs0_gt) (zf_LFunction_ne_zero_of_re_gt_one q 1 0 0 0 hs0_gt)
          (fun z hz => by rw [hs0_form] at hz ⊢; exact hbound_F q hq_le_Q hδ_lo hδ_hi h0_le z hz)
          (fun w _ hw => hF0_z w hw)
          (zf_diffContOnCl_of_ball_re_gt hL1_diff (by rw [hs1_re]; exact hre_R))
          (zf_LFunction_ne_zero_of_re_gt_one q χ m k1 k2 hs1_gt)
          (fun z hz => hbound_L χ m k1 k2 hne hparam1 hδ_lo hδ_hi ht_le z hz)
          (fun w _ hw => hL1_z w hw)
          (zf_diffContOnCl_of_ball_re_gt hL2_diff (by rw [hs2_re]; exact hre_R))
          (zf_LFunction_ne_zero_of_re_gt_one q (χ ^ 2) _ _ _ hs2_gt)
          (fun z hz => by
            rw [hs2_form] at hz ⊢
            exact hbound_L (χ ^ 2) (hecke_sqM χ m k2) (hecke_sqK1 χ k1 k2) (hecke_sqK2 k2)
              hsq_princ hparam2 hδ_lo hδ_hi h2t_le z hz)
          (fun w _ hw => hL2_z w hw)
          h341'

/-! ### Section 3: Main Theorem `hecke_logDeriv_strip_of_siegel` -/

/-- Helper: if `f` is `DifferentiableOn` an open set `U` and nonvanishing on `S ⊆ U`, then
`s ↦ -(deriv f s / f s)` is `DifferentiableOn` `S`. -/
private lemma zf_neg_logDeriv_differentiableOn {f : ℂ → ℂ} {U S : Set ℂ}
    (hU : IsOpen U) (hSU : S ⊆ U) (hf : DifferentiableOn ℂ f U) (hnz : ∀ s ∈ S, f s ≠ 0) :
    DifferentiableOn ℂ (fun s => -(deriv f s / f s)) S := by
  have han : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  have hderiv : DifferentiableOn ℂ (deriv f) U := (han.deriv).differentiableOn
  exact ((hderiv.mono hSU).div (hf.mono hSU) hnz).neg

set_option maxHeartbeats 800000 in
/-- **Main Target Theorem**: Siegel's lower bound at `s = 1` for real quadratic unit-trivial
characters implies uniform logarithmic-derivative analyticity and `O(q^ε (log Q)^3)` bounds
on `[1 - η, 2] × [-T, T]` for every 3-parameter Hecke L-function in `Cyc5`. -/
theorem hecke_logDeriv_strip_of_siegel (hSiegel : SiegelLowerProp) :
    HeckeLogDerivStripProp := by
  intro ε hε
  obtain ⟨c_zf, hc_zf_pos, hc_zf_le16, hzf⟩ := zf_zero_free_region hSiegel hε
  obtain ⟨c_lo, hc_lo, hL_lo⟩ := zf_LFunction_lower_gt_one
  obtain ⟨C_vm, hC_vm, hvm⟩ := zf_logderiv_bound_gt_one
  obtain ⟨C_L, hC_L, hL_up⟩ := hecke_LFunction_bound
  obtain ⟨C_F, hC_F, hF_up⟩ := zf_LFunction_mul_sub_one_bound
  let c_eta : ℝ := c_zf / 4
  have hc_eta_pos : 0 < c_eta := by dsimp [c_eta]; positivity
  have hc_eta_le : c_eta ≤ 1 / 64 := by dsimp [c_eta]; linarith
  -- Choose C_B explicitly (with D = 3)
  let A_strip : ℝ := max (25 * C_F / (4 * c_lo * c_eta ^ 2)) (36 * C_L / (2 * c_lo * c_eta))
  have hA_strip_pos : 0 < A_strip := by
    have : 0 < 25 * C_F / (4 * c_lo * c_eta ^ 2) := by positivity
    exact lt_of_lt_of_le this (le_max_left _ _)
  let K_strip : ℝ := max 0 (Real.log A_strip) + 10 + 2 * ε
  have hK_strip_pos : 0 < K_strip := by dsimp [K_strip]; linarith [le_max_left (0 : ℝ) (Real.log A_strip)]
  let C_B : ℝ := 32 * K_strip / c_eta + (C_vm + 1) / (2 * c_eta) + 8
  have hC_B_pos : 0 < C_B := by dsimp [C_B]; positivity
  refine ⟨c_eta, C_B, hc_eta_pos, hC_B_pos, 3, fun q _ χ m k1 k2 T hT => ?_⟩
  dsimp only
  set Q : ℝ := max 4 ((q : ℝ) * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T))
  set eta : ℝ := min (1 / 16 : ℝ) (c_eta / ((q : ℝ) ^ ε * (Real.log Q) ^ 2))
  set eta_zf : ℝ := c_zf / ((q : ℝ) ^ ε * (Real.log Q) ^ 2)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq_eps : (1 : ℝ) ≤ (q : ℝ) ^ ε := Real.one_le_rpow hq1 hε.le
  have hQ4 : (4 : ℝ) ≤ Q := le_max_left _ _
  have hQ1 : (1 : ℝ) ≤ Q := by linarith
  have hQ_pos : (0 : ℝ) < Q := by linarith
  have hq_le_Q : (q : ℝ) ≤ Q := by
    have h1 : (q : ℝ) * 1 ≤ (q : ℝ) * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T) :=
      mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (m : ℝ), abs_nonneg (k1 : ℝ), abs_nonneg (k2 : ℝ)])
        (by linarith)
    linarith [le_max_right (4 : ℝ) ((q : ℝ) * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T))]
  have hparam_le_Q : 1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T ≤ Q := by
    have h1 : 1 * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T) ≤
        (q : ℝ) * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T) :=
      mul_le_mul_of_nonneg_right hq1 (by linarith [abs_nonneg (m : ℝ), abs_nonneg (k1 : ℝ), abs_nonneg (k2 : ℝ)])
    linarith [le_max_right (4 : ℝ) ((q : ℝ) * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T))]
  have hlogQ_ge1 : (1 : ℝ) ≤ Real.log Q := by
    have he4 : Real.exp 1 ≤ Q := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log Q := Real.log_le_log (Real.exp_pos 1) he4
  have hden_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ ε * (Real.log Q) ^ 2 := by nlinarith
  have heta_eq : eta = c_eta / ((q : ℝ) ^ ε * (Real.log Q) ^ 2) := by
    dsimp only [eta]
    apply min_eq_right
    calc c_eta / ((q : ℝ) ^ ε * (Real.log Q) ^ 2) ≤ c_eta / 1 :=
          div_le_div_of_nonneg_left hc_eta_pos.le zero_lt_one hden_ge1
      _ = c_eta := div_one _
      _ ≤ 1 / 16 := by linarith
  have heta_pos : 0 < eta := by rw [heta_eq]; positivity
  have heta_le64 : eta ≤ 1 / 64 := by
    rw [heta_eq]
    calc c_eta / ((q : ℝ) ^ ε * (Real.log Q) ^ 2) ≤ c_eta / 1 :=
          div_le_div_of_nonneg_left hc_eta_pos.le zero_lt_one hden_ge1
      _ = c_eta := div_one _
      _ ≤ 1 / 64 := hc_eta_le
  have h4eta : 4 * eta = eta_zf := by
    rw [heta_eq]; dsimp only [eta_zf, c_eta]; ring
  have hinv_eta : 1 / eta = (q : ℝ) ^ ε * (Real.log Q) ^ 2 / c_eta := by
    rw [heta_eq, one_div_div]
  have hlog_logQ : Real.log (Real.log Q) ≤ Real.log Q := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log Q)]
  have hlogq_le : Real.log (q : ℝ) ≤ Real.log Q :=
    Real.log_le_log (by linarith) hq_le_Q
  let S : Set ℂ := {s : ℂ | 1 - eta ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ T}
  let U : Set ℂ := {z : ℂ | 3 / 4 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hSU : S ⊆ U := fun s hs => by dsimp [U]; linarith [hs.1]
  -- Helper: any z ∈ ball ((1 + 2*eta) + t*I) (4*eta) with |t| ≤ T satisfies 1 - eta_zf ≤ z.re, 7/8 ≤ z.re, |z.im| ≤ T + 1, 1 + ‖z‖ ≤ 5 * Q
  have hball_in : ∀ {t : ℝ} {z : ℂ}, |t| ≤ T →
      z ∈ Metric.ball (((1 + 2 * eta : ℝ) : ℂ) + (t : ℂ) * Complex.I) (4 * eta) →
      1 - eta_zf ≤ z.re ∧ 7 / 8 ≤ z.re ∧ |z.im| ≤ T + 1 ∧ 1 + ‖z‖ ≤ 5 * Q := by
    intro t z ht hz
    have hd : ‖z - (((1 + 2 * eta : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ < 4 * eta := by
      simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    have hre_diff : |z.re - (1 + 2 * eta)| ≤ 4 * eta := by
      calc |z.re - (1 + 2 * eta)| = |(z - (((1 + 2 * eta : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re| := by simp
        _ ≤ ‖z - (((1 + 2 * eta : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
        _ ≤ 4 * eta := hd.le
    have him_diff : |z.im - t| ≤ 4 * eta := by
      calc |z.im - t| = |(z - (((1 + 2 * eta : ℝ) : ℂ) + (t : ℂ) * Complex.I)).im| := by simp
        _ ≤ ‖z - (((1 + 2 * eta : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
        _ ≤ 4 * eta := hd.le
    have hre1 : 1 - eta_zf ≤ z.re := by linarith [(abs_le.mp hre_diff).1, h4eta]
    have hre78 : 7 / 8 ≤ z.re := by linarith [(abs_le.mp hre_diff).1]
    have him1 : |z.im| ≤ T + 1 := by
      have := abs_le.mp him_diff
      have := abs_le.mp ht
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hzn : 1 + ‖z‖ ≤ 5 * Q := by
      have hc : ‖(((1 + 2 * eta : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 1 + 2 * eta + |t| := by
        calc ‖(((1 + 2 * eta : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
            ≤ ‖((1 + 2 * eta : ℝ) : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = 1 + 2 * eta + |t| := by
              rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul,
                Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      have hz_le : ‖z‖ ≤ 1 + 2 * eta + |t| + 4 * eta := by
        have := norm_sub_norm_le z (((1 + 2 * eta : ℝ) : ℂ) + (t : ℂ) * Complex.I)
        linarith
      linarith [abs_nonneg (m : ℝ), abs_nonneg (k1 : ℝ), abs_nonneg (k2 : ℝ)]
    exact ⟨hre1, hre78, him1, hzn⟩
  split_ifs with hprinc
  · -- PRINCIPAL BRANCH: χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0
    have hF1_nz : ∀ s : ℂ, 1 - eta_zf ≤ s.re → |s.im| ≤ T + 1 →
        hecke_LFunction_mul_sub_one 1 s ≠ 0 :=
      fun s hs1 hs2 => (hzf q χ m k1 k2 T hT s hs1 hs2).1 hprinc
    have hFq_nz : ∀ s ∈ S, hecke_LFunction_mul_sub_one q s ≠ 0 := by
      intro s hs
      have hre34 : 3 / 4 < s.re := hSU hs
      rw [zf_principal_factor_eq q hre34]
      refine mul_ne_zero (hF1_nz s (by linarith [hs.1, h4eta]) (by linarith [hs.2.2])) ?_
      exact (zf_euler_factor_prod_nonvanishing_and_logderiv q (by linarith [hs.1])).1
    refine ⟨zf_neg_logDeriv_differentiableOn hU_open hSU
      (hecke_LFunction_mul_sub_one_differentiableOn q) hFq_nz, ?_⟩
    intro s hs1 hs2 hs_im
    have hs_mem : s ∈ S := ⟨hs1, hs2, hs_im⟩
    have hre34 : 3 / 4 < s.re := hSU hs_mem
    have hre78 : 7 / 8 ≤ s.re := by linarith
    -- Split -G_q(s) = -G_1(s) - P'(s)/P(s)
    let P : ℂ → ℂ := fun z => ∏ p ∈ cPrimeDivisors (q : Cyc5), (1 - (cyc5Norm p : ℂ) ^ (-z))
    have hP_info := zf_euler_factor_prod_nonvanishing_and_logderiv q hre78
    have hF1_s_nz : hecke_LFunction_mul_sub_one 1 s ≠ 0 :=
      hF1_nz s (by linarith [h4eta]) (by linarith)
    have hP_diff : DifferentiableAt ℂ P s := by
      have hq_ne : (q : Cyc5) ≠ 0 := by
        intro h0
        have := congrArg Cyc5.c0 h0
        simp only [Cyc5.natCast_c0, Cyc5.zero_c0] at this
        exact NeZero.ne q (by exact_mod_cast this)
      have hfac : ∀ p ∈ cPrimeDivisors (q : Cyc5),
          DifferentiableAt ℂ (fun w : ℂ => 1 - (cyc5Norm p : ℂ) ^ (-w)) s := by
        intro p hp
        have hdiv := (mem_cPrimeDivisors hq_ne).mp hp
        have hp0 : (cyc5Norm p : ℂ) ≠ 0 := by exact_mod_cast (cyc5Norm_pos hdiv.1.1).ne'
        have hcp : HasDerivAt (fun w : ℂ => (cyc5Norm p : ℂ) ^ (-w))
            ((cyc5Norm p : ℂ) ^ (-s) * Complex.log (cyc5Norm p : ℂ) * (-1)) s :=
          (hasDerivAt_neg s).const_cpow (Or.inl hp0)
        exact ((hasDerivAt_const s (1 : ℂ)).sub hcp).differentiableAt
      dsimp only [P]
      revert hfac
      induction cPrimeDivisors (q : Cyc5) using Finset.induction_on with
      | empty => intro _; simp
      | @insert a S' ha ih =>
        intro hfac
        simp_rw [Finset.prod_insert ha]
        exact (hfac a (Finset.mem_insert_self a S')).mul
          (ih fun p hp => hfac p (Finset.mem_insert_of_mem hp))
    have hF1_diff_at : DifferentiableAt ℂ (hecke_LFunction_mul_sub_one 1) s :=
      (hecke_LFunction_mul_sub_one_differentiableOn 1).differentiableAt (hU_open.mem_nhds hre34)
    have hsplit : -(deriv (hecke_LFunction_mul_sub_one q) s / hecke_LFunction_mul_sub_one q s) =
        -(deriv (hecke_LFunction_mul_sub_one 1) s / hecke_LFunction_mul_sub_one 1 s) -
          deriv P s / P s := by
      have hev : hecke_LFunction_mul_sub_one q =ᶠ[nhds s] fun z => hecke_LFunction_mul_sub_one 1 z * P z :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hre34, fun z hz => zf_principal_factor_eq q hz⟩
      rw [hev.deriv_eq, zf_principal_factor_eq q hre34,
        (hF1_diff_at.hasDerivAt.fun_mul hP_diff.hasDerivAt).deriv]
      have hP_eq : (∏ p ∈ cPrimeDivisors (q : Cyc5), (1 - (cyc5Norm p : ℂ) ^ (-s))) = P s := rfl
      rw [hP_eq]
      have hPne : P s ≠ 0 := hP_info.1
      field_simp [hF1_s_nz, hPne]; ring
    rw [hsplit]
    -- Bound ‖-(deriv F_1 / F_1) s‖ ≤ (32 * K_strip / c_eta + (C_vm + 1) / (2 * c_eta)) * q^ε * (log Q)^3
    have hF1_bound : ‖-(deriv (hecke_LFunction_mul_sub_one 1) s / hecke_LFunction_mul_sub_one 1 s)‖ ≤
        (32 * K_strip / c_eta + (C_vm + 1) / (2 * c_eta)) * (q : ℝ) ^ ε * (Real.log Q) ^ 3 := by
      by_cases hre_small : s.re ≤ 1 + 2 * eta
      · rw [norm_neg]
        set s₀ : ℂ := ((1 + 2 * eta : ℝ) : ℂ) + (s.im : ℂ) * Complex.I
        let M_s : ℝ := max 1 (A_strip * Q ^ 2 * (q : ℝ) ^ (2 * ε) * (Real.log Q) ^ 4)
        have hMs1 : 1 ≤ M_s := le_max_left _ _
        have hMs_bound : ∀ z ∈ Metric.ball s₀ (2 * (2 * eta)),
            ‖hecke_LFunction_mul_sub_one 1 z‖ ≤ M_s * ‖hecke_LFunction_mul_sub_one 1 s₀‖ := by
          intro z hz
          have hz' : z ∈ Metric.ball (((1 + 2 * eta : ℝ) : ℂ) + (s.im : ℂ) * Complex.I) (4 * eta) := by
            convert hz using 2; ring
          obtain ⟨_, hre78z, _, hzn⟩ := hball_in hs_im hz'
          have hup : ‖hecke_LFunction_mul_sub_one 1 z‖ ≤ 25 * C_F * Q ^ 2 := by
            have h1 := hF_up 1 z hre78z
            simp only [Nat.cast_one, one_pow, mul_one] at h1
            have hz2 : (1 + ‖z‖) ^ 2 ≤ (5 * Q) ^ 2 := pow_le_pow_left₀ (by positivity) hzn 2
            calc ‖hecke_LFunction_mul_sub_one 1 z‖ ≤ C_F * (1 + ‖z‖) ^ 2 := h1
              _ ≤ C_F * (5 * Q) ^ 2 := mul_le_mul_of_nonneg_left hz2 hC_F.le
              _ = 25 * C_F * Q ^ 2 := by ring
          have hs0_re : s₀.re = 1 + 2 * eta := by simp [s₀]
          have hs0_ne1 : s₀ ≠ 1 := by intro h; rw [h, Complex.one_re] at hs0_re; linarith
          have hlo : c_lo * (2 * eta) ^ 2 ≤ ‖hecke_LFunction_mul_sub_one 1 s₀‖ := by
            have hloL := hL_lo 1 1 0 0 0 s₀ (by linarith) (by linarith)
            rw [hs0_re, show 1 + 2 * eta - 1 = 2 * eta by ring] at hloL
            have hsub_ge : 2 * eta ≤ ‖s₀ - 1‖ := by
              have : |s₀.re - 1| ≤ ‖s₀ - 1‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (s₀ - 1)
              rw [hs0_re, show 1 + 2 * eta - 1 = 2 * eta by ring, abs_of_pos (by linarith)] at this; exact this
            rw [← hecke_mul_sub_one_LFunction_eq 1 hs0_ne1, norm_mul]
            calc c_lo * (2 * eta) ^ 2 = (2 * eta) * (c_lo * (2 * eta)) := by ring
              _ ≤ ‖s₀ - 1‖ * ‖hecke_LFunction 1 1 0 0 0 s₀‖ :=
                  mul_le_mul hsub_ge hloL (by positivity) (norm_nonneg _)
          have hratio : 25 * C_F * Q ^ 2 ≤ M_s * (c_lo * (2 * eta) ^ 2) := by
            have hA1 : 25 * C_F / (4 * c_lo * c_eta ^ 2) ≤ A_strip := le_max_left _ _
            have hcalc : (25 * C_F / (4 * c_lo * c_eta ^ 2)) * Q ^ 2 * (q : ℝ) ^ (2 * ε) *
                (Real.log Q) ^ 4 * (c_lo * (2 * eta) ^ 2) = 25 * C_F * Q ^ 2 := by
              rw [heta_eq]
              have hqpow : ((q : ℝ) ^ ε) ^ 2 = (q : ℝ) ^ (2 * ε) := by
                rw [← Real.rpow_natCast ((q : ℝ) ^ ε) 2, ← Real.rpow_mul (by linarith)]; congr 1; ring
              have hne1 : c_lo ≠ 0 := hc_lo.ne'
              have hne2 : c_eta ≠ 0 := hc_eta_pos.ne'
              have hne3 : (q : ℝ) ^ ε ≠ 0 := by positivity
              have hne4 : Real.log Q ≠ 0 := by linarith
              rw [mul_pow, div_pow c_eta, mul_pow ((q : ℝ) ^ ε), hqpow]
              field_simp [hne1, hne2, hne3, hne4]
              ring
            have hle1 : (25 * C_F / (4 * c_lo * c_eta ^ 2)) * Q ^ 2 * (q : ℝ) ^ (2 * ε) * (Real.log Q) ^ 4 ≤ M_s := by
              refine le_trans ?_ (le_max_right _ _)
              gcongr
            calc 25 * C_F * Q ^ 2
                = (25 * C_F / (4 * c_lo * c_eta ^ 2)) * Q ^ 2 * (q : ℝ) ^ (2 * ε) *
                    (Real.log Q) ^ 4 * (c_lo * (2 * eta) ^ 2) := hcalc.symm
              _ ≤ M_s * (c_lo * (2 * eta) ^ 2) :=
                  mul_le_mul_of_nonneg_right hle1 (by positivity)
          exact hup.trans (hratio.trans (mul_le_mul_of_nonneg_left hlo (by linarith)))
        have hstrip := at_logderiv_bound_on_strip_point (f := hecke_LFunction_mul_sub_one 1)
          (δ := 2 * eta) (t := s.im) (σ := s.re) (M := M_s) (s₀ := s₀)
          (by linarith) hMs1 (by linarith) hre_small rfl
          ((hecke_LFunction_mul_sub_one_differentiableOn 1).mono fun z hz => by
            have hz' : z ∈ Metric.ball (((1 + 2 * eta : ℝ) : ℂ) + (s.im : ℂ) * Complex.I) (4 * eta) := by
              convert hz using 2; ring
            have h78 := (hball_in hs_im hz').2.1
            dsimp [U]; linarith)
          hMs_bound
          (fun z hz => by
            have hz' : z ∈ Metric.ball (((1 + 2 * eta : ℝ) : ℂ) + (s.im : ℂ) * Complex.I) (4 * eta) := by
              convert hz using 2; ring
            obtain ⟨h1, _, h3, _⟩ := hball_in hs_im hz'
            exact hF1_nz z h1 h3)
        rw [Complex.re_add_im s] at hstrip
        have hlogMs : Real.log M_s ≤ K_strip * Real.log Q := by
          dsimp only [M_s]
          rcases le_total 1 (A_strip * Q ^ 2 * (q : ℝ) ^ (2 * ε) * (Real.log Q) ^ 4) with hge | hle
          · rw [max_eq_right hge]
            have hpos1 : 0 < A_strip * Q ^ 2 := by positivity
            have hpos2 : 0 < (q : ℝ) ^ (2 * ε) := by positivity
            have hpos3 : 0 < (Real.log Q) ^ 4 := by positivity
            rw [Real.log_mul (mul_pos hpos1 hpos2).ne' hpos3.ne',
              Real.log_mul hpos1.ne' hpos2.ne',
              Real.log_mul hA_strip_pos.ne' (pow_pos hQ_pos 2).ne',
              Real.log_pow, Real.log_pow, Real.log_rpow (by linarith : 0 < (q : ℝ))]
            have hA_le : Real.log A_strip ≤ max 0 (Real.log A_strip) * Real.log Q :=
              (le_max_right 0 _).trans (le_mul_of_one_le_right (le_max_left 0 _) hlogQ_ge1)
            push_cast
            dsimp [K_strip]
            nlinarith [hlog_logQ, hlogq_le, hε]
          · rw [max_eq_left hle, Real.log_one]; positivity
        calc ‖deriv (hecke_LFunction_mul_sub_one 1) s / hecke_LFunction_mul_sub_one 1 s‖
            ≤ 64 * Real.log M_s / (2 * eta) := hstrip
          _ = 32 * Real.log M_s * (1 / eta) := by ring
          _ ≤ 32 * (K_strip * Real.log Q) * ((q : ℝ) ^ ε * (Real.log Q) ^ 2 / c_eta) := by
              rw [hinv_eta]; gcongr
          _ = (32 * K_strip / c_eta) * (q : ℝ) ^ ε * (Real.log Q) ^ 3 := by ring
          _ ≤ (32 * K_strip / c_eta + (C_vm + 1) / (2 * c_eta)) * (q : ℝ) ^ ε * (Real.log Q) ^ 3 := by
              have : 0 ≤ (C_vm + 1) / (2 * c_eta) * (q : ℝ) ^ ε * (Real.log Q) ^ 3 := by positivity
              linarith
      · -- s.re > 1 + 2 * eta: use Euler-product bound directly!
        push Not at hre_small
        have hs_gt1 : 1 < s.re := by linarith
        have hs_ne1 : s ≠ 1 := by intro h; rw [h, Complex.one_re] at hs_gt1; linarith
        have hL1_at : DifferentiableAt ℂ (hecke_LFunction 1 1 0 0 0) s := by
          have hev : hecke_LFunction 1 1 0 0 0 =ᶠ[nhds s] hecke_LSeries 1 1 0 0 0 :=
            Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨{w : ℂ | 1 < w.re}, (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs_gt1,
                fun _ hw => hecke_LFunction_eq_LSeries 1 1 0 0 0 hw⟩
          exact ((hecke_LSeries_hasDerivAt 1 1 0 0 0 hs_gt1).differentiableAt).congr_of_eventuallyEq hev
        have hrel : -(deriv (hecke_LFunction_mul_sub_one 1) s / hecke_LFunction_mul_sub_one 1 s) =
            -(deriv (hecke_LFunction 1 1 0 0 0) s / hecke_LFunction 1 1 0 0 0 s) - 1 / (s - 1) := by
          have hev := zf_LFunction_mul_sub_one_eventuallyEq 1 hs_gt1
          rw [hev.deriv_eq, ← hecke_mul_sub_one_LFunction_eq 1 hs_ne1]
          have hder : HasDerivAt (fun z => (z - 1) * hecke_LFunction 1 1 0 0 0 z)
              (1 * hecke_LFunction 1 1 0 0 0 s + (s - 1) * deriv (hecke_LFunction 1 1 0 0 0) s) s :=
            ((hasDerivAt_id s).sub_const 1).mul hL1_at.hasDerivAt
          rw [hder.deriv]
          have hne1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
          have hLne : hecke_LFunction 1 1 0 0 0 s ≠ 0 := zf_LFunction_ne_zero_of_re_gt_one 1 1 0 0 0 hs_gt1
          field_simp [hne1, hLne]; ring
        rw [hrel]
        have h1 := hvm 1 1 0 0 0 s hs_gt1 hs2
        have h2 : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 / (s.re - 1) := by
          rw [norm_div, norm_one]
          have hge : s.re - 1 ≤ ‖s - 1‖ := by
            have := Complex.abs_re_le_norm (s - 1)
            rw [Complex.sub_re, Complex.one_re, abs_of_pos (by linarith)] at this; exact this
          exact div_le_div_of_nonneg_left zero_le_one (by linarith) hge
        have h3 : 1 / (s.re - 1) ≤ 1 / (2 * eta) :=
          div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
        have hlog23 : (Real.log Q) ^ 2 ≤ (Real.log Q) ^ 3 := by nlinarith
        calc ‖-(deriv (hecke_LFunction 1 1 0 0 0) s / hecke_LFunction 1 1 0 0 0 s) - 1 / (s - 1)‖
            ≤ ‖-(deriv (hecke_LFunction 1 1 0 0 0) s / hecke_LFunction 1 1 0 0 0 s)‖ + ‖(1 : ℂ) / (s - 1)‖ :=
              norm_sub_le _ _
          _ ≤ (C_vm + 1) * (1 / (s.re - 1)) := by
              have h1' : ‖-(deriv (hecke_LFunction 1 1 0 0 0) s / hecke_LFunction 1 1 0 0 0 s)‖ ≤ C_vm * (1 / (s.re - 1)) := by
                rwa [mul_one_div]
              linarith only [h1', h2]
          _ ≤ (C_vm + 1) * (1 / (2 * eta)) := mul_le_mul_of_nonneg_left h3 (by linarith only [hC_vm])
          _ = ((C_vm + 1) / (2 * c_eta)) * (q : ℝ) ^ ε * (Real.log Q) ^ 2 := by
              rw [show 1 / (2 * eta) = (1 / 2) * (1 / eta) by ring, hinv_eta]; ring
          _ ≤ ((C_vm + 1) / (2 * c_eta)) * (q : ℝ) ^ ε * (Real.log Q) ^ 3 := by gcongr
          _ ≤ (32 * K_strip / c_eta + (C_vm + 1) / (2 * c_eta)) * (q : ℝ) ^ ε * (Real.log Q) ^ 3 := by
              have hpos : 0 ≤ (32 * K_strip / c_eta) * (q : ℝ) ^ ε * (Real.log Q) ^ 3 := by positivity
              have hdist : (32 * K_strip / c_eta + (C_vm + 1) / (2 * c_eta)) * (q : ℝ) ^ ε * (Real.log Q) ^ 3 =
                  (32 * K_strip / c_eta) * (q : ℝ) ^ ε * (Real.log Q) ^ 3 +
                    ((C_vm + 1) / (2 * c_eta)) * (q : ℝ) ^ ε * (Real.log Q) ^ 3 := by ring
              linarith only [hpos, hdist]
    have hP_le : ‖deriv P s / P s‖ ≤ 8 * (q : ℝ) ^ ε * (Real.log Q) ^ 3 := by
      have hlog13 : Real.log Q ≤ (Real.log Q) ^ 3 := by nlinarith
      calc ‖deriv P s / P s‖ ≤ 8 * Real.log (q : ℝ) := hP_info.2
        _ ≤ 8 * Real.log Q := by linarith
        _ ≤ 8 * ((q : ℝ) ^ ε * (Real.log Q) ^ 3) := by nlinarith
        _ = 8 * (q : ℝ) ^ ε * (Real.log Q) ^ 3 := by ring
    calc ‖-(deriv (hecke_LFunction_mul_sub_one 1) s / hecke_LFunction_mul_sub_one 1 s) - deriv P s / P s‖
        ≤ ‖-(deriv (hecke_LFunction_mul_sub_one 1) s / hecke_LFunction_mul_sub_one 1 s)‖ + ‖deriv P s / P s‖ :=
          norm_sub_le _ _
      _ ≤ (32 * K_strip / c_eta + (C_vm + 1) / (2 * c_eta)) * (q : ℝ) ^ ε * (Real.log Q) ^ 3 +
            8 * (q : ℝ) ^ ε * (Real.log Q) ^ 3 := by linarith
      _ = C_B * (q : ℝ) ^ ε * (Real.log Q) ^ 3 := by dsimp [C_B]; ring
  · -- NON-PRINCIPAL BRANCH: ¬(χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0)
    have hL_nz : ∀ s : ℂ, 1 - eta_zf ≤ s.re → |s.im| ≤ T + 1 →
        hecke_LFunction q χ m k1 k2 s ≠ 0 :=
      fun s hs1 hs2 => (hzf q χ m k1 k2 T hT s hs1 hs2).2 hprinc
    refine ⟨zf_neg_logDeriv_differentiableOn hU_open hSU
      (hecke_LFunction_differentiableOn q χ m k1 k2 hprinc)
      (fun s hs => hL_nz s (by linarith [hs.1, h4eta]) (by linarith [hs.2.2])), ?_⟩
    intro s hs1 hs2 hs_im
    by_cases hre_small : s.re ≤ 1 + 2 * eta
    · rw [norm_neg]
      set s₀ : ℂ := ((1 + 2 * eta : ℝ) : ℂ) + (s.im : ℂ) * Complex.I
      let M_s : ℝ := max 1 (A_strip * Q ^ 6 * (q : ℝ) ^ ε * (Real.log Q) ^ 2)
      have hMs1 : 1 ≤ M_s := le_max_left _ _
      have hMs_bound : ∀ z ∈ Metric.ball s₀ (2 * (2 * eta)),
          ‖hecke_LFunction q χ m k1 k2 z‖ ≤ M_s * ‖hecke_LFunction q χ m k1 k2 s₀‖ := by
        intro z hz
        have hz' : z ∈ Metric.ball (((1 + 2 * eta : ℝ) : ℂ) + (s.im : ℂ) * Complex.I) (4 * eta) := by
          convert hz using 2; ring
        obtain ⟨_, hre78z, _, hzn⟩ := hball_in hs_im hz'
        have hup : ‖hecke_LFunction q χ m k1 k2 z‖ ≤ 36 * C_L * Q ^ 6 := by
          have h1 := hL_up q χ m k1 k2 z hprinc hre78z
          have hq4 : (q : ℝ) ^ 4 ≤ Q ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le_Q 4
          have hP : 1 + ‖z‖ + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| ≤ 6 * Q := by linarith
          have hP2 : (1 + ‖z‖ + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|) ^ 2 ≤ (6 * Q) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hP 2
          calc ‖hecke_LFunction q χ m k1 k2 z‖
              ≤ C_L * (q : ℝ) ^ 4 * (1 + ‖z‖ + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|) ^ 2 := h1
            _ ≤ C_L * Q ^ 4 * (6 * Q) ^ 2 := by gcongr
            _ = 36 * C_L * Q ^ 6 := by ring
        have hs0_re : s₀.re = 1 + 2 * eta := by simp [s₀]
        have hlo : c_lo * (2 * eta) ≤ ‖hecke_LFunction q χ m k1 k2 s₀‖ := by
          have := hL_lo q χ m k1 k2 s₀ (by linarith) (by linarith)
          rwa [hs0_re, show 1 + 2 * eta - 1 = 2 * eta by ring] at this
        have hratio : 36 * C_L * Q ^ 6 ≤ M_s * (c_lo * (2 * eta)) := by
          have hA2 : 36 * C_L / (2 * c_lo * c_eta) ≤ A_strip := le_max_right _ _
          have hcalc : (36 * C_L / (2 * c_lo * c_eta)) * Q ^ 6 * (q : ℝ) ^ ε *
              (Real.log Q) ^ 2 * (c_lo * (2 * eta)) = 36 * C_L * Q ^ 6 := by
            rw [heta_eq]
            have hne1 : c_lo ≠ 0 := hc_lo.ne'
            have hne2 : c_eta ≠ 0 := hc_eta_pos.ne'
            have hne3 : (q : ℝ) ^ ε ≠ 0 := by positivity
            have hne4 : Real.log Q ≠ 0 := by linarith
            field_simp [hne1, hne2, hne3, hne4]
          have hle1 : (36 * C_L / (2 * c_lo * c_eta)) * Q ^ 6 * (q : ℝ) ^ ε * (Real.log Q) ^ 2 ≤ M_s := by
            refine le_trans ?_ (le_max_right _ _)
            gcongr
          calc 36 * C_L * Q ^ 6
              = (36 * C_L / (2 * c_lo * c_eta)) * Q ^ 6 * (q : ℝ) ^ ε *
                  (Real.log Q) ^ 2 * (c_lo * (2 * eta)) := hcalc.symm
            _ ≤ M_s * (c_lo * (2 * eta)) := mul_le_mul_of_nonneg_right hle1 (by positivity)
        exact hup.trans (hratio.trans (mul_le_mul_of_nonneg_left hlo (by linarith)))
      have hstrip := at_logderiv_bound_on_strip_point (f := hecke_LFunction q χ m k1 k2)
        (δ := 2 * eta) (t := s.im) (σ := s.re) (M := M_s) (s₀ := s₀)
        (by linarith) hMs1 (by linarith) hre_small rfl
        ((hecke_LFunction_differentiableOn q χ m k1 k2 hprinc).mono fun z hz => by
          have hz' : z ∈ Metric.ball (((1 + 2 * eta : ℝ) : ℂ) + (s.im : ℂ) * Complex.I) (4 * eta) := by
            convert hz using 2; ring
          have h78 := (hball_in hs_im hz').2.1
          dsimp [U]; linarith)
        hMs_bound
        (fun z hz => by
          have hz' : z ∈ Metric.ball (((1 + 2 * eta : ℝ) : ℂ) + (s.im : ℂ) * Complex.I) (4 * eta) := by
            convert hz using 2; ring
          obtain ⟨h1, _, h3, _⟩ := hball_in hs_im hz'
          exact hL_nz z h1 h3)
      rw [Complex.re_add_im s] at hstrip
      have hlogMs : Real.log M_s ≤ K_strip * Real.log Q := by
        dsimp only [M_s]
        rcases le_total 1 (A_strip * Q ^ 6 * (q : ℝ) ^ ε * (Real.log Q) ^ 2) with hge | hle
        · rw [max_eq_right hge]
          have hpos1 : 0 < A_strip * Q ^ 6 := by positivity
          have hpos2 : 0 < (q : ℝ) ^ ε := by positivity
          have hpos3 : 0 < (Real.log Q) ^ 2 := by positivity
          rw [Real.log_mul (mul_pos hpos1 hpos2).ne' hpos3.ne',
            Real.log_mul hpos1.ne' hpos2.ne',
            Real.log_mul hA_strip_pos.ne' (pow_pos hQ_pos 6).ne',
            Real.log_pow, Real.log_pow, Real.log_rpow (by linarith : 0 < (q : ℝ))]
          have hA_le : Real.log A_strip ≤ max 0 (Real.log A_strip) * Real.log Q :=
            (le_max_right 0 _).trans (le_mul_of_one_le_right (le_max_left 0 _) hlogQ_ge1)
          push_cast
          dsimp [K_strip]
          nlinarith [hlog_logQ, hlogq_le, hε]
        · rw [max_eq_left hle, Real.log_one]; positivity
      calc ‖deriv (hecke_LFunction q χ m k1 k2) s / hecke_LFunction q χ m k1 k2 s‖
          ≤ 64 * Real.log M_s / (2 * eta) := hstrip
        _ = 32 * Real.log M_s * (1 / eta) := by ring
        _ ≤ 32 * (K_strip * Real.log Q) * ((q : ℝ) ^ ε * (Real.log Q) ^ 2 / c_eta) := by
            rw [hinv_eta]; gcongr
        _ = (32 * K_strip / c_eta) * (q : ℝ) ^ ε * (Real.log Q) ^ 3 := by ring
        _ ≤ C_B * (q : ℝ) ^ ε * (Real.log Q) ^ 3 := by
            dsimp [C_B]
            have : 0 ≤ ((C_vm + 1) / (2 * c_eta) + 8) * (q : ℝ) ^ ε * (Real.log Q) ^ 3 := by positivity
            linarith
    · -- s.re > 1 + 2 * eta: use Euler-product bound directly!
      push Not at hre_small
      have hs_gt1 : 1 < s.re := by linarith
      have h1 := hvm q χ m k1 k2 s hs_gt1 hs2
      have h3 : 1 / (s.re - 1) ≤ 1 / (2 * eta) :=
        div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
      have hlog23 : (Real.log Q) ^ 2 ≤ (Real.log Q) ^ 3 := by nlinarith
      calc ‖-(deriv (hecke_LFunction q χ m k1 k2) s / hecke_LFunction q χ m k1 k2 s)‖
          ≤ C_vm / (s.re - 1) := h1
        _ = C_vm * (1 / (s.re - 1)) := by ring
        _ ≤ (C_vm + 1) * (1 / (2 * eta)) := by
            have := mul_le_mul_of_nonneg_left h3 hC_vm.le
            have : 0 ≤ 1 / (2 * eta) := by positivity
            linarith
        _ = ((C_vm + 1) / (2 * c_eta)) * (q : ℝ) ^ ε * (Real.log Q) ^ 2 := by
            rw [show 1 / (2 * eta) = (1 / 2) * (1 / eta) by ring, hinv_eta]; ring
        _ ≤ ((C_vm + 1) / (2 * c_eta)) * (q : ℝ) ^ ε * (Real.log Q) ^ 3 := by gcongr
        _ ≤ C_B * (q : ℝ) ^ ε * (Real.log Q) ^ 3 := by
            dsimp [C_B]
            have : 0 ≤ (32 * K_strip / c_eta + 8) * (q : ℝ) ^ ε * (Real.log Q) ^ 3 := by positivity
            linarith

end Cyc5Mitsui
