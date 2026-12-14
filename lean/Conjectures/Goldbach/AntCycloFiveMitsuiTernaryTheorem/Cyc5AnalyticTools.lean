import Mathlib

/-!
# Complex Analysis Toolkit for Hecke L-Functions (`Cyc5AnalyticTools`)

Pure complex-analysis machinery (importing only `Mathlib`) for zero-free regions and
logarithmic-derivative upper bounds of Hecke L-functions:
1. Borel–Carathéodory inequality (`at_borel_caratheodory`, `at_borel_caratheodory_deriv_center`,
   `at_borel_caratheodory_deriv`) and holomorphic logarithm on balls (`at_exists_holomorphic_log`,
   `at_logderiv_center_le_of_nonzero`, `at_logderiv_le_of_nonzero`).
2. Blaschke single-zero division (`at_blaschke_div_one`) and Jensen-induction Landau–Blaschke
   logarithmic-derivative lower bounds (`at_landau_re_logderiv_ge`,
   `at_landau_re_logderiv_ge_one_zero`, `at_landau_re_logderiv_ge_two_zeros`, plus simple-pole
   wrappers `at_landau_re_logderiv_pole_ge`, `at_landau_re_logderiv_pole_ge_one_zero`).
3. Abstract 3-4-1 zero-free strip theorems (`at_zero_free_341_no_pole`,
   `at_zero_free_341_real_quad_nonreal`, `at_zero_free_real_quad_small_t`) and real-zero MVT gap
   from a lower bound at `s = 1` (`at_real_zero_gap_of_lower_bound`).
4. Strip logarithmic-derivative upper bounds (`at_logderiv_bound_in_strip`,
   `at_logderiv_bound_on_strip_point`, `at_logderiv_bound_on_strip_point_pole`).
-/

namespace Cyc5Mitsui

open Complex Real Metric Set

/-! ### Section 1: Borel–Carathéodory Inequality and Nonvanishing Log-Derivative Bounds -/

private lemma at_borel_caratheodory_pos {G : ℂ → ℂ} {s₀ : ℂ} {R r A' : ℝ}
    (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R) (hA' : 0 < A')
    (hG : DifferentiableOn ℂ G (Metric.ball s₀ R)) (hG0 : G s₀ = 0)
    (hRe : ∀ w ∈ Metric.ball s₀ R, (G w).re < A') :
    (∀ z ∈ Metric.closedBall s₀ r, ‖G z‖ ≤ 2 * r * A' / (R - r)) ∧
    ‖deriv G s₀‖ ≤ 2 * A' / R := by
  let φ : ℂ → ℂ := fun w => G w / ((2 * A' : ℂ) - G w)
  have hden_ne : ∀ w ∈ Metric.ball s₀ R, (2 * A' : ℂ) - G w ≠ 0 := by
    intro w hw h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
    linarith [hRe w hw]
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball s₀ R) :=
    hG.div ((differentiableOn_const (2 * A' : ℂ)).sub hG) hden_ne
  have hφ0 : φ s₀ = 0 := by simp [φ, hG0]
  have hφ_maps : Set.MapsTo φ (Metric.ball s₀ R) (Metric.closedBall (φ s₀) 1) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm, hφ0, sub_zero]
    have hne := hden_ne w hw
    rw [norm_div, div_le_one (norm_pos_iff.mpr hne)]
    have hsq : ‖G w‖ ^ 2 ≤ ‖(2 * A' : ℂ) - G w‖ ^ 2 := by
      have h1 : ‖G w‖ ^ 2 = (G w).re ^ 2 + (G w).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have h2 : ‖(2 * A' : ℂ) - G w‖ ^ 2 = (2 * A' - (G w).re) ^ 2 + (G w).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [h1, h2]
      have hlt := hRe w hw
      nlinarith
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _) hsq
  constructor
  · intro z hz
    have hz_ball : z ∈ Metric.ball s₀ R := Metric.closedBall_subset_ball hrR hz
    have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball hφ_diff hφ_maps hz_ball
    rw [dist_eq_norm, hφ0, sub_zero] at hsch
    have hdz : dist z s₀ ≤ r := Metric.mem_closedBall.mp hz
    have hφz : ‖φ z‖ ≤ r / R := by
      calc ‖φ z‖ ≤ 1 / R * dist z s₀ := hsch
        _ ≤ 1 / R * r := mul_le_mul_of_nonneg_left hdz (by positivity)
        _ = r / R := by ring
    have h1φ_lo : (R - r) / R ≤ ‖(1 : ℂ) + φ z‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-φ z)
      rw [sub_neg_eq_add, norm_one, norm_neg] at htri
      have : (R - r) / R = 1 - r / R := by field_simp
      linarith
    have h1φ_pos : 0 < ‖(1 : ℂ) + φ z‖ := lt_of_lt_of_le (div_pos (sub_pos.mpr hrR) hR) h1φ_lo
    have hGz_eq : G z = (2 * A' : ℂ) * φ z / (1 + φ z) := by
      have hne := hden_ne z hz_ball
      have h1ne : (1 : ℂ) + φ z ≠ 0 := norm_pos_iff.mp h1φ_pos
      have hadd : (1 : ℂ) + φ z = (2 * A' : ℂ) / ((2 * A' : ℂ) - G z) := by
        dsimp [φ]; field_simp; ring
      rw [hadd]
      dsimp [φ]
      have hA'ne : (A' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA'.ne'
      have h2A : (2 * A' : ℂ) ≠ 0 := by
        exact_mod_cast (show (2 * A' : ℝ) ≠ 0 by linarith)
      field_simp
    rw [hGz_eq, norm_div, norm_mul]
    have hnorm2A : ‖(2 * A' : ℂ)‖ = 2 * A' := by
      rw [show (2 * A' : ℂ) = ((2 * A' : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [hnorm2A]
    calc 2 * A' * ‖φ z‖ / ‖(1 : ℂ) + φ z‖
        ≤ 2 * A' * (r / R) / ((R - r) / R) := by
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hφz (by linarith))
            (div_pos (sub_pos.mpr hrR) hR) h1φ_lo
      _ = 2 * r * A' / (R - r) := by field_simp
  · have hsch_d := Complex.norm_deriv_le_div_of_mapsTo_ball hφ_diff hφ_maps hR
    have hG_at : DifferentiableAt ℂ G s₀ :=
      hG.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
    have hden_at : HasDerivAt (fun w => (2 * A' : ℂ) - G w) (-deriv G s₀) s₀ :=
      (hasDerivAt_const s₀ (2 * A' : ℂ)).sub hG_at.hasDerivAt |>.congr_deriv (by ring)
    have hφ_at : HasDerivAt φ (deriv G s₀ / (2 * A' : ℂ)) s₀ := by
      have hq := hG_at.hasDerivAt.div hden_at (hden_ne s₀ (Metric.mem_ball_self hR))
      refine hq.congr_deriv ?_
      have h2A : (2 * A' : ℂ) ≠ 0 := by exact_mod_cast (show (2 * A' : ℝ) ≠ 0 by linarith)
      rw [hG0, sub_zero, zero_mul, sub_zero, pow_two]
      field_simp
    rw [hφ_at.deriv, norm_div] at hsch_d
    have hnorm2A : ‖(2 * A' : ℂ)‖ = 2 * A' := by
      rw [show (2 * A' : ℂ) = ((2 * A' : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [hnorm2A, div_le_iff₀ (by linarith : 0 < 2 * A')] at hsch_d
    linarith [show 1 / R * (2 * A') = 2 * A' / R by ring]

/-- **Borel–Carathéodory Inequality**: if `G` is holomorphic on `ball s₀ R` with `G s₀ = 0`
and `Re(G w) ≤ A` on `ball s₀ R`, then `‖G z‖ ≤ 2 r A / (R - r)` on `closedBall s₀ r`. -/
theorem at_borel_caratheodory {G : ℂ → ℂ} {s₀ : ℂ} {R r A : ℝ}
    (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R) (hA : 0 ≤ A)
    (hG : DifferentiableOn ℂ G (Metric.ball s₀ R)) (hG0 : G s₀ = 0)
    (hRe : ∀ w ∈ Metric.ball s₀ R, (G w).re ≤ A)
    {z : ℂ} (hz : z ∈ Metric.closedBall s₀ r) :
    ‖G z‖ ≤ 2 * r * A / (R - r) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ : ℝ := ε * (R - r) / (2 * (r + 1))
  have hδ : 0 < δ := by positivity
  have hbound := (at_borel_caratheodory_pos hR hr0 hrR (by linarith : 0 < A + δ) hG hG0
    (fun w hw => lt_of_le_of_lt (hRe w hw) (by linarith))).1 z hz
  have hstep : 2 * r * δ / (R - r) ≤ ε := by
    have hRr : 0 < R - r := sub_pos.mpr hrR
    have h1 : 2 * r * δ / (R - r) = ε * (r / (r + 1)) := by dsimp [δ]; field_simp
    rw [h1]
    have hfrac : r / (r + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  calc ‖G z‖ ≤ 2 * r * (A + δ) / (R - r) := hbound
    _ = 2 * r * A / (R - r) + 2 * r * δ / (R - r) := by ring
    _ ≤ 2 * r * A / (R - r) + ε := by linarith

/-- **Borel–Carathéodory Center Derivative Bound**: under the same hypotheses,
`‖deriv G s₀‖ ≤ 2 A / R`. -/
theorem at_borel_caratheodory_deriv_center {G : ℂ → ℂ} {s₀ : ℂ} {R A : ℝ}
    (hR : 0 < R) (hA : 0 ≤ A)
    (hG : DifferentiableOn ℂ G (Metric.ball s₀ R)) (hG0 : G s₀ = 0)
    (hRe : ∀ w ∈ Metric.ball s₀ R, (G w).re ≤ A) :
    ‖deriv G s₀‖ ≤ 2 * A / R := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ : ℝ := ε * R / 2
  have hδ : 0 < δ := by positivity
  have hbound := (at_borel_caratheodory_pos hR le_rfl hR (by linarith : 0 < A + δ) hG hG0
    (fun w hw => lt_of_le_of_lt (hRe w hw) (by linarith))).2
  have hstep : 2 * (A + δ) / R = 2 * A / R + ε := by dsimp [δ]; field_simp
  linarith

/-- **Borel–Carathéodory Derivative Inequality**: for `z ∈ closedBall s₀ r` (`0 ≤ r < R`),
`‖deriv G z‖ ≤ 8 * R * A / (R - r)^2`. -/
theorem at_borel_caratheodory_deriv {G : ℂ → ℂ} {s₀ : ℂ} {R r A : ℝ}
    (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R) (hA : 0 ≤ A)
    (hG : DifferentiableOn ℂ G (Metric.ball s₀ R)) (hG0 : G s₀ = 0)
    (hRe : ∀ w ∈ Metric.ball s₀ R, (G w).re ≤ A)
    {z : ℂ} (hz : z ∈ Metric.closedBall s₀ r) :
    ‖deriv G z‖ ≤ 8 * R * A / (R - r) ^ 2 := by
  let ρ : ℝ := (R - r) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hsub : Metric.ball z ρ ⊆ Metric.ball s₀ R := by
    intro w hw
    rw [Metric.mem_ball] at hw ⊢
    have hdz : dist z s₀ ≤ r := Metric.mem_closedBall.mp hz
    calc dist w s₀ ≤ dist w z + dist z s₀ := dist_triangle w z s₀
      _ < ρ + r := by linarith
      _ < R := by dsimp [ρ]; linarith
  have hGz_norm : ‖G z‖ ≤ 2 * r * A / (R - r) :=
    at_borel_caratheodory hR hr0 hrR hA hG hG0 hRe hz
  have hRe_z : -(G z).re ≤ 2 * r * A / (R - r) := by
    calc -(G z).re ≤ |(G z).re| := neg_le_abs _
      _ ≤ ‖G z‖ := Complex.abs_re_le_norm (G z)
      _ ≤ 2 * r * A / (R - r) := hGz_norm
  let Gz : ℂ → ℂ := fun w => G w - G z
  have hGz_diff : DifferentiableOn ℂ Gz (Metric.ball z ρ) :=
    (hG.mono hsub).sub (differentiableOn_const (G z))
  have hGz_re : ∀ w ∈ Metric.ball z ρ, (Gz w).re ≤ (R + r) * A / (R - r) := by
    intro w hw
    have hwR := hsub hw
    have hRw := hRe w hwR
    have hEq : A + 2 * r * A / (R - r) = (R + r) * A / (R - r) := by
      have : R - r ≠ 0 := (sub_pos.mpr hrR).ne'
      field_simp; ring
    simp only [Gz, Complex.sub_re]
    linarith
  have hcenter := at_borel_caratheodory_deriv_center hρ (by positivity) hGz_diff (by simp [Gz]) hGz_re
  have hderiv_eq : deriv Gz z = deriv G z := by
    have hG_at : DifferentiableAt ℂ G z :=
      hG.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball hrR hz))
    exact (hG_at.hasDerivAt.sub_const (G z)).deriv
  rw [hderiv_eq] at hcenter
  calc ‖deriv G z‖ ≤ 2 * ((R + r) * A / (R - r)) / ρ := hcenter
    _ = 4 * (R + r) * A / (R - r) ^ 2 := by dsimp [ρ]; field_simp; ring
    _ ≤ 8 * R * A / (R - r) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        nlinarith

set_option maxHeartbeats 400000 in
/-- Existence of a holomorphic logarithm `G` on `ball s₀ r'` for any nonvanishing holomorphic
function `g` on `ball s₀ R` (`0 < r' < R`), via term-by-term integration of `cauchyPowerSeries`. -/
theorem at_exists_holomorphic_log {g : ℂ → ℂ} {s₀ : ℂ} {R r' : ℝ}
    (hr'0 : 0 < r') (hr'R : r' < R)
    (hg : DifferentiableOn ℂ g (Metric.ball s₀ R))
    (hne : ∀ z ∈ Metric.ball s₀ R, g z ≠ 0) :
    ∃ G : ℂ → ℂ, G s₀ = 0 ∧ DifferentiableOn ℂ G (Metric.ball s₀ r') ∧
      (∀ z ∈ Metric.ball s₀ r', deriv G z = deriv g z / g z) ∧
      (∀ z ∈ Metric.ball s₀ r', g s₀ * Complex.exp (G z) = g z) := by
  let R' : NNReal := ⟨(r' + R) / 2, by linarith⟩
  have hR'pos : (0 : NNReal) < R' := by exact_mod_cast (show (0 : ℝ) < (r' + R) / 2 by linarith)
  have hr'ltR' : r' < (R' : ℝ) := show r' < (r' + R) / 2 by linarith
  have hR'ltR : (R' : ℝ) < R := show (r' + R) / 2 < R by linarith
  let h : ℂ → ℂ := fun z => deriv g z / g z
  have hh_diff : DifferentiableOn ℂ h (Metric.ball s₀ R) :=
    (hg.deriv Metric.isOpen_ball).div hg hne
  have hh_dc : DiffContOnCl ℂ h (Metric.ball s₀ (R' : ℝ)) := by
    have hsub : Metric.closedBall s₀ (R' : ℝ) ⊆ Metric.ball s₀ R :=
      Metric.closedBall_subset_ball hR'ltR
    exact (hh_diff.mono (Metric.closure_ball_subset_closedBall.trans hsub)).diffContOnCl
  have hfps := hh_dc.hasFPowerSeriesOnBall hR'pos
  let p := cauchyPowerSeries h s₀ R'
  let c : ℕ → ℂ := fun n => p n (fun _ => 1)
  have hp_eval : ∀ (n : ℕ) (w : ℂ), p n (fun _ => w) = c n * w ^ n := by
    intro n w
    have hsmul : (fun _ : Fin n => w) = fun _ : Fin n => w • (1 : ℂ) := by
      ext _; simp
    rw [hsmul, (p n).map_smul_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, c, mul_comm]
  let G : ℂ → ℂ := fun z => ∑' n : ℕ, (c n / ((n + 1 : ℕ) : ℂ)) * (z - s₀) ^ (n + 1)
  let rNN : NNReal := ⟨r', hr'0.le⟩
  have hr_lt_rad : (rNN : ENNReal) < p.radius := by
    calc (rNN : ENNReal) < (R' : ENNReal) := ENNReal.coe_lt_coe.mpr (by exact_mod_cast hr'ltR')
      _ ≤ p.radius := hfps.r_le
  have hsum_u : Summable (fun n : ℕ => ‖p n‖ * (r' : ℝ) ^ n) := by
    have hcoe : (rNN : ℝ) = r' := rfl
    simpa only [hcoe] using p.summable_norm_mul_pow hr_lt_rad
  have hG_deriv : ∀ z ∈ Metric.ball s₀ r', HasDerivAt G (h z) z := by
    intro z hz
    have hterm_deriv : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball s₀ r' →
        HasDerivAt (fun w => (c n / ((n + 1 : ℕ) : ℂ)) * (w - s₀) ^ (n + 1))
          (c n * (y - s₀) ^ n) y := by
      intro n y _
      have hpow : HasDerivAt (fun w : ℂ => (w - s₀) ^ (n + 1))
          (((n + 1 : ℕ) : ℂ) * (y - s₀) ^ n) y := by
        have h1 : HasDerivAt (fun w : ℂ => (w - s₀) ^ (n + 1))
            (((n + 1 : ℕ) : ℂ) * (y - s₀) ^ n * 1) y :=
          ((hasDerivAt_id y).sub_const s₀).pow (n + 1)
        exact h1.congr_deriv (by ring)
      refine (hpow.const_mul (c n / ((n + 1 : ℕ) : ℂ))).congr_deriv ?_
      have hn0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp
    have hterm_bound : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball s₀ r' →
        ‖c n * (y - s₀) ^ n‖ ≤ ‖p n‖ * (r' : ℝ) ^ n := by
      intro n y hy
      rw [norm_mul, norm_pow]
      have hcn : ‖c n‖ ≤ ‖p n‖ := by
        simp [c]
      have hdy : ‖y - s₀‖ ≤ r' := by
        rw [Metric.mem_ball, dist_eq_norm] at hy; exact hy.le
      exact mul_le_mul hcn (pow_le_pow_left₀ (norm_nonneg _) hdy n) (by positivity) (norm_nonneg _)
    have hsum0 : Summable (fun n : ℕ => (c n / ((n + 1 : ℕ) : ℂ)) * (s₀ - s₀) ^ (n + 1)) := by
      simp only [sub_self, zero_pow (Nat.succ_ne_zero _), mul_zero]
      exact summable_zero
    have hder := hasDerivAt_tsum_of_isPreconnected hsum_u Metric.isOpen_ball
      (convex_ball s₀ r').isPreconnected hterm_deriv hterm_bound
      (Metric.mem_ball_self hr'0) hsum0 hz
    have htsum_eq : (∑' n : ℕ, c n * (z - s₀) ^ n) = h z := by
      have hz_R' : z ∈ Metric.eball s₀ (R' : ENNReal) := by
        rw [Metric.mem_eball, edist_dist]
        calc ENNReal.ofReal (dist z s₀) ≤ ENNReal.ofReal r' :=
              ENNReal.ofReal_le_ofReal (Metric.mem_ball.mp hz).le
          _ < (R' : ENNReal) := by
              rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hR'pos) |>.mpr hr'ltR'
      have hhs : HasSum (fun n => (p n) fun _ => z - s₀) (h z) := hfps.hasSum_sub hz_R'
      simp_rw [hp_eval] at hhs
      exact hhs.tsum_eq
    rwa [htsum_eq] at hder
  have hG0 : G s₀ = 0 := by
    simp [G, zero_pow (Nat.succ_ne_zero _)]
  have hG_diff : DifferentiableOn ℂ G (Metric.ball s₀ r') :=
    fun z hz => (hG_deriv z hz).differentiableAt.differentiableWithinAt
  have hexp_eq : ∀ z ∈ Metric.ball s₀ r', g s₀ * Complex.exp (G z) = g z := by
    let F : ℂ → ℂ := fun z => g z * Complex.exp (-G z)
    have hF_deriv : ∀ z ∈ Metric.ball s₀ r', HasDerivAt F 0 z := by
      intro z hz
      have hzR : z ∈ Metric.ball s₀ R := Metric.ball_subset_ball hr'R.le hz
      have hg_at : HasDerivAt g (deriv g z) z :=
        (hg.differentiableAt (Metric.isOpen_ball.mem_nhds hzR)).hasDerivAt
      have he_at : HasDerivAt (fun w => Complex.exp (-G w))
          (Complex.exp (-G z) * (-(h z))) z :=
        (hG_deriv z hz).neg.cexp
      refine (hg_at.mul he_at).congr_deriv ?_
      have hgz : g z ≠ 0 := hne z hzR
      dsimp [h]
      field_simp; ring
    have hF_diff : DifferentiableOn ℂ F (Metric.ball s₀ r') :=
      fun z hz => (hF_deriv z hz).differentiableAt.differentiableWithinAt
    have hF_fderiv : ∀ z ∈ Metric.ball s₀ r', fderivWithin ℂ F (Metric.ball s₀ r') z = 0 := by
      intro z hz
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
      have hfd := (hF_deriv z hz).hasFDerivAt.fderiv
      simpa using hfd
    intro z hz
    have heq : F z = F s₀ :=
      Convex.is_const_of_fderivWithin_eq_zero (convex_ball s₀ r') hF_diff hF_fderiv hz
        (Metric.mem_ball_self hr'0)
    dsimp [F] at heq
    rw [hG0, neg_zero, Complex.exp_zero, mul_one] at heq
    calc g s₀ * Complex.exp (G z) = (g z * Complex.exp (-G z)) * Complex.exp (G z) := by rw [heq]
      _ = g z * (Complex.exp (-G z) * Complex.exp (G z)) := by ring
      _ = g z * Complex.exp (-G z + G z) := by rw [← Complex.exp_add]
      _ = g z := by simp
  exact ⟨G, hG0, hG_diff, fun z hz => (hG_deriv z hz).deriv, hexp_eq⟩

/-- Center logarithmic-derivative bound for a nonvanishing holomorphic function on `ball s₀ R`:
if `‖g w‖ ≤ M * ‖g s₀‖` on `ball s₀ R` (`1 ≤ M`), then `‖deriv g s₀ / g s₀‖ ≤ 2 * log M / R`. -/
theorem at_logderiv_center_le_of_nonzero {g : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 1 ≤ M)
    (hg : DifferentiableOn ℂ g (Metric.ball s₀ R))
    (hne : ∀ z ∈ Metric.ball s₀ R, g z ≠ 0)
    (hbound : ∀ z ∈ Metric.ball s₀ R, ‖g z‖ ≤ M * ‖g s₀‖) :
    ‖deriv g s₀ / g s₀‖ ≤ 2 * Real.log M / R := by
  have hstep : ∀ r' : ℝ, 0 < r' → r' < R → ‖deriv g s₀ / g s₀‖ ≤ 2 * Real.log M / r' := by
    intro r' hr'0 hr'R
    obtain ⟨G, hG0, hGdiff, hGder, hGexp⟩ := at_exists_holomorphic_log hr'0 hr'R hg hne
    have hRe : ∀ w ∈ Metric.ball s₀ r', (G w).re ≤ Real.log M := by
      intro w hw
      have hwR := Metric.ball_subset_ball hr'R.le hw
      have hnorm := congrArg norm (hGexp w hw)
      rw [norm_mul, Complex.norm_exp] at hnorm
      have hg0 : 0 < ‖g s₀‖ := norm_pos_iff.mpr (hne s₀ (Metric.mem_ball_self hR))
      have hexp_le : Real.exp (G w).re ≤ M := by
        have h1 : ‖g s₀‖ * Real.exp (G w).re ≤ ‖g s₀‖ * M := by
          rw [hnorm, mul_comm]; exact hbound w hwR
        exact le_of_mul_le_mul_left h1 hg0
      calc (G w).re = Real.log (Real.exp (G w).re) := (Real.log_exp _).symm
        _ ≤ Real.log M := Real.log_le_log (Real.exp_pos _) hexp_le
    have hc := at_borel_caratheodory_deriv_center hr'0 (Real.log_nonneg hM) hGdiff hG0 hRe
    rwa [hGder s₀ (Metric.mem_ball_self hr'0)] at hc
  apply le_of_forall_pos_le_add
  intro ε hε
  rcases eq_or_lt_of_le (Real.log_nonneg hM) with hlog0 | hlog_pos
  · have h1 := hstep (R / 2) (by linarith) (by linarith)
    rw [← hlog0, mul_zero, zero_div] at h1 ⊢
    linarith
  · let r' : ℝ := max (R / 2) (R * (2 * Real.log M) / (2 * Real.log M + ε * R))
    have hr'0 : 0 < r' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hr'R : r' < R := by
      rw [max_lt_iff]
      refine ⟨by linarith, ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left (by linarith [mul_pos hε hR]) hR
    have hr'_ge : R * (2 * Real.log M) / (2 * Real.log M + ε * R) ≤ r' := le_max_right _ _
    have h1 := hstep r' hr'0 hr'R
    calc ‖deriv g s₀ / g s₀‖ ≤ 2 * Real.log M / r' := h1
      _ ≤ 2 * Real.log M / (R * (2 * Real.log M) / (2 * Real.log M + ε * R)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hr'_ge
      _ = 2 * Real.log M / R + ε := by field_simp

/-- General Borel–Carathéodory logarithmic-derivative bound for a nonvanishing holomorphic
function `g` on `ball s₀ R`: for `z ∈ closedBall s₀ r` (`0 ≤ r < R`),
`‖deriv g z / g z‖ ≤ 8 * R * log M / (R - r)^2`. -/
theorem at_logderiv_le_of_nonzero {g : ℂ → ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : DifferentiableOn ℂ g (Metric.ball s₀ R))
    (hne : ∀ z ∈ Metric.ball s₀ R, g z ≠ 0)
    (hbound : ∀ z ∈ Metric.ball s₀ R, ‖g z‖ ≤ M * ‖g s₀‖)
    {z : ℂ} (hz : z ∈ Metric.closedBall s₀ r) :
    ‖deriv g z / g z‖ ≤ 8 * R * Real.log M / (R - r) ^ 2 := by
  have hstep : ∀ r' : ℝ, r < r' → r' < R →
      ‖deriv g z / g z‖ ≤ 8 * r' * Real.log M / (r' - r) ^ 2 := by
    intro r' hrr' hr'R
    have hr'0 : 0 < r' := lt_of_le_of_lt hr0 hrr'
    obtain ⟨G, hG0, hGdiff, hGder, hGexp⟩ := at_exists_holomorphic_log hr'0 hr'R hg hne
    have hRe : ∀ w ∈ Metric.ball s₀ r', (G w).re ≤ Real.log M := by
      intro w hw
      have hwR := Metric.ball_subset_ball hr'R.le hw
      have hnorm := congrArg norm (hGexp w hw)
      rw [norm_mul, Complex.norm_exp] at hnorm
      have hg0 : 0 < ‖g s₀‖ := norm_pos_iff.mpr (hne s₀ (Metric.mem_ball_self hR))
      have hexp_le : Real.exp (G w).re ≤ M := by
        have h1 : ‖g s₀‖ * Real.exp (G w).re ≤ ‖g s₀‖ * M := by
          rw [hnorm, mul_comm]; exact hbound w hwR
        exact le_of_mul_le_mul_left h1 hg0
      calc (G w).re = Real.log (Real.exp (G w).re) := (Real.log_exp _).symm
        _ ≤ Real.log M := Real.log_le_log (Real.exp_pos _) hexp_le
    have hd := at_borel_caratheodory_deriv hr'0 hr0 hrr' (Real.log_nonneg hM) hGdiff hG0 hRe hz
    rwa [hGder z (Metric.closedBall_subset_ball hrr' hz)] at hd
  -- Pass to the limit r' → R⁻ using continuity of r' ↦ 8 * r' * log M / (r' - r)^2 at R
  have htend : Filter.Tendsto (fun r' : ℝ => 8 * r' * Real.log M / (r' - r) ^ 2)
      (nhdsWithin R (Set.Ioo r R)) (nhds (8 * R * Real.log M / (R - r) ^ 2)) := by
    have hcont : ContinuousAt (fun r' : ℝ => 8 * r' * Real.log M / (r' - r) ^ 2) R := by
      have hne0 : (R - r) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_pos.mpr hrR).ne'
      fun_prop (disch := assumption)
    exact hcont.continuousWithinAt
  have hfreq : ∀ᶠ r' in nhdsWithin R (Set.Ioo r R),
      ‖deriv g z / g z‖ ≤ 8 * r' * Real.log M / (r' - r) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with r' hr'
    exact hstep r' hr'.1 hr'.2
  have hneBot : (nhdsWithin R (Set.Ioo r R)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    exact closure_Ioo hrR.ne ▸ Set.right_mem_Icc.mpr hrR.le
  exact ge_of_tendsto htend hfreq

/-! ### Section 2: Blaschke Single-Zero Division and Landau–Blaschke Lower Bounds -/

/-- Single Blaschke factor for a zero `ρ` inside `ball s₀ R`. -/
noncomputable def atBlaschke (s₀ : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
  (R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))

lemma at_blaschke_denom_ne_zero {s₀ ρ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ Metric.ball s₀ R) (hz : z ∈ Metric.closedBall s₀ R) :
    (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀) ≠ 0 := by
  intro h0
  have heq : starRingEnd ℂ (ρ - s₀) * (z - s₀) = (R : ℂ) ^ 2 := (sub_eq_zero.mp h0).symm
  have hn := congrArg norm heq
  rw [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le] at hn
  have h1 : ‖ρ - s₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hρ
  have h2 : ‖z - s₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hlt : ‖ρ - s₀‖ * ‖z - s₀‖ < R ^ 2 := by
    calc ‖ρ - s₀‖ * ‖z - s₀‖ ≤ ‖ρ - s₀‖ * R := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ < R * R := mul_lt_mul_of_pos_right h1 hR
      _ = R ^ 2 := by ring
  linarith

lemma at_blaschke_norm_sphere {s₀ ρ z : ℂ} {R : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ Metric.ball s₀ R) (hz : z ∈ Metric.sphere s₀ R) :
    ‖atBlaschke s₀ R ρ z‖ = 1 := by
  have hw : ‖z - s₀‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
  have hw2 : (z - s₀) * starRingEnd ℂ (z - s₀) = (R : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; push_cast; rfl
  have hden : (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀) =
      (z - s₀) * starRingEnd ℂ (z - ρ) := by
    rw [← hw2]
    have hsub : starRingEnd ℂ (z - s₀) - starRingEnd ℂ (ρ - s₀) = starRingEnd ℂ (z - ρ) := by
      rw [← map_sub]; congr 1; ring
    calc (z - s₀) * starRingEnd ℂ (z - s₀) - starRingEnd ℂ (ρ - s₀) * (z - s₀)
        = (z - s₀) * (starRingEnd ℂ (z - s₀) - starRingEnd ℂ (ρ - s₀)) := by ring
      _ = (z - s₀) * starRingEnd ℂ (z - ρ) := by rw [hsub]
  have hne := at_blaschke_denom_ne_zero hR hρ (Metric.sphere_subset_closedBall hz)
  have hzr : z - ρ ≠ 0 := by
    intro h0; rw [h0, map_zero, mul_zero] at hden; exact hne hden
  unfold atBlaschke
  rw [hden, norm_div, norm_mul, norm_mul, Complex.norm_conj, hw,
      Complex.norm_real, Real.norm_of_nonneg hR.le]
  exact div_self (mul_ne_zero hR.ne' (norm_ne_zero_iff.mpr hzr))

lemma at_blaschke_logderiv_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R)
    (_hρ : ρ ∈ Metric.ball s₀ R) (hρne : ρ ≠ s₀) :
    HasDerivAt (atBlaschke s₀ R ρ)
      (atBlaschke s₀ R ρ s₀ * (1 / (s₀ - ρ) + starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 2)) s₀ ∧
    atBlaschke s₀ R ρ s₀ ≠ 0 := by
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hsne : s₀ - ρ ≠ 0 := sub_ne_zero.mpr hρne.symm
  have hu : HasDerivAt (fun z : ℂ => (R : ℂ) * (z - ρ)) (R : ℂ) s₀ := by
    simpa using ((hasDerivAt_id s₀).sub_const ρ).const_mul (R : ℂ)
  have hv : HasDerivAt (fun z : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))
      (-(starRingEnd ℂ (ρ - s₀))) s₀ := by
    have h1 : HasDerivAt (fun z : ℂ => starRingEnd ℂ (ρ - s₀) * (z - s₀))
        (starRingEnd ℂ (ρ - s₀)) s₀ := by
      simpa using ((hasDerivAt_id s₀).sub_const s₀).const_mul (starRingEnd ℂ (ρ - s₀))
    exact ((hasDerivAt_const s₀ ((R : ℂ) ^ 2)).sub h1).congr_deriv (by ring)
  have hv0 : (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (s₀ - s₀) ≠ 0 := by
    simp [pow_ne_zero 2 hRne]
  have hq := hu.div hv hv0
  have hB0 : atBlaschke s₀ R ρ s₀ = (s₀ - ρ) / (R : ℂ) := by
    unfold atBlaschke
    simp only [sub_self, mul_zero, sub_zero]
    field_simp
  refine ⟨hq.congr_deriv ?_, ?_⟩
  · rw [hB0]
    simp only [sub_self, mul_zero, sub_zero]
    field_simp
    ring
  · rw [hB0]
    exact div_ne_zero hsne hRne

/-- Single-zero Blaschke division preserving `DiffContOnCl` and the supremum bound `C` on
`closedBall s₀ R`, while multiplying `‖f s₀‖` by `R / ‖ρ - s₀‖`. -/
theorem at_blaschke_div_one {f : ℂ → ℂ} {s₀ ρ : ℂ} {R C : ℝ}
    (hR : 0 < R) (hf : DiffContOnCl ℂ f (Metric.ball s₀ R))
    (hbound : ∀ z ∈ Metric.closedBall s₀ R, ‖f z‖ ≤ C)
    (hρ : ρ ∈ Metric.ball s₀ R) (hfρ : f ρ = 0) :
    ∃ g : ℂ → ℂ,
      DiffContOnCl ℂ g (Metric.ball s₀ R) ∧
      (∀ z ∈ Metric.closedBall s₀ R, f z = atBlaschke s₀ R ρ z * g z) ∧
      (∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ C) ∧
      (f s₀ ≠ 0 → g s₀ ≠ 0 ∧ ‖g s₀‖ = (R / ‖ρ - s₀‖) * ‖f s₀‖ ∧
        deriv f s₀ / f s₀ =
          deriv g s₀ / g s₀ + (1 / (s₀ - ρ) + starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 2)) := by
  let fac : ℂ → ℂ := fun z => ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ)
  let g : ℂ → ℂ := fun z => dslope f ρ z * fac z
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hdslope_diff : DifferentiableOn ℂ (dslope f ρ) (Metric.ball s₀ R) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds hρ)).mpr hf.differentiableOn
  have hfac_diff : Differentiable ℂ fac :=
    (((differentiable_const _).sub ((differentiable_const _).mul
      (differentiable_id.sub (differentiable_const _)))).div_const (R : ℂ))
  have hg_diff : DifferentiableOn ℂ g (Metric.ball s₀ R) :=
    hdslope_diff.mul hfac_diff.differentiableOn
  have hg_cont : ContinuousOn g (Metric.closedBall s₀ R) := by
    have hdslope_cont : ContinuousOn (dslope f ρ) (Metric.closedBall s₀ R) := by
      intro z hz
      by_cases hzr : z = ρ
      · subst hzr
        exact (hdslope_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hρ)).continuousAt.continuousWithinAt
      · have hopen : IsOpen {w : ℂ | w ≠ ρ} := isOpen_ne
        have hev : dslope f ρ =ᶠ[nhdsWithin z (Metric.closedBall s₀ R)] fun w => (f w - f ρ) / (w - ρ) := by
          filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hzr)] with w hw
          rw [dslope_of_ne f hw, slope_def_field]
        have hf_cont : ContinuousOn f (Metric.closedBall s₀ R) := by
          simpa [closure_ball s₀ hR.ne'] using hf.continuousOn
        have hq_cont : ContinuousWithinAt (fun w => (f w - f ρ) / (w - ρ)) (Metric.closedBall s₀ R) z :=
          ((hf_cont z hz).sub continuousWithinAt_const).div
            (continuousWithinAt_id.sub continuousWithinAt_const) (sub_ne_zero.mpr hzr)
        exact hq_cont.congr_of_eventuallyEq hev (by rw [dslope_of_ne f hzr, slope_def_field])
    exact hdslope_cont.mul hfac_diff.continuous.continuousOn
  have hg_dc : DiffContOnCl ℂ g (Metric.ball s₀ R) := by
    refine ⟨hg_diff, ?_⟩
    simpa [closure_ball s₀ hR.ne'] using hg_cont
  have hfactor : ∀ z ∈ Metric.closedBall s₀ R, f z = atBlaschke s₀ R ρ z * g z := by
    intro z hz
    have hden := at_blaschke_denom_ne_zero hR hρ hz
    have hd : (z - ρ) * dslope f ρ z = f z := by
      simpa [hfρ, smul_eq_mul] using sub_smul_dslope f ρ z
    unfold atBlaschke
    dsimp [g, fac]
    calc f z = (z - ρ) * dslope f ρ z := hd.symm
      _ = (R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) *
          (dslope f ρ z * (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ))) := by
            field_simp
  have hg_bound : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ C := by
    intro z hz
    have hfront : ∀ w ∈ frontier (Metric.ball s₀ R), ‖g w‖ ≤ C := by
      intro w hw
      have hws : w ∈ Metric.sphere s₀ R := frontier_ball_subset_sphere hw
      have hwcl : w ∈ Metric.closedBall s₀ R := Metric.sphere_subset_closedBall hws
      have hB1 : ‖atBlaschke s₀ R ρ w‖ = 1 := at_blaschke_norm_sphere hR hρ hws
      have hfw := congrArg norm (hfactor w hwcl)
      rw [norm_mul, hB1, one_mul] at hfw
      rw [← hfw]
      exact hbound w hwcl
    have hcl : z ∈ closure (Metric.ball s₀ R) := by simpa [closure_ball s₀ hR.ne'] using hz
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hg_dc hfront hcl
  refine ⟨g, hg_dc, hfactor, hg_bound, ?_⟩
  intro hfs0
  have hρne : ρ ≠ s₀ := by intro h; subst h; exact hfs0 hfρ
  have hB_info := at_blaschke_logderiv_center hR hρ hρne
  have hfac0 := hfactor s₀ (Metric.mem_closedBall_self hR.le)
  have hgs0 : g s₀ ≠ 0 := by
    intro hg0; rw [hg0, mul_zero] at hfac0; exact hfs0 hfac0
  have hB0_eq : atBlaschke s₀ R ρ s₀ = (s₀ - ρ) / (R : ℂ) := by
    unfold atBlaschke; simp only [sub_self, mul_zero, sub_zero]; field_simp
  have hgnorm : ‖g s₀‖ = (R / ‖ρ - s₀‖) * ‖f s₀‖ := by
    have hn := congrArg norm hfac0
    rw [norm_mul, hB0_eq, norm_div, norm_sub_rev, Complex.norm_real,
      Real.norm_of_nonneg hR.le] at hn
    have hρpos : 0 < ‖ρ - s₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hρne)
    rw [hn]; field_simp
  have hlogder : deriv f s₀ / f s₀ =
      deriv g s₀ / g s₀ + (1 / (s₀ - ρ) + starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 2) := by
    have hev : f =ᶠ[nhds s₀] fun z => atBlaschke s₀ R ρ z * g z := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)] with z hz
      exact hfactor z (Metric.ball_subset_closedBall hz)
    have hg_at : HasDerivAt g (deriv g s₀) s₀ :=
      (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))).hasDerivAt
    have hprod : HasDerivAt (fun z => atBlaschke s₀ R ρ z * g z)
        (atBlaschke s₀ R ρ s₀ * (1 / (s₀ - ρ) + starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 2) * g s₀ +
        atBlaschke s₀ R ρ s₀ * deriv g s₀) s₀ := hB_info.1.mul hg_at
    have hfd : deriv f s₀ =
        atBlaschke s₀ R ρ s₀ * (1 / (s₀ - ρ) + starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 2) * g s₀ +
        atBlaschke s₀ R ρ s₀ * deriv g s₀ := by
      rw [hev.deriv_eq, hprod.deriv]
    rw [hfd, hfac0]
    have hBne := hB_info.2
    field_simp; ring
  exact ⟨hgs0, hgnorm, hlogder⟩

private lemma at_blaschke_re_parts {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R)
    (hρ : ρ ∈ Metric.closedBall s₀ (R / 2)) (hρne : ρ ≠ s₀) (hre : ρ.re ≤ s₀.re) :
    0 ≤ (1 / (s₀ - ρ) + starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 2).re ∧
    (1 / (s₀ - ρ)).re - 1 / R ≤ (1 / (s₀ - ρ) + starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 2).re := by
  have hd : ‖s₀ - ρ‖ ≤ R / 2 := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hρ; exact hρ
  have hd_pos : 0 < ‖s₀ - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hρne.symm)
  have h1re : (1 / (s₀ - ρ)).re = (s₀.re - ρ.re) / ‖s₀ - ρ‖ ^ 2 := by
    rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq, Complex.sub_re]
  have h2re : (starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 2).re = -(s₀.re - ρ.re) / R ^ 2 := by
    rw [show (R : ℂ) ^ 2 = ((R ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re, Complex.conj_re, Complex.sub_re]
    ring
  rw [Complex.add_re, h1re, h2re]
  have hdiff_nn : 0 ≤ s₀.re - ρ.re := sub_nonneg.mpr hre
  have hdiff_le : s₀.re - ρ.re ≤ R / 2 := by
    calc s₀.re - ρ.re ≤ |s₀.re - ρ.re| := le_abs_self _
      _ = |(s₀ - ρ).re| := by rw [Complex.sub_re]
      _ ≤ ‖s₀ - ρ‖ := Complex.abs_re_le_norm _
      _ ≤ R / 2 := hd
  constructor
  · have hsq_le : ‖s₀ - ρ‖ ^ 2 ≤ R ^ 2 := by nlinarith
    have hinv_ge : 1 / R ^ 2 ≤ 1 / ‖s₀ - ρ‖ ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hd_pos) hsq_le
    have : (s₀.re - ρ.re) / ‖s₀ - ρ‖ ^ 2 + -(s₀.re - ρ.re) / R ^ 2 =
        (s₀.re - ρ.re) * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2) := by ring
    rw [this]
    exact mul_nonneg hdiff_nn (sub_nonneg.mpr hinv_ge)
  · have hterm : (s₀.re - ρ.re) / R ^ 2 ≤ 1 / R := by
      calc (s₀.re - ρ.re) / R ^ 2 ≤ (R / 2) / R ^ 2 := div_le_div_of_nonneg_right hdiff_le (sq_nonneg R)
        _ = 1 / (2 * R) := by field_simp
        _ ≤ 1 / R := one_div_le_one_div_of_le hR (by linarith)
    linarith [show -(s₀.re - ρ.re) / R ^ 2 = -((s₀.re - ρ.re) / R ^ 2) by ring]

/-- **Landau–Blaschke 0-Zero Lower Bound**: if `f` is `DiffContOnCl` on `ball s₀ R`, `f s₀ ≠ 0`,
`‖f z‖ ≤ M * ‖f s₀‖` on `closedBall s₀ R` (`1 ≤ M`), and every zero of `f` in `closedBall s₀ (R/2)`
has `Re ρ ≤ Re s₀`, then `-(4 * log M / R) ≤ Re(f'(s₀) / f(s₀))`. -/
theorem at_landau_re_logderiv_ge {f : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 1 ≤ M)
    (hf : DiffContOnCl ℂ f (Metric.ball s₀ R)) (hfs0 : f s₀ ≠ 0)
    (hbound : ∀ z ∈ Metric.closedBall s₀ R, ‖f z‖ ≤ M * ‖f s₀‖)
    (hzeros : ∀ ρ ∈ Metric.closedBall s₀ (R / 2), f ρ = 0 → ρ.re ≤ s₀.re) :
    -(4 * Real.log M / R) ≤ (deriv f s₀ / f s₀).re := by
  -- Strong induction on n with M < 2 ^ n (Jensen bound: each zero in closedBall s₀ (R/2) halves M!)
  have hind : ∀ n : ℕ, ∀ (g : ℂ → ℂ) (K : ℝ),
      1 ≤ K → K < (2 : ℝ) ^ n →
      DiffContOnCl ℂ g (Metric.ball s₀ R) → g s₀ ≠ 0 →
      (∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ K * ‖g s₀‖) →
      (∀ ρ ∈ Metric.closedBall s₀ (R / 2), g ρ = 0 → ρ.re ≤ s₀.re) →
      -(4 * Real.log K / R) ≤ (deriv g s₀ / g s₀).re := by
    intro n
    induction n with
    | zero =>
      intro g K hK1 hKlt; simp at hKlt; linarith
    | succ n ih =>
      intro g K hK1 hKlt hg hgs0 hgb hgz
      by_cases hex : ∃ ρ ∈ Metric.closedBall s₀ (R / 2), g ρ = 0
      · rcases hex with ⟨ρ, hρ_half, hgρ⟩
        have hρ_ball : ρ ∈ Metric.ball s₀ R := Metric.closedBall_subset_ball (by linarith) hρ_half
        obtain ⟨g₁, hg₁_dc, hfac, hg₁_b, hg₁_info⟩ := at_blaschke_div_one hR hg hgb hρ_ball hgρ
        obtain ⟨hg₁_s0, hg₁_norm, hlogder⟩ := hg₁_info hgs0
        have hρne : ρ ≠ s₀ := by intro h; subst h; exact hgs0 hgρ
        have hρd : ‖ρ - s₀‖ ≤ R / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_half
        have hρpos : 0 < ‖ρ - s₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hρne)
        have h2ge : 2 * ‖g s₀‖ ≤ ‖g₁ s₀‖ := by
          rw [hg₁_norm]
          have hrat : 2 ≤ R / ‖ρ - s₀‖ := by rw [le_div_iff₀ hρpos]; linarith
          exact mul_le_mul_of_nonneg_right hrat (norm_nonneg _)
        have hg₁_K : ∀ z ∈ Metric.closedBall s₀ R, ‖g₁ z‖ ≤ (K / 2) * ‖g₁ s₀‖ := by
          intro z hz
          calc ‖g₁ z‖ ≤ K * ‖g s₀‖ := hg₁_b z hz
            _ = (K / 2) * (2 * ‖g s₀‖) := by ring
            _ ≤ (K / 2) * ‖g₁ s₀‖ := mul_le_mul_of_nonneg_left h2ge (by linarith)
        have hK2_ge1 : 1 ≤ K / 2 := by
          have h1 := hg₁_K s₀ (Metric.mem_closedBall_self hR.le)
          have hpos := norm_pos_iff.mpr hg₁_s0
          nlinarith
        have hK2_lt : K / 2 < (2 : ℝ) ^ n := by
          rw [pow_succ] at hKlt; linarith
        have hg₁_zeros : ∀ w ∈ Metric.closedBall s₀ (R / 2), g₁ w = 0 → w.re ≤ s₀.re := by
          intro w hw hgw
          by_cases hwρ : w = ρ
          · rw [hwρ]; exact hgz ρ hρ_half hgρ
          · have hfw := hfac w (Metric.closedBall_subset_closedBall (by linarith) hw)
            rw [hgw, mul_zero] at hfw
            exact hgz w hw hfw
        have hih := ih g₁ (K / 2) hK2_ge1 hK2_lt hg₁_dc hg₁_s0 hg₁_K hg₁_zeros
        have hbre := (at_blaschke_re_parts hR hρ_half hρne (hgz ρ hρ_half hgρ)).1
        have hlog_le : Real.log (K / 2) ≤ Real.log K :=
          Real.log_le_log (by linarith) (by linarith)
        rw [hlogder, Complex.add_re]
        have hstep : -(4 * Real.log K / R) ≤ -(4 * Real.log (K / 2) / R) := by
          have : 4 * Real.log (K / 2) / R ≤ 4 * Real.log K / R :=
            div_le_div_of_nonneg_right (by linarith) hR.le
          linarith
        linarith
      · push Not at hex
        have hg_diff_half : DifferentiableOn ℂ g (Metric.ball s₀ (R / 2)) :=
          hg.differentiableOn.mono (Metric.ball_subset_ball (by linarith))
        have hg_ne_half : ∀ z ∈ Metric.ball s₀ (R / 2), g z ≠ 0 :=
          fun z hz => hex z (Metric.ball_subset_closedBall hz)
        have hg_b_half : ∀ z ∈ Metric.ball s₀ (R / 2), ‖g z‖ ≤ K * ‖g s₀‖ :=
          fun z hz => hgb z (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))
        have hc := at_logderiv_center_le_of_nonzero (by linarith : 0 < R / 2) hK1
          hg_diff_half hg_ne_half hg_b_half
        have hrew : 2 * Real.log K / (R / 2) = 4 * Real.log K / R := by field_simp; ring
        rw [hrew] at hc
        have habs : |(deriv g s₀ / g s₀).re| ≤ 4 * Real.log K / R :=
          (Complex.abs_re_le_norm _).trans hc
        exact (abs_le.mp habs).1
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have h2n : M < (2 : ℝ) ^ n := by
    have hlt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  exact hind n f M hM h2n hf hfs0 hbound hzeros

/-- **Landau–Blaschke 1-Zero Lower Bound**: extracts `Re(1 / (s₀ - ρ))` with exact coefficient `1`
for any zero `ρ ∈ closedBall s₀ (R / 2)` of `f`. -/
theorem at_landau_re_logderiv_ge_one_zero {f : ℂ → ℂ} {s₀ ρ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 1 ≤ M)
    (hf : DiffContOnCl ℂ f (Metric.ball s₀ R)) (hfs0 : f s₀ ≠ 0)
    (hbound : ∀ z ∈ Metric.closedBall s₀ R, ‖f z‖ ≤ M * ‖f s₀‖)
    (hzeros : ∀ w ∈ Metric.closedBall s₀ (R / 2), f w = 0 → w.re ≤ s₀.re)
    (hρ : ρ ∈ Metric.closedBall s₀ (R / 2)) (hfρ : f ρ = 0) :
    (1 / (s₀ - ρ)).re - (4 * Real.log M + 1) / R ≤ (deriv f s₀ / f s₀).re := by
  have hρ_ball : ρ ∈ Metric.ball s₀ R := Metric.closedBall_subset_ball (by linarith) hρ
  obtain ⟨g, hg_dc, hfac, hg_b, hg_info⟩ := at_blaschke_div_one hR hf hbound hρ_ball hfρ
  obtain ⟨hgs0, hgnorm, hlogder⟩ := hg_info hfs0
  have hρne : ρ ≠ s₀ := by intro h; subst h; exact hfs0 hfρ
  have hρd : ‖ρ - s₀‖ ≤ R / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ
  have hρpos : 0 < ‖ρ - s₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hρne)
  have hg_ge : ‖f s₀‖ ≤ ‖g s₀‖ := by
    rw [hgnorm]
    have hrat : 1 ≤ R / ‖ρ - s₀‖ := by rw [one_le_div hρpos]; linarith
    nlinarith [norm_nonneg (f s₀)]
  have hg_M : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖ := fun z hz =>
    (hg_b z hz).trans (mul_le_mul_of_nonneg_left hg_ge (by linarith))
  have hg_zeros : ∀ w ∈ Metric.closedBall s₀ (R / 2), g w = 0 → w.re ≤ s₀.re := by
    intro w hw hgw
    by_cases hwρ : w = ρ
    · rw [hwρ]; exact hzeros ρ hρ hfρ
    · have hfw := hfac w (Metric.closedBall_subset_closedBall (by linarith) hw)
      rw [hgw, mul_zero] at hfw
      exact hzeros w hw hfw
  have h0 := at_landau_re_logderiv_ge hR hM hg_dc hgs0 hg_M hg_zeros
  have hb := (at_blaschke_re_parts hR hρ hρne (hzeros ρ hρ hfρ)).2
  rw [hlogder, Complex.add_re]
  have hrew : (4 * Real.log M + 1) / R = 4 * Real.log M / R + 1 / R := add_div _ _ _
  linarith

/-- **Landau–Blaschke 2-Zero Lower Bound**: extracts `Re(1/(s₀ - ρ₁)) + Re(1/(s₀ - ρ₂))` with
exact coefficients `1` for any two distinct zeros `ρ₁ ≠ ρ₂` in `closedBall s₀ (R / 2)`. -/
theorem at_landau_re_logderiv_ge_two_zeros {f : ℂ → ℂ} {s₀ ρ₁ ρ₂ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 1 ≤ M)
    (hf : DiffContOnCl ℂ f (Metric.ball s₀ R)) (hfs0 : f s₀ ≠ 0)
    (hbound : ∀ z ∈ Metric.closedBall s₀ R, ‖f z‖ ≤ M * ‖f s₀‖)
    (hzeros : ∀ w ∈ Metric.closedBall s₀ (R / 2), f w = 0 → w.re ≤ s₀.re)
    (hρ1 : ρ₁ ∈ Metric.closedBall s₀ (R / 2)) (hfρ1 : f ρ₁ = 0)
    (hρ2 : ρ₂ ∈ Metric.closedBall s₀ (R / 2)) (hfρ2 : f ρ₂ = 0) (hne12 : ρ₁ ≠ ρ₂) :
    (1 / (s₀ - ρ₁)).re + (1 / (s₀ - ρ₂)).re - (4 * Real.log M + 2) / R ≤
      (deriv f s₀ / f s₀).re := by
  have hρ1_ball : ρ₁ ∈ Metric.ball s₀ R := Metric.closedBall_subset_ball (by linarith) hρ1
  obtain ⟨g, hg_dc, hfac, hg_b, hg_info⟩ := at_blaschke_div_one hR hf hbound hρ1_ball hfρ1
  obtain ⟨hgs0, hgnorm, hlogder⟩ := hg_info hfs0
  have hρ1ne : ρ₁ ≠ s₀ := by intro h; subst h; exact hfs0 hfρ1
  have hρ1d : ‖ρ₁ - s₀‖ ≤ R / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ1
  have hρ1pos : 0 < ‖ρ₁ - s₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hρ1ne)
  have hg_ge : ‖f s₀‖ ≤ ‖g s₀‖ := by
    rw [hgnorm]
    have hrat : 1 ≤ R / ‖ρ₁ - s₀‖ := by rw [one_le_div hρ1pos]; linarith
    nlinarith [norm_nonneg (f s₀)]
  have hg_M : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖ := fun z hz =>
    (hg_b z hz).trans (mul_le_mul_of_nonneg_left hg_ge (by linarith))
  have hg_zeros : ∀ w ∈ Metric.closedBall s₀ (R / 2), g w = 0 → w.re ≤ s₀.re := by
    intro w hw hgw
    by_cases hwρ : w = ρ₁
    · rw [hwρ]; exact hzeros ρ₁ hρ1 hfρ1
    · have hfw := hfac w (Metric.closedBall_subset_closedBall (by linarith) hw)
      rw [hgw, mul_zero] at hfw
      exact hzeros w hw hfw
  have hgρ2 : g ρ₂ = 0 := by
    have hρ2_cl : ρ₂ ∈ Metric.closedBall s₀ R := Metric.closedBall_subset_closedBall (by linarith) hρ2
    have hfw := hfac ρ₂ hρ2_cl
    rw [hfρ2] at hfw
    have hBne : atBlaschke s₀ R ρ₁ ρ₂ ≠ 0 := by
      unfold atBlaschke
      exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (sub_ne_zero.mpr hne12.symm))
        (at_blaschke_denom_ne_zero hR hρ1_ball hρ2_cl)
    exact (mul_eq_zero.mp hfw.symm).resolve_left hBne
  have h1 := at_landau_re_logderiv_ge_one_zero hR hM hg_dc hgs0 hg_M hg_zeros hρ2 hgρ2
  have hb1 := (at_blaschke_re_parts hR hρ1 hρ1ne (hzeros ρ₁ hρ1 hfρ1)).2
  rw [hlogder, Complex.add_re]
  have hrew : (4 * Real.log M + 2) / R = (4 * Real.log M + 1) / R + 1 / R := by ring
  linarith

/-- Simple-pole-at-1 wrapper for `at_landau_re_logderiv_ge`: given `L` such that
`F(z) = (z - 1) * L z` is `DiffContOnCl` on `ball s₀ R` and bounded by `M * ‖F s₀‖`. -/
theorem at_landau_re_logderiv_pole_ge {L : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 1 ≤ M) (hs1 : s₀ ≠ 1) (_hs1_re : (1 : ℝ) ≤ s₀.re)
    (hF : DiffContOnCl ℂ (fun z => (z - 1) * L z) (Metric.ball s₀ R))
    (hL_diff : DifferentiableAt ℂ L s₀) (hLs0 : L s₀ ≠ 0)
    (hbound : ∀ z ∈ Metric.closedBall s₀ R, ‖(z - 1) * L z‖ ≤ M * ‖(s₀ - 1) * L s₀‖)
    (hzeros : ∀ w ∈ Metric.closedBall s₀ (R / 2), (w - 1) * L w = 0 → w.re ≤ s₀.re) :
    -(1 / (s₀ - 1)).re - 4 * Real.log M / R ≤ (deriv L s₀ / L s₀).re := by
  have hFs0 : (s₀ - 1) * L s₀ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hs1) hLs0
  have h0 := at_landau_re_logderiv_ge hR hM hF hFs0 hbound hzeros
  have hder : HasDerivAt (fun z => (z - 1) * L z) (1 * L s₀ + (s₀ - 1) * deriv L s₀) s₀ :=
    ((hasDerivAt_id s₀).sub_const 1).mul hL_diff.hasDerivAt
  have hlog : deriv (fun z => (z - 1) * L z) s₀ / ((s₀ - 1) * L s₀) =
      1 / (s₀ - 1) + deriv L s₀ / L s₀ := by
    rw [hder.deriv]
    have h1 : s₀ - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp
  rw [hlog, Complex.add_re] at h0
  linarith

/-- Simple-pole-at-1 1-zero wrapper for `at_landau_re_logderiv_ge_one_zero`. -/
theorem at_landau_re_logderiv_pole_ge_one_zero {L : ℂ → ℂ} {s₀ ρ : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 1 ≤ M) (hs1 : s₀ ≠ 1)
    (hF : DiffContOnCl ℂ (fun z => (z - 1) * L z) (Metric.ball s₀ R))
    (hL_diff : DifferentiableAt ℂ L s₀) (hLs0 : L s₀ ≠ 0)
    (hbound : ∀ z ∈ Metric.closedBall s₀ R, ‖(z - 1) * L z‖ ≤ M * ‖(s₀ - 1) * L s₀‖)
    (hzeros : ∀ w ∈ Metric.closedBall s₀ (R / 2), (w - 1) * L w = 0 → w.re ≤ s₀.re)
    (hρ : ρ ∈ Metric.closedBall s₀ (R / 2)) (hFρ : (ρ - 1) * L ρ = 0) :
    (1 / (s₀ - ρ)).re - (1 / (s₀ - 1)).re - (4 * Real.log M + 1) / R ≤
      (deriv L s₀ / L s₀).re := by
  have hFs0 : (s₀ - 1) * L s₀ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hs1) hLs0
  have h1 := at_landau_re_logderiv_ge_one_zero hR hM hF hFs0 hbound hzeros hρ hFρ
  have hder : HasDerivAt (fun z => (z - 1) * L z) (1 * L s₀ + (s₀ - 1) * deriv L s₀) s₀ :=
    ((hasDerivAt_id s₀).sub_const 1).mul hL_diff.hasDerivAt
  have hlog : deriv (fun z => (z - 1) * L z) s₀ / ((s₀ - 1) * L s₀) =
      1 / (s₀ - 1) + deriv L s₀ / L s₀ := by
    rw [hder.deriv]
    have hne1 : s₀ - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp
  rw [hlog, Complex.add_re] at h1
  linarith

/-! ### Section 3: Abstract 3-4-1 Zero-Free Regions and Real-Zero MVT Gap -/

/-- **Abstract 3-4-1 Zero-Free Region (No Pole for `L₂`)**:
When `L₀` has a simple pole at `1` and `L₁, L₂` are analytic on their `R`-discs around
`s₀ = 1 + δ`, `s₀ + I*t`, `s₀ + 2*I*t` (`δ = R / (120 * log M)`), the 3-4-1 inequality rules out
every zero `β + I * t` of `L₁` with `1 - R / (600 * log M) ≤ β ≤ 1`. -/
theorem at_zero_free_341_no_pole {L₀ L₁ L₂ : ℂ → ℂ} {R M t β : ℝ} {s₀ : ℂ}
    (hR : 0 < R) (hM : Real.exp 1 ≤ M)
    (hβ_lo : 1 - R / (600 * Real.log M) ≤ β) (hβ_hi : β ≤ 1)
    (hs₀ : s₀ = ((1 + R / (120 * Real.log M) : ℝ) : ℂ))
    (hL0_F : DiffContOnCl ℂ (fun z => (z - 1) * L₀ z) (Metric.ball s₀ R))
    (hL0_at : DifferentiableAt ℂ L₀ s₀) (hL0_ne : L₀ s₀ ≠ 0)
    (hL0_b : ∀ z ∈ Metric.closedBall s₀ R, ‖(z - 1) * L₀ z‖ ≤ M * ‖(s₀ - 1) * L₀ s₀‖)
    (hL0_z : ∀ w ∈ Metric.closedBall s₀ (R / 2), (w - 1) * L₀ w = 0 → w.re ≤ 1)
    (hL1 : DiffContOnCl ℂ L₁ (Metric.ball (s₀ + (t : ℂ) * Complex.I) R))
    (hL1_ne : L₁ (s₀ + (t : ℂ) * Complex.I) ≠ 0)
    (hL1_b : ∀ z ∈ Metric.closedBall (s₀ + (t : ℂ) * Complex.I) R,
      ‖L₁ z‖ ≤ M * ‖L₁ (s₀ + (t : ℂ) * Complex.I)‖)
    (hL1_z : ∀ w ∈ Metric.closedBall (s₀ + (t : ℂ) * Complex.I) (R / 2), L₁ w = 0 → w.re ≤ 1)
    (hL2 : DiffContOnCl ℂ L₂ (Metric.ball (s₀ + (2 * t : ℂ) * Complex.I) R))
    (hL2_ne : L₂ (s₀ + (2 * t : ℂ) * Complex.I) ≠ 0)
    (hL2_b : ∀ z ∈ Metric.closedBall (s₀ + (2 * t : ℂ) * Complex.I) R,
      ‖L₂ z‖ ≤ M * ‖L₂ (s₀ + (2 * t : ℂ) * Complex.I)‖)
    (hL2_z : ∀ w ∈ Metric.closedBall (s₀ + (2 * t : ℂ) * Complex.I) (R / 2), L₂ w = 0 → w.re ≤ 1)
    (h341 : 0 ≤ 3 * (-(deriv L₀ s₀ / L₀ s₀).re) +
        4 * (-(deriv L₁ (s₀ + (t : ℂ) * Complex.I) / L₁ (s₀ + (t : ℂ) * Complex.I)).re) +
        (-(deriv L₂ (s₀ + (2 * t : ℂ) * Complex.I) / L₂ (s₀ + (2 * t : ℂ) * Complex.I)).re)) :
    L₁ ((β : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  intro hzero
  have hlog1 : 1 ≤ Real.log M := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos 1) hM
  have hM1 : 1 ≤ M := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hM
  set δ : ℝ := R / (120 * Real.log M)
  have hδ : 0 < δ := by positivity
  have hs0_re : s₀.re = 1 + δ := by rw [hs₀, Complex.ofReal_re]
  have hs0_im : s₀.im = 0 := by rw [hs₀, Complex.ofReal_im]
  have hs0_ne1 : s₀ ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hs0_re] at this; linarith
  have h0 := at_landau_re_logderiv_pole_ge hR hM1 hs0_ne1 (by linarith) hL0_F hL0_at hL0_ne hL0_b
    (fun w hw h => (hL0_z w hw h).trans (by linarith))
  have h1re_pole : (1 / (s₀ - 1)).re = 1 / δ := by
    have hsub : s₀ - 1 = (δ : ℂ) := by rw [hs₀]; simp [δ]
    rw [hsub, show (1 : ℂ) / (δ : ℂ) = ((1 / δ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  rw [h1re_pole] at h0
  set s₁ : ℂ := s₀ + (t : ℂ) * Complex.I
  set ρ : ℂ := (β : ℂ) + (t : ℂ) * Complex.I
  have hs1_re : s₁.re = 1 + δ := by simp [s₁, hs0_re]
  have hρ_sub : s₁ - ρ = ((1 + δ - β : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [s₁, ρ, hs0_re, hs0_im]
  have hgap_lo : δ ≤ 1 + δ - β := by linarith
  have hgap_hi : 1 + δ - β ≤ (6 / 5 : ℝ) * δ := by
    have : R / (600 * Real.log M) = δ / 5 := by dsimp [δ]; ring
    linarith
  have hρ_mem : ρ ∈ Metric.closedBall s₁ (R / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, hρ_sub,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hδ_le : δ ≤ R / 120 := by
      dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have h1 := at_landau_re_logderiv_ge_one_zero hR hM1 hL1 hL1_ne hL1_b
    (fun w hw h => (hL1_z w hw h).trans (by linarith [hs1_re])) hρ_mem hzero
  have h1re_zero : (1 / (s₁ - ρ)).re = 1 / (1 + δ - β) := by
    rw [hρ_sub, show (1 : ℂ) / ((1 + δ - β : ℝ) : ℂ) = ((1 / (1 + δ - β) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [h1re_zero] at h1
  set s₂ : ℂ := s₀ + (2 * t : ℂ) * Complex.I
  have hs2_re : s₂.re = 1 + δ := by simp [s₂, hs0_re]
  have h2 := at_landau_re_logderiv_ge hR hM1 hL2 hL2_ne hL2_b
    (fun w hw h => (hL2_z w hw h).trans (by linarith [hs2_re]))
  have h4div : (10 / 3 : ℝ) / δ ≤ 4 / (1 + δ - β) := by
    calc (10 / 3 : ℝ) / δ = 4 / ((6 / 5 : ℝ) * δ) := by field_simp; ring
      _ ≤ 4 / (1 + δ - β) := div_le_div_of_nonneg_left (by norm_num) (by linarith) hgap_hi
  have hcomb : 0 ≤ 3 / δ - 4 / (1 + δ - β) + (32 * Real.log M + 4) / R := by
    have heq1 : 3 * (1 / δ) = 3 / δ := by ring
    have heq2 : 4 * (1 / (1 + δ - β)) = 4 / (1 + δ - β) := by ring
    have heq3 : 3 * (4 * Real.log M / R) + 4 * ((4 * Real.log M + 1) / R) + 4 * Real.log M / R =
        (32 * Real.log M + 4) / R := by ring
    linarith
  have hδinv : (1 / 3 : ℝ) / δ = 40 * Real.log M / R := by dsimp [δ]; field_simp; ring
  have h36 : (32 * Real.log M + 4) / R ≤ 36 * Real.log M / R :=
    div_le_div_of_nonneg_right (by linarith) hR.le
  have hpos_contra : 4 * Real.log M / R ≤ 0 := by
    have hdiff1 : 3 / δ - (10 / 3 : ℝ) / δ = -((1 / 3 : ℝ) / δ) := by ring
    have hdiff2 : 40 * Real.log M / R - 36 * Real.log M / R = 4 * Real.log M / R := by ring
    linarith
  have hpos : 0 < 4 * Real.log M / R := by positivity
  linarith

/-- **Abstract 3-4-1 Zero-Free Region (Real Quadratic `L₂` Pole, Non-Real `|t|`)**:
When `L₂` also has a simple pole at `1` and `|t| ≥ R / (300 * log M)`, rules out every zero
`β + I * t` of `L₁` with `1 - R / (1500 * log M) ≤ β ≤ 1`. -/
theorem at_zero_free_341_real_quad_nonreal {L₀ L₁ L₂ : ℂ → ℂ} {R M t β : ℝ} {s₀ : ℂ}
    (hR : 0 < R) (hM : Real.exp 1 ≤ M)
    (ht : R / (300 * Real.log M) ≤ |t|)
    (hβ_lo : 1 - R / (1500 * Real.log M) ≤ β) (hβ_hi : β ≤ 1)
    (hs₀ : s₀ = ((1 + R / (300 * Real.log M) : ℝ) : ℂ))
    (hL0_F : DiffContOnCl ℂ (fun z => (z - 1) * L₀ z) (Metric.ball s₀ R))
    (hL0_at : DifferentiableAt ℂ L₀ s₀) (hL0_ne : L₀ s₀ ≠ 0)
    (hL0_b : ∀ z ∈ Metric.closedBall s₀ R, ‖(z - 1) * L₀ z‖ ≤ M * ‖(s₀ - 1) * L₀ s₀‖)
    (hL0_z : ∀ w ∈ Metric.closedBall s₀ (R / 2), (w - 1) * L₀ w = 0 → w.re ≤ 1)
    (hL1 : DiffContOnCl ℂ L₁ (Metric.ball (s₀ + (t : ℂ) * Complex.I) R))
    (hL1_ne : L₁ (s₀ + (t : ℂ) * Complex.I) ≠ 0)
    (hL1_b : ∀ z ∈ Metric.closedBall (s₀ + (t : ℂ) * Complex.I) R,
      ‖L₁ z‖ ≤ M * ‖L₁ (s₀ + (t : ℂ) * Complex.I)‖)
    (hL1_z : ∀ w ∈ Metric.closedBall (s₀ + (t : ℂ) * Complex.I) (R / 2), L₁ w = 0 → w.re ≤ 1)
    (hL2_F : DiffContOnCl ℂ (fun z => (z - 1) * L₂ z) (Metric.ball (s₀ + (2 * t : ℂ) * Complex.I) R))
    (hL2_at : DifferentiableAt ℂ L₂ (s₀ + (2 * t : ℂ) * Complex.I))
    (hL2_ne : L₂ (s₀ + (2 * t : ℂ) * Complex.I) ≠ 0)
    (hL2_b : ∀ z ∈ Metric.closedBall (s₀ + (2 * t : ℂ) * Complex.I) R,
      ‖(z - 1) * L₂ z‖ ≤ M * ‖((s₀ + (2 * t : ℂ) * Complex.I) - 1) * L₂ (s₀ + (2 * t : ℂ) * Complex.I)‖)
    (hL2_z : ∀ w ∈ Metric.closedBall (s₀ + (2 * t : ℂ) * Complex.I) (R / 2),
      (w - 1) * L₂ w = 0 → w.re ≤ 1)
    (h341 : 0 ≤ 3 * (-(deriv L₀ s₀ / L₀ s₀).re) +
        4 * (-(deriv L₁ (s₀ + (t : ℂ) * Complex.I) / L₁ (s₀ + (t : ℂ) * Complex.I)).re) +
        (-(deriv L₂ (s₀ + (2 * t : ℂ) * Complex.I) / L₂ (s₀ + (2 * t : ℂ) * Complex.I)).re)) :
    L₁ ((β : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  intro hzero
  have hlog1 : 1 ≤ Real.log M := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos 1) hM
  have hM1 : 1 ≤ M := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hM
  set δ : ℝ := R / (300 * Real.log M)
  have hδ : 0 < δ := by positivity
  have hs0_re : s₀.re = 1 + δ := by rw [hs₀, Complex.ofReal_re]
  have hs0_im : s₀.im = 0 := by rw [hs₀, Complex.ofReal_im]
  have hs0_ne1 : s₀ ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hs0_re] at this; linarith
  have h0 := at_landau_re_logderiv_pole_ge hR hM1 hs0_ne1 (by linarith) hL0_F hL0_at hL0_ne hL0_b
    (fun w hw h => (hL0_z w hw h).trans (by linarith))
  have h1re_pole : (1 / (s₀ - 1)).re = 1 / δ := by
    have hsub : s₀ - 1 = (δ : ℂ) := by rw [hs₀]; simp [δ]
    rw [hsub, show (1 : ℂ) / (δ : ℂ) = ((1 / δ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  rw [h1re_pole] at h0
  set s₁ : ℂ := s₀ + (t : ℂ) * Complex.I
  set ρ : ℂ := (β : ℂ) + (t : ℂ) * Complex.I
  have hs1_re : s₁.re = 1 + δ := by simp [s₁, hs0_re]
  have hρ_sub : s₁ - ρ = ((1 + δ - β : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [s₁, ρ, hs0_re, hs0_im]
  have hgap_lo : δ ≤ 1 + δ - β := by linarith
  have hgap_hi : 1 + δ - β ≤ (6 / 5 : ℝ) * δ := by
    have : R / (1500 * Real.log M) = δ / 5 := by dsimp [δ]; ring
    linarith
  have hρ_mem : ρ ∈ Metric.closedBall s₁ (R / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, hρ_sub,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hδ_le : δ ≤ R / 300 := by
      dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have h1 := at_landau_re_logderiv_ge_one_zero hR hM1 hL1 hL1_ne hL1_b
    (fun w hw h => (hL1_z w hw h).trans (by linarith [hs1_re])) hρ_mem hzero
  have h1re_zero : (1 / (s₁ - ρ)).re = 1 / (1 + δ - β) := by
    rw [hρ_sub, show (1 : ℂ) / ((1 + δ - β : ℝ) : ℂ) = ((1 / (1 + δ - β) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [h1re_zero] at h1
  set s₂ : ℂ := s₀ + (2 * t : ℂ) * Complex.I
  have hs2_re : s₂.re = 1 + δ := by simp [s₂, hs0_re]
  have hs2_ne1 : s₂ ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hs2_re] at this; linarith
  have h2 := at_landau_re_logderiv_pole_ge hR hM1 hs2_ne1 (by linarith [hs2_re]) hL2_F hL2_at hL2_ne hL2_b
    (fun w hw h => (hL2_z w hw h).trans (by linarith [hs2_re]))
  have h2re_pole : (1 / (s₂ - 1)).re ≤ (1 / 5 : ℝ) / δ := by
    have hsub : s₂ - 1 = (δ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [s₂, hs0_re, hs0_im]
    rw [hsub, one_div, Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_add]
    have ht2 : δ ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs t]; exact pow_le_pow_left₀ hδ.le ht 2
    have hden : 5 * δ ^ 2 ≤ δ * δ + 2 * t * (2 * t) := by nlinarith
    calc δ / (δ * δ + 2 * t * (2 * t)) ≤ δ / (5 * δ ^ 2) :=
          div_le_div_of_nonneg_left hδ.le (by positivity) hden
      _ = (1 / 5 : ℝ) / δ := by field_simp
  have h4div : (10 / 3 : ℝ) / δ ≤ 4 / (1 + δ - β) := by
    calc (10 / 3 : ℝ) / δ = 4 / ((6 / 5 : ℝ) * δ) := by field_simp; ring
      _ ≤ 4 / (1 + δ - β) := div_le_div_of_nonneg_left (by norm_num) (by linarith) hgap_hi
  have hcomb : 0 ≤ (3 + 1 / 5 : ℝ) / δ - 4 / (1 + δ - β) + (32 * Real.log M + 4) / R := by
    have heq0 : 3 * (1 / δ) + (1 / 5 : ℝ) / δ = (3 + 1 / 5 : ℝ) / δ := by ring
    have heq1 : 4 * (1 / (1 + δ - β)) = 4 / (1 + δ - β) := by ring
    have heq2 : 3 * (4 * Real.log M / R) + 4 * ((4 * Real.log M + 1) / R) + 4 * Real.log M / R =
        (32 * Real.log M + 4) / R := by ring
    linarith
  have hδinv : (2 / 15 : ℝ) / δ = 40 * Real.log M / R := by dsimp [δ]; field_simp; ring
  have h36 : (32 * Real.log M + 4) / R ≤ 36 * Real.log M / R :=
    div_le_div_of_nonneg_right (by linarith) hR.le
  have hpos_contra : 4 * Real.log M / R ≤ 0 := by
    have hdiff : (3 + 1 / 5 : ℝ) / δ - (10 / 3 : ℝ) / δ = -((2 / 15 : ℝ) / δ) := by ring
    have hdiff2 : 40 * Real.log M / R - 36 * Real.log M / R = 4 * Real.log M / R := by ring
    linarith
  have hpos : 0 < 4 * Real.log M / R := by positivity
  linarith

/-- **Real-Quadratic Small-`|t|` Non-Real Zero Exclusion**:
For a conjugate-symmetric `L₁` (`L₁ (conj z) = conj (L₁ z)`) with `Re((L₀'/L₀ + L₁'/L₁)(s₀)) ≤ 0`,
rules out ALL non-real zeros `β + I * t` with `0 < |t| ≤ R / (200 * log M)` and
`1 - R / (200 * log M) ≤ β ≤ 1` via the 2-zero Landau–Blaschke bound on `(z - 1) * L₀ z * L₁ z`. -/
theorem at_zero_free_real_quad_small_t {L₀ L₁ : ℂ → ℂ} {R M t β : ℝ} {s₀ : ℂ}
    (hR : 0 < R) (hM : Real.exp 1 ≤ M)
    (ht0 : t ≠ 0) (ht_hi : |t| ≤ R / (200 * Real.log M))
    (hβ_lo : 1 - R / (200 * Real.log M) ≤ β) (hβ_hi : β ≤ 1)
    (hs₀ : s₀ = ((1 + R / (40 * Real.log M) : ℝ) : ℂ))
    (hL0_F : DiffContOnCl ℂ (fun z => (z - 1) * L₀ z) (Metric.ball s₀ R))
    (hL0_at : DifferentiableAt ℂ L₀ s₀) (hL0_ne : L₀ s₀ ≠ 0)
    (hL0_b : ∀ z ∈ Metric.closedBall s₀ R, ‖(z - 1) * L₀ z‖ ≤ M * ‖(s₀ - 1) * L₀ s₀‖)
    (hL0_z : ∀ w ∈ Metric.closedBall s₀ (R / 2), (w - 1) * L₀ w = 0 → w.re ≤ 1)
    (hL1 : DiffContOnCl ℂ L₁ (Metric.ball s₀ R))
    (hL1_ne : L₁ s₀ ≠ 0)
    (hL1_b : ∀ z ∈ Metric.closedBall s₀ R, ‖L₁ z‖ ≤ M * ‖L₁ s₀‖)
    (hL1_z : ∀ w ∈ Metric.closedBall s₀ (R / 2), L₁ w = 0 → w.re ≤ 1)
    (hL1_conj : ∀ z : ℂ, L₁ (starRingEnd ℂ z) = starRingEnd ℂ (L₁ z))
    (hnonneg : (deriv L₀ s₀ / L₀ s₀ + deriv L₁ s₀ / L₁ s₀).re ≤ 0) :
    L₁ ((β : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  intro hzero
  have hlog1 : 1 ≤ Real.log M := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos 1) hM
  have hM1 : 1 ≤ M := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hM
  set δ : ℝ := R / (40 * Real.log M)
  have hδ : 0 < δ := by positivity
  have hs0_re : s₀.re = 1 + δ := by rw [hs₀, Complex.ofReal_re]
  have hs0_im : s₀.im = 0 := by rw [hs₀, Complex.ofReal_im]
  have hs0_ne1 : s₀ ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hs0_re] at this; linarith
  let F : ℂ → ℂ := fun z => ((z - 1) * L₀ z) * L₁ z
  have hF_dc : DiffContOnCl ℂ F (Metric.ball s₀ R) :=
    ⟨hL0_F.differentiableOn.mul hL1.differentiableOn, hL0_F.continuousOn.mul hL1.continuousOn⟩
  have hFs0 : F s₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hs0_ne1) hL0_ne) hL1_ne
  have hF_b : ∀ z ∈ Metric.closedBall s₀ R, ‖F z‖ ≤ M ^ 2 * ‖F s₀‖ := by
    intro z hz
    dsimp [F]
    calc ‖((z - 1) * L₀ z) * L₁ z‖
        = ‖(z - 1) * L₀ z‖ * ‖L₁ z‖ := norm_mul _ _
      _ ≤ (M * ‖(s₀ - 1) * L₀ s₀‖) * (M * ‖L₁ s₀‖) :=
          mul_le_mul (hL0_b z hz) (hL1_b z hz) (norm_nonneg _) (by positivity)
      _ = M ^ 2 * (‖(s₀ - 1) * L₀ s₀‖ * ‖L₁ s₀‖) := by ring
      _ = M ^ 2 * ‖((s₀ - 1) * L₀ s₀) * L₁ s₀‖ := by rw [← norm_mul ((s₀ - 1) * L₀ s₀) (L₁ s₀)]
  have hF_z : ∀ w ∈ Metric.closedBall s₀ (R / 2), F w = 0 → w.re ≤ s₀.re := by
    intro w hw hFw
    rcases mul_eq_zero.mp hFw with h0 | h1
    · exact (hL0_z w hw h0).trans (by linarith [hs0_re])
    · exact (hL1_z w hw h1).trans (by linarith [hs0_re])
  set ρ₁ : ℂ := (β : ℂ) + (t : ℂ) * Complex.I
  set ρ₂ : ℂ := (β : ℂ) - (t : ℂ) * Complex.I
  have hρ2_conj : ρ₂ = starRingEnd ℂ ρ₁ := by
    apply Complex.ext <;> simp [ρ₁, ρ₂]
  have hzero2 : L₁ ρ₂ = 0 := by
    rw [hρ2_conj, hL1_conj, hzero, map_zero]
  have hFρ1 : F ρ₁ = 0 := by simp [F, hzero]
  have hFρ2 : F ρ₂ = 0 := by simp [F, hzero2]
  have hne12 : ρ₁ ≠ ρ₂ := by
    intro h
    have him := congrArg Complex.im h
    simp [ρ₁, ρ₂] at him
    exact ht0 (by linarith)
  have hgap_lo : δ ≤ 1 + δ - β := by linarith
  have hgap_hi : 1 + δ - β ≤ (6 / 5 : ℝ) * δ := by
    have : R / (200 * Real.log M) = δ / 5 := by dsimp [δ]; ring
    linarith
  have ht_δ : |t| ≤ δ / 5 := by
    have : R / (200 * Real.log M) = δ / 5 := by dsimp [δ]; ring
    linarith
  have hnorm_ρ : ∀ sgn : ℝ, |sgn| = 1 →
      ‖((β : ℂ) + ((sgn * t : ℝ) : ℂ) * Complex.I) - s₀‖ ≤ R / 2 := by
    intro sgn hsgn
    have hsq : ‖((β : ℂ) + ((sgn * t : ℝ) : ℂ) * Complex.I) - s₀‖ ^ 2 =
        (1 + δ - β) ^ 2 + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, hs0_re, hs0_im]
      have hs2 : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
      nlinarith
    have hδ_le : δ ≤ R / 40 := by
      dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hle_sq : (1 + δ - β) ^ 2 + t ^ 2 ≤ (R / 2) ^ 2 := by
      have ht2 : t ^ 2 ≤ (δ / 5) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht_δ 2
      have hg2 : (1 + δ - β) ^ 2 ≤ ((6 / 5 : ℝ) * δ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hgap_hi 2
      nlinarith
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by linarith) (by linarith)
  have hρ1_mem : ρ₁ ∈ Metric.closedBall s₀ (R / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa [ρ₁] using hnorm_ρ 1 (by norm_num)
  have hρ2_mem : ρ₂ ∈ Metric.closedBall s₀ (R / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have : ρ₂ = (β : ℂ) + (((-1 : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [ρ₂]
    rw [this]
    exact hnorm_ρ (-1) (by norm_num)
  have h2z := at_landau_re_logderiv_ge_two_zeros hR (one_le_pow₀ hM1) hF_dc hFs0 hF_b hF_z
    hρ1_mem hFρ1 hρ2_mem hFρ2 hne12
  -- Compute Re(deriv F s₀ / F s₀) ≤ 1 / δ
  have hL1_at : DifferentiableAt ℂ L₁ s₀ :=
    hL1.differentiableOn.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
  have hF_logder : (deriv F s₀ / F s₀).re ≤ 1 / δ := by
    have hder0 : HasDerivAt (fun z => (z - 1) * L₀ z) (1 * L₀ s₀ + (s₀ - 1) * deriv L₀ s₀) s₀ :=
      ((hasDerivAt_id s₀).sub_const 1).mul hL0_at.hasDerivAt
    have hderF : HasDerivAt F
        ((1 * L₀ s₀ + (s₀ - 1) * deriv L₀ s₀) * L₁ s₀ +
         ((s₀ - 1) * L₀ s₀) * deriv L₁ s₀) s₀ :=
      hder0.mul hL1_at.hasDerivAt
    have hlog_eq : deriv F s₀ / F s₀ =
        1 / (s₀ - 1) + (deriv L₀ s₀ / L₀ s₀ + deriv L₁ s₀ / L₁ s₀) := by
      rw [hderF.deriv]
      dsimp [F]
      have h1 : s₀ - 1 ≠ 0 := sub_ne_zero.mpr hs0_ne1
      field_simp; ring
    have h1re : (1 / (s₀ - 1)).re = 1 / δ := by
      have hsub : s₀ - 1 = (δ : ℂ) := by rw [hs₀]; simp [δ]
      rw [hsub, show (1 : ℂ) / (δ : ℂ) = ((1 / δ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    rw [hlog_eq, Complex.add_re, h1re]
    linarith
  -- Compute Re(1/(s₀ - ρ₁)) + Re(1/(s₀ - ρ₂)) ≥ (50 / 37) / δ
  have hre_pair : (50 / 37 : ℝ) / δ ≤ (1 / (s₀ - ρ₁)).re + (1 / (s₀ - ρ₂)).re := by
    have hre1 : (1 / (s₀ - ρ₁)).re = (1 + δ - β) / ((1 + δ - β) ^ 2 + t ^ 2) := by
      rw [one_div, Complex.inv_re, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, hs0_re, hs0_im, ρ₁]
      ring
    have hre2 : (1 / (s₀ - ρ₂)).re = (1 + δ - β) / ((1 + δ - β) ^ 2 + t ^ 2) := by
      rw [one_div, Complex.inv_re, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, hs0_re, hs0_im, ρ₂]
      ring
    rw [hre1, hre2]
    have hden_le : (1 + δ - β) ^ 2 + t ^ 2 ≤ (37 / 25 : ℝ) * δ ^ 2 := by
      have ht2 : t ^ 2 ≤ (δ / 5) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht_δ 2
      have hg2 : (1 + δ - β) ^ 2 ≤ ((6 / 5 : ℝ) * δ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hgap_hi 2
      nlinarith
    have hden_pos : 0 < (1 + δ - β) ^ 2 + t ^ 2 := by nlinarith
    calc (50 / 37 : ℝ) / δ = 2 * δ / ((37 / 25 : ℝ) * δ ^ 2) := by field_simp; ring
      _ ≤ 2 * (1 + δ - β) / ((1 + δ - β) ^ 2 + t ^ 2) :=
          div_le_div₀ (by linarith) (by linarith) hden_pos hden_le
      _ = (1 + δ - β) / ((1 + δ - β) ^ 2 + t ^ 2) + (1 + δ - β) / ((1 + δ - β) ^ 2 + t ^ 2) := by ring
  -- Combine: (13/37)/δ = (520/37) log M / R > 14 log M / R vs 10 log M / R!
  have hlog_sq : Real.log (M ^ 2) = 2 * Real.log M := by rw [Real.log_pow]; norm_num
  rw [hlog_sq] at h2z
  have h10 : (4 * (2 * Real.log M) + 2) / R ≤ 10 * Real.log M / R :=
    div_le_div_of_nonneg_right (by linarith) hR.le
  have h13 : (13 / 37 : ℝ) / δ = (520 / 37 : ℝ) * Real.log M / R := by dsimp [δ]; field_simp; ring
  have hdiff : (50 / 37 : ℝ) / δ - 1 / δ = (13 / 37 : ℝ) / δ := by ring
  have hcontra : (520 / 37 : ℝ) * Real.log M / R ≤ 10 * Real.log M / R := by linarith
  have hpos : 0 < Real.log M / R := by positivity
  have : (520 / 37 : ℝ) * (Real.log M / R) ≤ 10 * (Real.log M / R) := by
    simpa only [mul_div_assoc] using hcontra
  linarith

/-- **Real-Zero MVT Gap from Lower Bound at `s = 1`**:
If `f` is analytic on `ball 1 r` with `‖f z‖ ≤ B` on `ball 1 r`, `f (β : ℂ) = 0` for
`1 - r / 2 ≤ β ≤ 1`, and `L_lo ≤ ‖f 1‖`, then `L_lo * r / (4 * B) ≤ 1 - β`. -/
theorem at_real_zero_gap_of_lower_bound {f : ℂ → ℂ} {r B L_lo β : ℝ}
    (hr : 0 < r) (hB : 0 < B) (hβ_lo : 1 - r / 2 ≤ β) (hβ_hi : β ≤ 1)
    (hf : DifferentiableOn ℂ f (Metric.ball (1 : ℂ) r))
    (hbound : ∀ z ∈ Metric.ball (1 : ℂ) r, ‖f z‖ ≤ B)
    (hzero : f (β : ℂ) = 0) (hlo : L_lo ≤ ‖f 1‖) :
    L_lo * r / (4 * B) ≤ 1 - β := by
  let g : ℝ → ℂ := fun x => f (x : ℂ)
  have hderiv_bound : ∀ x ∈ Set.Icc β 1, HasDerivWithinAt g (deriv f (x : ℂ)) (Set.Icc β 1) x ∧
      ‖deriv f (x : ℂ)‖ ≤ 4 * B / r := by
    intro x hx
    have hsub : Metric.ball (x : ℂ) (r / 2) ⊆ Metric.ball (1 : ℂ) r := by
      intro w hw
      rw [Metric.mem_ball] at hw ⊢
      have hdx : dist (x : ℂ) (1 : ℂ) ≤ r / 2 := by
        rw [dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hx.2)]
        linarith [hx.1]
      calc dist w (1 : ℂ) ≤ dist w (x : ℂ) + dist (x : ℂ) (1 : ℂ) := dist_triangle _ _ _
        _ < r / 2 + r / 2 := by linarith
        _ = r := by ring
    have hx_ball : (x : ℂ) ∈ Metric.ball (1 : ℂ) r := hsub (Metric.mem_ball_self (by linarith))
    have hf_at : HasDerivAt f (deriv f (x : ℂ)) (x : ℂ) :=
      (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hx_ball)).hasDerivAt
    have hg_at : HasDerivAt g (deriv f (x : ℂ)) x := by
      simpa using hf_at.comp_ofReal
    have hmaps : Set.MapsTo f (Metric.ball (x : ℂ) (r / 2)) (Metric.closedBall (f (x : ℂ)) (2 * B)) := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖f w - f (x : ℂ)‖ ≤ ‖f w‖ + ‖f (x : ℂ)‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hbound w (hsub hw)) (hbound (x : ℂ) hx_ball)
        _ = 2 * B := by ring
    have hd := Complex.norm_deriv_le_div_of_mapsTo_ball (hf.mono hsub) hmaps (by linarith : 0 < r / 2)
    refine ⟨hg_at.hasDerivWithinAt, ?_⟩
    calc ‖deriv f (x : ℂ)‖ ≤ 2 * B / (r / 2) := hd
      _ = 4 * B / r := by field_simp; ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun x => deriv f (x : ℂ)) (s := Set.Icc β 1) (C := 4 * B / r)
    (fun x hx => (hderiv_bound x hx).1) (fun x hx => (hderiv_bound x hx).2)
    (convex_Icc β 1) (Set.left_mem_Icc.mpr hβ_hi) (Set.right_mem_Icc.mpr hβ_hi)
  have hsub_eq : ‖g 1 - g β‖ = ‖f 1‖ := by
    simp [g, hzero]
  rw [hsub_eq, Real.norm_of_nonneg (sub_nonneg.mpr hβ_hi)] at hmvt
  have hle : L_lo ≤ 4 * B / r * (1 - β) := hlo.trans hmvt
  rw [div_le_iff₀ (by positivity : 0 < 4 * B)]
  have hmul := mul_le_mul_of_nonneg_right hle hr.le
  have hrhs : 4 * B / r * (1 - β) * r = (1 - β) * (4 * B) := by field_simp
  linarith

/-! ### Section 4: Strip Logarithmic-Derivative Upper Bounds -/

/-- **Log-Derivative Upper Bound on a Zero-Free Sub-Disc**:
If `f` is analytic on `ball s₀ R`, `‖f w‖ ≤ M * ‖f s₀‖` (`1 ≤ M`), and `f` has NO zeros on
`ball s₀ ρ` (`0 < ρ ≤ R`), then for all `z ∈ closedBall s₀ r` (`0 ≤ r < ρ`),
`‖deriv f z / f z‖ ≤ 8 * ρ * log M / (ρ - r)^2`. -/
theorem at_logderiv_bound_in_strip {f : ℂ → ℂ} {s₀ : ℂ} {R ρ r M : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hr0 : 0 ≤ r) (hrρ : r < ρ) (hM : 1 ≤ M)
    (hf : DifferentiableOn ℂ f (Metric.ball s₀ R))
    (hbound : ∀ z ∈ Metric.ball s₀ R, ‖f z‖ ≤ M * ‖f s₀‖)
    (hnz : ∀ z ∈ Metric.ball s₀ ρ, f z ≠ 0)
    {z : ℂ} (hz : z ∈ Metric.closedBall s₀ r) :
    ‖deriv f z / f z‖ ≤ 8 * ρ * Real.log M / (ρ - r) ^ 2 :=
  at_logderiv_le_of_nonzero hρ hr0 hrρ hM
    (hf.mono (Metric.ball_subset_ball hρR)) hnz
    (fun w hw => hbound w (Metric.ball_subset_ball hρR hw)) hz

/-- **Strip Point Log-Derivative Upper Bound (No Pole)**:
For `s₀ = (1 + δ) + I * t` with `0 < δ`, if `f` is analytic on `ball s₀ (2 * δ)`, bounded by
`M * ‖f s₀‖`, and zero-free on `ball s₀ (2 * δ)`, then for every `σ ∈ [1 - δ / 2, 1 + δ]`,
`‖deriv f (σ + I * t) / f (σ + I * t)‖ ≤ 64 * log M / δ`. -/
theorem at_logderiv_bound_on_strip_point {f : ℂ → ℂ} {δ t σ M : ℝ} {s₀ : ℂ}
    (hδ : 0 < δ) (hM : 1 ≤ M) (hσ_lo : 1 - δ / 2 ≤ σ) (hσ_hi : σ ≤ 1 + δ)
    (hs₀ : s₀ = ((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)
    (hf : DifferentiableOn ℂ f (Metric.ball s₀ (2 * δ)))
    (hbound : ∀ z ∈ Metric.ball s₀ (2 * δ), ‖f z‖ ≤ M * ‖f s₀‖)
    (hnz : ∀ z ∈ Metric.ball s₀ (2 * δ), f z ≠ 0) :
    ‖deriv f ((σ : ℂ) + (t : ℂ) * Complex.I) / f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      64 * Real.log M / δ := by
  have hz_mem : ((σ : ℂ) + (t : ℂ) * Complex.I) ∈ Metric.closedBall s₀ (3 * δ / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : ((σ : ℂ) + (t : ℂ) * Complex.I) - s₀ = ((σ - (1 + δ) : ℝ) : ℂ) := by
      rw [hs₀]; apply Complex.ext <;> simp
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have h1 := at_logderiv_bound_in_strip (by linarith : 0 < 2 * δ) le_rfl
    (by linarith : 0 ≤ 3 * δ / 2) (by linarith : 3 * δ / 2 < 2 * δ) hM hf hbound hnz hz_mem
  calc ‖deriv f ((σ : ℂ) + (t : ℂ) * Complex.I) / f ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ 8 * (2 * δ) * Real.log M / (2 * δ - 3 * δ / 2) ^ 2 := h1
    _ = 64 * Real.log M / δ := by field_simp; ring

/-- **Strip Point Log-Derivative Upper Bound (Simple Pole at `s = 1`)**:
Same as `at_logderiv_bound_on_strip_point` for `F(z) = (z - 1) * f z`, yielding
`‖deriv f z / f z + 1 / (z - 1)‖ ≤ 64 * log M / δ` for `z = σ + I * t ≠ 1`. -/
theorem at_logderiv_bound_on_strip_point_pole {f : ℂ → ℂ} {δ t σ M : ℝ} {s₀ : ℂ}
    (hδ : 0 < δ) (hM : 1 ≤ M) (hσ_lo : 1 - δ / 2 ≤ σ) (hσ_hi : σ ≤ 1 + δ)
    (hz1 : ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 1)
    (hs₀ : s₀ = ((1 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)
    (hF : DifferentiableOn ℂ (fun z => (z - 1) * f z) (Metric.ball s₀ (2 * δ)))
    (hf_at : DifferentiableAt ℂ f ((σ : ℂ) + (t : ℂ) * Complex.I))
    (hbound : ∀ z ∈ Metric.ball s₀ (2 * δ), ‖(z - 1) * f z‖ ≤ M * ‖(s₀ - 1) * f s₀‖)
    (hnz : ∀ z ∈ Metric.ball s₀ (2 * δ), (z - 1) * f z ≠ 0) :
    ‖deriv f ((σ : ℂ) + (t : ℂ) * Complex.I) / f ((σ : ℂ) + (t : ℂ) * Complex.I) +
      1 / (((σ : ℂ) + (t : ℂ) * Complex.I) - 1)‖ ≤ 64 * Real.log M / δ := by
  have h1 := at_logderiv_bound_on_strip_point hδ hM hσ_lo hσ_hi hs₀ hF hbound hnz
  set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hz_ball : z ∈ Metric.ball s₀ (2 * δ) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z - s₀ = ((σ - (1 + δ) : ℝ) : ℂ) := by
      rw [hs₀]; apply Complex.ext <;> simp [z]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hFz : (z - 1) * f z ≠ 0 := hnz z hz_ball
  have hfz : f z ≠ 0 := (mul_ne_zero_iff.mp hFz).2
  have hder : HasDerivAt (fun w => (w - 1) * f w) (1 * f z + (z - 1) * deriv f z) z :=
    ((hasDerivAt_id z).sub_const 1).mul hf_at.hasDerivAt
  have heq : deriv (fun w => (w - 1) * f w) z / ((z - 1) * f z) =
      deriv f z / f z + 1 / (z - 1) := by
    rw [hder.deriv]
    have hne1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    field_simp; ring
  rwa [heq] at h1

end Cyc5Mitsui
