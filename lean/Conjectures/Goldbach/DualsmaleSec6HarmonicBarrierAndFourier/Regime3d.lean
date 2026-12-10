import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Regime3c

noncomputable section
namespace DualSmale.Sec6

open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical Polynomial

/-- Proportional linearization bound `‖σ(z) - N z‖ ≤ (1/10) N ‖z‖` on `B(0, 4 * 10⁻³)`. -/
lemma r3_sigmaCoord_close_linear {d : ℕ} {c : Fin (d - 1) → ℂ} {A_d u₀ : ℂ}
    (S : Sec6SplitData d c A_d u₀) (hk_big : 10 ^ 15 < S.k)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (4 * (10 : ℝ)⁻¹ ^ 3)) :
    ‖sigmaCoord S.α z - (S.N : ℂ) * z‖ ≤ (1 / 10 : ℝ) * (S.N : ℝ) * ‖z‖ := by
  have hN1 : 1 ≤ S.N := by have := S.hN_ge2; omega
  have hN_pos : (0 : ℝ) < (S.N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ne : (S.N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_big : (10 : ℝ) ^ 99 ≤ (S.N : ℝ) := by
    have h1 : (1 / 2 : ℝ) * (d : ℝ) ≤ (S.N : ℝ) := by
      have h2 : (1 / 2 : ℝ) ≤ 1 - 2 * (10 : ℝ)⁻¹ ^ 40 := by norm_num
      exact le_trans (mul_le_mul_of_nonneg_right h2 (by linarith [S.hd_big])) S.hN_ge
    have h3 : (10 : ℝ) ^ 99 ≤ (1 / 2 : ℝ) * (10 : ℝ) ^ 100 := by norm_num
    exact le_trans h3 (le_trans (mul_le_mul_of_nonneg_left S.hd_big (by norm_num)) h1)
  have hz_lt : ‖z‖ < 4 * (10 : ℝ)⁻¹ ^ 3 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hsum_α : ∑ l : Fin S.N, S.α l = (S.N : ℂ) := by
    have h1 := congrArg (fun w : ℂ => (S.N : ℂ) * w) S.hmean
    rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul, mul_one] at h1; exact h1
  -- Step 1: `‖outerLogB S.α z - N z‖ ≤ (1/20) N ‖z‖`:
  have hlogB_diff : ‖outerLogB S.α z - (S.N : ℂ) * z‖ ≤ (1 / 20 : ℝ) * (S.N : ℝ) * ‖z‖ := by
    have hrew : outerLogB S.α z - (S.N : ℂ) * z =
        ∑ l : Fin S.N, (-Complex.log (1 - S.α l * z) - S.α l * z) := by
      unfold outerLogB
      rw [← hsum_α, Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [hrew]
    have hterm : ∀ l : Fin S.N, ‖-Complex.log (1 - S.α l * z) - S.α l * z‖ ≤ (1 / 20 : ℝ) * ‖z‖ := by
      intro l
      have hu : ‖S.α l * z‖ ≤ 1 / 2 := by
        rw [norm_mul]
        have h3 := S.hα_bdd l
        have h4 : (3 : ℝ) * (4 * (10 : ℝ)⁻¹ ^ 3) ≤ 1 / 2 := by norm_num
        have hm := mul_le_mul h3 hz_lt.le (norm_nonneg z) (by norm_num)
        linarith only [hm, h4]
      have hcub := r3_log_one_sub_cubic hu
      have htri : ‖-Complex.log (1 - S.α l * z) - S.α l * z‖ ≤ ‖S.α l * z‖ ^ 2 / 2 + ‖S.α l * z‖ ^ 3 := by
        have hid : -Complex.log (1 - S.α l * z) - S.α l * z =
            (-Complex.log (1 - S.α l * z) - S.α l * z - (S.α l * z) ^ 2 / 2) + (S.α l * z) ^ 2 / 2 := by ring
        rw [hid]
        have h1 := norm_add_le (-Complex.log (1 - S.α l * z) - S.α l * z - (S.α l * z) ^ 2 / 2) ((S.α l * z) ^ 2 / 2)
        have h2 : ‖(S.α l * z) ^ 2 / 2‖ = ‖S.α l * z‖ ^ 2 / 2 := by rw [norm_div, norm_pow, Complex.norm_ofNat]
        rw [h2] at h1; linarith only [h1, hcub]
      have hsq : ‖S.α l * z‖ ^ 2 / 2 + ‖S.α l * z‖ ^ 3 ≤ ‖S.α l * z‖ ^ 2 := by
        nlinarith only [hu, sq_nonneg ‖S.α l * z‖, norm_nonneg (S.α l * z)]
      have h9 : ‖S.α l * z‖ ^ 2 ≤ 9 * ‖z‖ ^ 2 := by
        rw [norm_mul, mul_pow]
        have h3 : ‖S.α l‖ ^ 2 ≤ 9 := by nlinarith only [S.hα_bdd l, norm_nonneg (S.α l)]
        exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      have hlin : 9 * ‖z‖ ^ 2 ≤ (1 / 20 : ℝ) * ‖z‖ := by
        have h9z : 9 * ‖z‖ ≤ 1 / 20 := by
          have : (9 : ℝ) * (4 * (10 : ℝ)⁻¹ ^ 3) ≤ 1 / 20 := by norm_num
          linarith only [hz_lt, this]
        nlinarith only [h9z, norm_nonneg z]
      linarith only [htri, hsq, h9, hlin]
    calc ‖∑ l : Fin S.N, (-Complex.log (1 - S.α l * z) - S.α l * z)‖
        ≤ ∑ l : Fin S.N, ‖-Complex.log (1 - S.α l * z) - S.α l * z‖ := norm_sum_le _ _
      _ ≤ ∑ _l : Fin S.N, (1 / 20 : ℝ) * ‖z‖ := Finset.sum_le_sum (fun l _ => hterm l)
      _ = (1 / 20 : ℝ) * (S.N : ℝ) * ‖z‖ := by simp; ring
  -- Step 2: `‖Complex.log (outerNu S.α z / N)‖ ≤ (1/20) N ‖z‖`:
  have hlogNu : ‖Complex.log (outerNu S.α z / (S.N : ℂ))‖ ≤ (1 / 20 : ℝ) * (S.N : ℝ) * ‖z‖ := by
    have hnu_sub : ‖outerNu S.α z / (S.N : ℂ) - 1‖ ≤ 18 * ‖z‖ := by
      have hrew : outerNu S.α z / (S.N : ℂ) - 1 =
          ((S.N : ℂ)⁻¹) * ∑ l : Fin S.N, (S.α l ^ 2 * z) / (1 - S.α l * z) := by
        unfold outerNu
        calc (∑ l : Fin S.N, S.α l / (1 - S.α l * z)) / (S.N : ℂ) - 1
            = (S.N : ℂ)⁻¹ * (∑ l : Fin S.N, S.α l / (1 - S.α l * z)) - (S.N : ℂ)⁻¹ * (∑ l : Fin S.N, S.α l) := by
              rw [div_eq_inv_mul, hsum_α, inv_mul_cancel₀ hN_ne]
          _ = (S.N : ℂ)⁻¹ * ∑ l : Fin S.N, (S.α l / (1 - S.α l * z) - S.α l) := by
              rw [← mul_sub, ← Finset.sum_sub_distrib]
          _ = (S.N : ℂ)⁻¹ * ∑ l : Fin S.N, (S.α l ^ 2 * z) / (1 - S.α l * z) := by
              congr 1; refine Finset.sum_congr rfl (fun l _ => ?_)
              have hne : 1 - S.α l * z ≠ 0 := by
                intro h0
                have h1 : ‖S.α l * z‖ = 1 := by
                  have := sub_eq_zero.mp h0; rw [← this, norm_one]
                rw [norm_mul] at h1
                have hm := mul_le_mul (S.hα_bdd l) hz_lt.le (norm_nonneg z) (by norm_num)
                have hc : (3 : ℝ) * (4 * (10 : ℝ)⁻¹ ^ 3) < 1 := by norm_num
                linarith only [h1, hm, hc]
              field_simp [hne]; ring
      rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
      have hterm : ∀ l : Fin S.N, ‖(S.α l ^ 2 * z) / (1 - S.α l * z)‖ ≤ 18 * ‖z‖ := by
        intro l
        have hden : (1 / 2 : ℝ) ≤ ‖1 - S.α l * z‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) (S.α l * z)
          rw [norm_one, norm_mul] at htri
          have hm := mul_le_mul (S.hα_bdd l) hz_lt.le (norm_nonneg z) (by norm_num)
          have hc : (3 : ℝ) * (4 * (10 : ℝ)⁻¹ ^ 3) ≤ 1 / 2 := by norm_num
          linarith only [htri, hm, hc]
        rw [norm_div, norm_mul, norm_pow]
        have hnum : ‖S.α l‖ ^ 2 * ‖z‖ ≤ 9 * ‖z‖ :=
          mul_le_mul_of_nonneg_right (by nlinarith only [S.hα_bdd l, norm_nonneg (S.α l)]) (norm_nonneg z)
        rw [div_le_iff₀ (by linarith only [hden])]
        nlinarith only [hden, hnum, norm_nonneg z]
      calc (S.N : ℝ)⁻¹ * ‖∑ l : Fin S.N, (S.α l ^ 2 * z) / (1 - S.α l * z)‖
          ≤ (S.N : ℝ)⁻¹ * ∑ l : Fin S.N, ‖(S.α l ^ 2 * z) / (1 - S.α l * z)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
        _ ≤ (S.N : ℝ)⁻¹ * ∑ _l : Fin S.N, (18 * ‖z‖) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun l _ => hterm l)) (inv_nonneg.mpr hN_pos.le)
        _ = 18 * ‖z‖ := by simp; field_simp [hN_pos.ne']
    set u : ℂ := 1 - outerNu S.α z / (S.N : ℂ)
    have hu_norm : ‖u‖ ≤ 18 * ‖z‖ := by dsimp [u]; rwa [norm_sub_rev]
    have hu_half : ‖u‖ ≤ 1 / 2 := by
      have hc : (18 : ℝ) * (4 * (10 : ℝ)⁻¹ ^ 3) ≤ 1 / 2 := by norm_num
      linarith only [hu_norm, hz_lt, hc]
    have hcub := r3_log_one_sub_cubic hu_half
    have h1u : 1 - u = outerNu S.α z / (S.N : ℂ) := by dsimp [u]; ring
    rw [h1u] at hcub
    have hlog_le : ‖Complex.log (outerNu S.α z / (S.N : ℂ))‖ ≤ 2 * ‖u‖ := by
      have hid : -Complex.log (outerNu S.α z / (S.N : ℂ)) =
          (-Complex.log (outerNu S.α z / (S.N : ℂ)) - u - u ^ 2 / 2) + (u + u ^ 2 / 2) := by ring
      rw [← norm_neg, hid]
      have h1 := norm_add_le (-Complex.log (outerNu S.α z / (S.N : ℂ)) - u - u ^ 2 / 2) (u + u ^ 2 / 2)
      have h2 : ‖u + u ^ 2 / 2‖ ≤ ‖u‖ + ‖u‖ ^ 2 / 2 :=
        (norm_add_le _ _).trans (by rw [norm_div, norm_pow, Complex.norm_ofNat])
      nlinarith only [h1, h2, hcub, hu_half, norm_nonneg u]
    have h36 : (36 : ℝ) ≤ (1 / 20 : ℝ) * (S.N : ℝ) := by
      have h1 : (720 : ℝ) ≤ (10 : ℝ) ^ 99 := by norm_num
      linarith only [h1, hN_big]
    calc ‖Complex.log (outerNu S.α z / (S.N : ℂ))‖
        ≤ 2 * (18 * ‖z‖) := hlog_le.trans (by linarith only [hu_norm])
      _ = 36 * ‖z‖ := by ring
      _ ≤ ((1 / 20 : ℝ) * (S.N : ℝ)) * ‖z‖ := mul_le_mul_of_nonneg_right h36 (norm_nonneg z)
      _ = (1 / 20 : ℝ) * (S.N : ℝ) * ‖z‖ := by ring
  unfold sigmaCoord
  have hid : outerLogB S.α z + Complex.log (outerNu S.α z / (S.N : ℂ)) - (S.N : ℂ) * z =
      (outerLogB S.α z - (S.N : ℂ) * z) + Complex.log (outerNu S.α z / (S.N : ℂ)) := by ring
  rw [hid]
  exact (norm_add_le _ _).trans (by linarith only [hlogB_diff, hlogNu])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Master constructor of `Regime3Setup` for `k > 10^15`. -/
theorem build_regime3_setup {d : ℕ} {c : Fin (d - 1) → ℂ} {A_d u₀ : ℂ}
    (S : Sec6SplitData d c A_d u₀) (hk_big : 10 ^ 15 < S.k)
    (hA : ‖A_d‖ = 1)
    (happrox : ∀ z : ℂ, ‖z‖ ≤ 4 * (4 * Real.exp (8 * (10 : ℝ) ^ 16)) →
      ‖normalizedEval d c z - A_d * (1 - Complex.exp (-z / A_d))‖ ≤
        (10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * (4 * Real.exp (8 * (10 : ℝ) ^ 16)))) :
    Nonempty (Regime3Setup d c A_d u₀) := by
  have hd2 : 2 ≤ d := by have := S.hN_ge2; have := S.hNk; omega
  have hN1 : 1 ≤ S.N := by have := S.hN_ge2; omega
  have hk1 : 1 ≤ S.k := by omega
  have hN_le_d : (S.N : ℝ) ≤ (d : ℝ) := by have := S.hNk; exact_mod_cast (show S.N ≤ d by omega)
  obtain ⟨hk_pos, hN_pos, _, hkN_le, hlog_ge1, hkN_log1, _,
    hρin_pos, h1e7ρin_lt_R1h, _, _, _, _⟩ :=
    r3_scale_arith S.hd_big hk_big S.hk_le S.hN_ge hN_le_d
  have hkN_pos : (0 : ℝ) < (S.k : ℝ) / (S.N : ℝ) := div_pos hk_pos hN_pos
  have hN_ne : (S.N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hA_ne : A_d ≠ 0 := norm_pos_iff.mp (by rw [hA]; norm_num)
  have hN_big : (10 : ℝ) ^ 99 ≤ (S.N : ℝ) := by
    have h1 : (1 / 2 : ℝ) * (d : ℝ) ≤ (S.N : ℝ) := by
      have h2 : (1 / 2 : ℝ) ≤ 1 - 2 * (10 : ℝ)⁻¹ ^ 40 := by norm_num
      exact le_trans (mul_le_mul_of_nonneg_right h2 (by linarith [S.hd_big])) S.hN_ge
    have h3 : (10 : ℝ) ^ 99 ≤ (1 / 2 : ℝ) * (10 : ℝ) ^ 100 := by norm_num
    exact le_trans h3 (le_trans (mul_le_mul_of_nonneg_left S.hd_big (by norm_num)) h1)
  set A₀ : ℝ := 3
  set h₀ : ℝ := (10 : ℝ)⁻¹ ^ 3
  set R₀ : ℝ := h₀ * (S.N : ℝ) / 200
  set R₁ : ℝ := (10 : ℝ)⁻¹ ^ 9 * (S.N : ℝ)
  set ρ_in : ℝ := (10 : ℝ) ^ 10 * (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))
  have hh₀_pos : 0 < h₀ := by dsimp [h₀]; norm_num
  have hR₁_pos : 0 < R₁ := by dsimp [R₁]; positivity
  have hR0_pos : 0 < R₀ := by dsimp [R₀]; positivity
  have hR1_pos : 0 < R₁ := hR₁_pos
  have hρin_lt_R1 : ρ_in < R₁ := by
    have h1 : ρ_in ≤ (10 : ℝ) ^ 7 * ρ_in := by
      have hc : (1 : ℝ) ≤ (10 : ℝ) ^ 7 := by norm_num
      nlinarith only [hc, hρin_pos]
    linarith only [h1, h1e7ρin_lt_R1h, hR1_pos]
  have h64R1_lt_R0 : 64 * R₁ < R₀ := by
    dsimp [R₁, R₀, h₀]
    have hc : 64 * (10 : ℝ)⁻¹ ^ 9 < (10 : ℝ)⁻¹ ^ 3 / 200 := by norm_num
    have hm := mul_lt_mul_of_pos_right hc hN_pos
    linarith only [hm]
  have hh₀_le : h₀ ≤ 1 / (64 * A₀ ^ 2) := by dsimp [h₀, A₀]; norm_num
  have hN_ge_A₀ : 16 * A₀ ^ 2 ≤ (S.N : ℝ) := by
    have h1 : (144 : ℝ) ≤ (10 : ℝ) ^ 99 := by norm_num
    dsimp [A₀]; linarith only [h1, hN_big]
  have hv_le_quarter : ((S.N : ℝ)⁻¹) * ∑ l : Fin S.N, ‖S.α l - 1‖ ^ 2 ≤ 1 / 4 := by
    have hc : (10 : ℝ)⁻¹ ^ 19 ≤ 1 / 4 := by norm_num
    exact S.hv_le.trans hc
  have hvc_le : ‖((S.N : ℂ)⁻¹) * ∑ l : Fin S.N, (S.α l - 1) ^ 2‖ ≤ 1 / 2 := by
    calc ‖((S.N : ℂ)⁻¹) * ∑ l : Fin S.N, (S.α l - 1) ^ 2‖
        = (S.N : ℝ)⁻¹ * ‖∑ l : Fin S.N, (S.α l - 1) ^ 2‖ := by rw [norm_mul, norm_inv, Complex.norm_natCast]
      _ ≤ (S.N : ℝ)⁻¹ * ∑ l : Fin S.N, ‖(S.α l - 1) ^ 2‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
      _ = (S.N : ℝ)⁻¹ * ∑ l : Fin S.N, ‖S.α l - 1‖ ^ 2 := by simp_rw [norm_pow]
      _ ≤ 1 / 2 := S.hv_le.trans (by norm_num)
  -- Step 1: Construct `β`, `Z`, and `hnonsmall_re`:
  obtain ⟨β, Z, hβ_le1, hZ_ne, hZ_eq, hZ_lo, hZ_hi, hlam_close, hβ_quad_val, hnonsmall_re⟩ :=
    r3_build_beta_Z S hk_big hA
  -- Step 2: Construct `zMap` via `sigmaCoord_univalent_inverse`:
  obtain ⟨hσ0, hσ_d0, hσ_diff, hσ_prop, zMap, hzMap_0, hzMap_diff, hzMap_spec, hzMap_bilip, hzMap_left_inv⟩ :=
    sigmaCoord_univalent_inverse (by dsimp [A₀]; norm_num) hh₀_pos hh₀_le hN_ge_A₀ S.α S.hmean S.hα_bdd hvc_le
  have hzMap_inj : InjOn zMap (Metric.ball 0 (2 * h₀ * (S.N : ℝ))) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have h1 := (hzMap_bilip s₁ hs₁ s₂ hs₂).1
    rw [heq, sub_self, norm_zero] at h1
    have h0 : ‖s₁ - s₂‖ ≤ 0 := by
      have hp : (0 : ℝ) < 1 / (2 * (S.N : ℝ)) := by positivity
      nlinarith only [h1, hp, norm_nonneg (s₁ - s₂)]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  have hzMap_dne : ∀ s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (S.N : ℝ)), deriv zMap s ≠ 0 := by
    intro s hs
    have h1 := (hzMap_spec s hs).2.2.2.2.1
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h1)
  have hσ_d0_ne : deriv (sigmaCoord S.α) 0 ≠ 0 := by
    have h1 := (hσ_prop 0 (Metric.mem_ball_self (by positivity))).2.1
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h1)
  have hZ_ratio_sq : 1 + (199 / 100 : ℝ) * ((S.k : ℝ) / (S.N : ℝ)) ≤
      ‖Z‖ ^ 2 / ‖deriv (sigmaCoord S.α) 0‖ ^ 2 := by
    have hσ0_hi : ‖deriv (sigmaCoord S.α) 0‖ ≤ (S.N : ℝ) + 2 := by
      rw [hσ_d0]
      calc ‖(S.N : ℂ) + 1 + ((S.N : ℂ)⁻¹) * ∑ l : Fin S.N, (S.α l - 1) ^ 2‖
          ≤ ‖(S.N : ℂ) + 1‖ + ‖((S.N : ℂ)⁻¹) * ∑ l : Fin S.N, (S.α l - 1) ^ 2‖ := norm_add_le _ _
        _ ≤ ((S.N : ℝ) + 1) + 1 / 2 := add_le_add
            ((norm_add_le _ _).trans (by rw [Complex.norm_natCast, norm_one])) hvc_le
        _ ≤ (S.N : ℝ) + 2 := by linarith
    have hk_ge_1e15 : (10 : ℝ) ^ 15 ≤ (S.k : ℝ) := by exact_mod_cast hk_big.le
    have hrat : 1 + (999 / 1000 : ℝ) * ((S.k : ℝ) / (S.N : ℝ)) ≤ ‖Z‖ / ‖deriv (sigmaCoord S.α) 0‖ := by
      have hσ_pos : 0 < ‖deriv (sigmaCoord S.α) 0‖ := norm_pos_iff.mpr hσ_d0_ne
      rw [le_div_iff₀ hσ_pos]
      have hZ_lo' : (S.N : ℝ) + (S.k : ℝ) + 1 ≤ ‖Z‖ := by
        have : ((S.N + S.k + 1 : ℕ) : ℝ) = (S.N : ℝ) + (S.k : ℝ) + 1 := by push_cast; ring
        rwa [this] at hZ_lo
      have hmul := mul_le_mul_of_nonneg_left hσ0_hi (show (0 : ℝ) ≤ 1 + (999 / 1000 : ℝ) * ((S.k : ℝ) / (S.N : ℝ)) by positivity)
      have hexp : (1 + (999 / 1000 : ℝ) * ((S.k : ℝ) / (S.N : ℝ))) * ((S.N : ℝ) + 2) =
          (S.N : ℝ) + 2 + (999 / 1000 : ℝ) * (S.k : ℝ) + (1998 / 1000 : ℝ) * ((S.k : ℝ) / (S.N : ℝ)) := by
        field_simp [hN_pos.ne']; ring
      rw [hexp] at hmul
      have hsmall : (1998 / 1000 : ℝ) * ((S.k : ℝ) / (S.N : ℝ)) ≤ 1 := by
        have hc : (1998 / 1000 : ℝ) * (2 * (10 : ℝ)⁻¹ ^ 40) ≤ 1 := by norm_num
        exact (mul_le_mul_of_nonneg_left hkN_le (by norm_num)).trans hc
      have hgap : (2 : ℝ) + 1 ≤ (1 / 1000 : ℝ) * (S.k : ℝ) := by
        have hc : (3000 : ℝ) ≤ (10 : ℝ) ^ 15 := by norm_num
        linarith only [hc, hk_ge_1e15]
      linarith only [hmul, hZ_lo', hsmall, hgap]
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + (999 / 1000 : ℝ) * ((S.k : ℝ) / (S.N : ℝ))) hrat 2
    rw [div_pow] at hsq
    have h199 : 1 + (199 / 100 : ℝ) * ((S.k : ℝ) / (S.N : ℝ)) ≤ (1 + (999 / 1000 : ℝ) * ((S.k : ℝ) / (S.N : ℝ))) ^ 2 := by
      nlinarith only [hkN_pos, sq_nonneg ((S.k : ℝ) / (S.N : ℝ))]
    exact h199.trans hsq
  -- Step 3: Polynomial representations `F_poly` and `E_poly`:
  let F_poly : ℂ[X] := Polynomial.C (1 : ℂ) -
    Polynomial.C (Z * S.μ₁) * (criticalPolynomial c).comp (Polynomial.C S.μ₁⁻¹ * Polynomial.X)
  let E_poly : ℂ[X] := ∏ i : Fin S.k, (1 - Polynomial.C (S.x i)⁻¹ * Polynomial.X)
  have hF_eq : ∀ z : ℂ, F_poly.eval z = Z * (factoredAntideriv S.α S.x β - factoredAntideriv S.α S.x z) := by
    intro z
    dsimp [F_poly]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_X, eval_criticalPolynomial hd2 c]
    have hdiv : S.μ₁⁻¹ * z = z / S.μ₁ := by rw [div_eq_inv_mul]
    rw [hdiv, mul_assoc, ← S.hG_eq z, mul_sub, hZ_eq, inv_mul_cancel₀ (by
      intro h0; apply hZ_ne; rw [hZ_eq, h0, inv_zero])]
  have hE_eq : ∀ z : ℂ, E_poly.eval z = innerProd S.x z := by
    intro z
    dsimp [E_poly]; unfold innerProd
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp [div_eq_inv_mul]
  have hF0 : F_poly.eval 0 = 1 := by
    rw [hF_eq 0]
    have hG0 : factoredAntideriv S.α S.x 0 = 0 := by unfold factoredAntideriv; simp
    rw [hG0, sub_zero, hZ_eq, inv_mul_cancel₀ (fun h0 => hZ_ne (by rw [hZ_eq, h0, inv_zero]))]
  have hF_ne : F_poly ≠ 0 := fun h0 => by rw [h0, Polynomial.eval_zero] at hF0; exact zero_ne_one hF0
  have hE_ne : E_poly ≠ 0 := fun h0 => by
    have hE0 : E_poly.eval 0 = 1 := by rw [hE_eq 0]; unfold innerProd; simp
    rw [h0, Polynomial.eval_zero] at hE0; exact zero_ne_one hE0
  -- Step 4: Derivative of `F_s := F_poly ∘ zMap` and critical-point / simple-zero bounds on `B(0, R₀)`:
  have hFs_deriv : ∀ s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (S.N : ℝ)),
      HasDerivAt (fun w => F_poly.eval (zMap w))
        (-Z * outerProd S.α (zMap s) * innerProd S.x (zMap s) * deriv zMap s) s := by
    intro s hs
    have hz_d : HasDerivAt zMap (deriv zMap s) s :=
      (hzMap_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hs)).hasDerivAt
    have hF_d : HasDerivAt (fun z => F_poly.eval z) (-Z * outerProd S.α (zMap s) * innerProd S.x (zMap s)) (zMap s) := by
      have hG_d := (factoredAntideriv_hasDerivAt S.α S.x (zMap s)).2
      have h1 := ((hasDerivAt_const (zMap s) (factoredAntideriv S.α S.x β)).fun_sub hG_d).const_mul Z
      have heq : (fun z => F_poly.eval z) = fun z => Z * (factoredAntideriv S.α S.x β - factoredAntideriv S.α S.x z) :=
        funext hF_eq
      rw [heq]; convert h1 using 1; ring
    simpa [Function.comp_def] using hF_d.comp s hz_d
  have hcrit_F : ∀ s ∈ Metric.ball (0 : ℂ) R₀, deriv (fun w => F_poly.eval (zMap w)) s = 0 →
      0 < ‖zMap s‖ ∧ ‖zMap s‖ ≤ 1 / 10 ∧ ‖F_poly.eval (zMap s) - 1‖ ≤ (11 / 10 : ℝ) * ‖zMap s‖ := by
    intro s hs hd0
    have hs_big : s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (S.N : ℝ)) :=
      Metric.ball_subset_ball (by dsimp [R₀]; linarith [mul_pos hh₀_pos hN_pos]) hs
    have hd_eq := (hFs_deriv s hs_big).deriv
    rw [hd_eq] at hd0
    have hB_ne : outerProd S.α (zMap s) ≠ 0 := by
      unfold outerProd
      refine Finset.prod_ne_zero_iff.mpr (fun l _ h0 => ?_)
      have h1 : ‖S.α l * zMap s‖ = 1 := by have := sub_eq_zero.mp h0; rw [← this, norm_one]
      have hz4 : ‖zMap s‖ < 4 * h₀ := by simpa [Metric.mem_ball, dist_zero_right] using (hzMap_spec s hs_big).1
      rw [norm_mul] at h1
      have hm := mul_le_mul (S.hα_bdd l) hz4.le (norm_nonneg _) (by norm_num)
      have hc : (3 : ℝ) * (4 * (10 : ℝ)⁻¹ ^ 3) < 1 := by norm_num
      dsimp [h₀] at hm; linarith only [h1, hm, hc]
    have hE0 : innerProd S.x (zMap s) = 0 := by
      have h1 := (mul_eq_zero.mp hd0).resolve_right (hzMap_dne s hs_big)
      have h2 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (neg_ne_zero.mpr hZ_ne) hB_ne)
      exact h2
    unfold innerProd at hE0
    obtain ⟨i, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hE0
    have hzs_eq : zMap s = S.x i := (div_eq_one_iff_eq (S.hx_ne i)).mp (sub_eq_zero.mp hi0).symm
    have hz_pos : 0 < ‖zMap s‖ := by rw [hzs_eq]; exact norm_pos_iff.mpr (S.hx_ne i)
    have hz_le : ‖zMap s‖ ≤ 1 / 10 := by
      have hz4 : ‖zMap s‖ < 4 * h₀ := by simpa [Metric.mem_ball, dist_zero_right] using (hzMap_spec s hs_big).1
      have hc : 4 * (10 : ℝ)⁻¹ ^ 3 ≤ (1 / 10 : ℝ) := by norm_num
      dsimp [h₀] at hz4; linarith only [hz4, hc]
    have hF_sub : ‖F_poly.eval (zMap s) - 1‖ ≤ (11 / 10 : ℝ) * ‖zMap s‖ := by
      have hrew : F_poly.eval (zMap s) - 1 = -Z * factoredAntideriv S.α S.x (zMap s) := by
        rw [hF_eq, mul_sub, hZ_eq, inv_mul_cancel₀ (fun h0 => hZ_ne (by rw [hZ_eq, h0, inv_zero]))]
        ring
      rw [hrew, norm_mul, norm_neg, hzs_eq]
      have hG_le : ‖factoredAntideriv S.α S.x (S.x i)‖ ≤ ‖S.x i‖ / (S.N : ℝ) := by
        rw [le_div_iff₀ hN_pos, mul_comm]; exact S.hG_inner_weak i
      calc ‖Z‖ * ‖factoredAntideriv S.α S.x (S.x i)‖
          ≤ ((11 / 10 : ℝ) * (S.N : ℝ)) * (‖S.x i‖ / (S.N : ℝ)) :=
            mul_le_mul hZ_hi hG_le (norm_nonneg _) (by positivity)
        _ = (11 / 10 : ℝ) * ‖S.x i‖ := by field_simp [hN_pos.ne']
    exact ⟨hz_pos, hz_le, hF_sub⟩
  have hcrits_g_lt1 : ∀ s ∈ Metric.ball (0 : ℂ) R₀, deriv (fun w => F_poly.eval (zMap w)) s = 0 →
      Real.exp (-1) < ‖F_poly.eval (zMap s)‖ := by
    intro s hs hd0
    obtain ⟨_, hz_le, hF_sub⟩ := hcrit_F s hs hd0
    have hge : (89 / 100 : ℝ) ≤ ‖F_poly.eval (zMap s)‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (F_poly.eval (zMap s))
      rw [norm_one, norm_sub_rev] at h1; linarith only [h1, hF_sub, hz_le]
    have he1 : Real.exp (-1) < 89 / 100 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    linarith only [hge, he1]
  have hzeros_simple : ∀ q ∈ Metric.ball (0 : ℂ) R₀, F_poly.eval (zMap q) = 0 →
      deriv (fun w => F_poly.eval (zMap w)) q ≠ 0 := by
    intro q hq hF0q hd0
    have hgt := hcrits_g_lt1 q hq hd0
    rw [hF0q, norm_zero] at hgt
    linarith [Real.exp_pos (-1 : ℝ)]
  -- Step 5: Apply `lemma_6_2_a_integral_and_L_upper` (covers ALL `‖s‖ ≤ 4 * R₀ = 2 * (h₀ N / 100)`):
  set zMap₀ : ℂ := zMap ((h₀ * (S.N : ℝ) : ℝ) : ℂ)
  have hβ_quad_seg : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      let v : ℝ := ((S.N : ℝ)⁻¹) * ∑ l : Fin S.N, ‖S.α l - 1‖ ^ 2
      quadMajorant S.N v ((1 - (u : ℂ)) * zMap₀ + (u : ℂ) * β) ≤ -(h₀ * (S.N : ℝ) / 2) := by
    intro u hu v
    have hβ_le : quadMajorant S.N v β ≤ -(h₀ * (S.N : ℝ) / 2) := by
      have hc : (10 : ℝ)⁻¹ ^ 3 / 2 ≤ 1 / 36 := by norm_num
      have hm := mul_le_mul_of_nonneg_right hc hN_pos.le
      dsimp [h₀]; linarith only [hβ_quad_val, hm]
    have hz0_le : quadMajorant S.N v zMap₀ ≤ -(h₀ * (S.N : ℝ) / 2) := by
      have hs0_mem : ((h₀ * (S.N : ℝ) : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (2 * h₀ * (S.N : ℝ)) := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith [mul_pos hh₀_pos hN_pos]
      have hz0_ball : zMap₀ ∈ Metric.ball (0 : ℂ) (4 * h₀) := (hzMap_spec _ hs0_mem).1
      have hz0_sig : sigmaCoord S.α zMap₀ = ((h₀ * (S.N : ℝ) : ℝ) : ℂ) := (hzMap_spec _ hs0_mem).2.1
      have hz0_norm : ‖zMap₀‖ ≤ 2 * h₀ := by
        have h1 := (hzMap_spec _ hs0_mem).2.2.1
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
        have hrew : 2 / (S.N : ℝ) * (h₀ * (S.N : ℝ)) = 2 * h₀ := by field_simp [hN_pos.ne']
        rwa [hrew] at h1
      have hlin := r3_sigmaCoord_close_linear S hk_big hz0_ball
      rw [hz0_sig] at hlin
      have hre_ge : (4 / 5 : ℝ) * h₀ ≤ zMap₀.re := by
        have hre_diff := Complex.re_le_norm (((h₀ * (S.N : ℝ) : ℝ) : ℂ) - (S.N : ℂ) * zMap₀)
        rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at hre_diff
        have h1 : h₀ * (S.N : ℝ) - (S.N : ℝ) * zMap₀.re ≤ (1 / 10 : ℝ) * (S.N : ℝ) * (2 * h₀) :=
          hre_diff.trans (hlin.trans (mul_le_mul_of_nonneg_left hz0_norm (by positivity)))
        have h2 : (4 / 5 : ℝ) * h₀ * (S.N : ℝ) ≤ zMap₀.re * (S.N : ℝ) := by linarith only [h1]
        exact le_of_mul_le_mul_right (by linarith only [h2]) hN_pos
      unfold quadMajorant
      have hv_nn : 0 ≤ v := mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h1v : 1 + v ≤ 2 := by linarith only [hv_le_quarter]
      have hz0_sq : ‖zMap₀‖ ^ 2 ≤ 4 * h₀ ^ 2 := by nlinarith only [hz0_norm, norm_nonneg zMap₀, hh₀_pos]
      have hq : (1 + v) * ‖zMap₀‖ ^ 2 / 2 ≤ 4 * h₀ ^ 2 := by
        calc (1 + v) * ‖zMap₀‖ ^ 2 / 2
            ≤ 2 * (4 * h₀ ^ 2) / 2 := div_le_div_of_nonneg_right (mul_le_mul h1v hz0_sq (sq_nonneg _) (by norm_num)) (by norm_num)
          _ = 4 * h₀ ^ 2 := by ring
      have h4h : 4 * h₀ ^ 2 ≤ (3 / 10 : ℝ) * h₀ := by dsimp [h₀]; norm_num
      have hcomb : -zMap₀.re + (1 + v) * ‖zMap₀‖ ^ 2 / 2 ≤ -(h₀ / 2) := by linarith only [hre_ge, hq, h4h]
      have hm := mul_le_mul_of_nonneg_left hcomb hN_pos.le
      linarith only [hm]
    have hv_nn : 0 ≤ v := mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact (quadMajorant_convex_segment hv_nn zMap₀ β hu).trans (max_le hz0_le hβ_le)
  have hLam_small : lambdaCount S.N S.k S.x ((S.N : ℝ) * (4 * h₀ + 1)) ≤ h₀ * (S.N : ℝ) / 12 := by
    have h4h1_pos : 0 < (S.N : ℝ) * (4 * h₀ + 1) := mul_pos hN_pos (by dsimp [h₀]; norm_num)
    have h4h1_le : (S.N : ℝ) * (4 * h₀ + 1) ≤ 2 * (S.N : ℝ) := by
      have hc : 4 * h₀ + 1 ≤ 2 := by dsimp [h₀]; norm_num
      nlinarith only [hc, hN_pos]
    have h1 := r3_lambda_le_klog S hk_big h4h1_pos h4h1_le
    have hm := mul_le_mul_of_nonneg_right hkN_log1 hN_pos.le
    have hrew : (S.k : ℝ) / (S.N : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) * (S.N : ℝ) =
        (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) := by field_simp [hN_pos.ne']
    rw [hrew] at hm
    have hc : 10 * (10 : ℝ)⁻¹ ^ 28 ≤ (10 : ℝ)⁻¹ ^ 3 / 12 := by norm_num
    calc lambdaCount S.N S.k S.x ((S.N : ℝ) * (4 * h₀ + 1))
        ≤ 10 * ((S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))) := by linarith only [h1]
      _ ≤ 10 * ((10 : ℝ)⁻¹ ^ 28 * (S.N : ℝ)) := mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = (10 * (10 : ℝ)⁻¹ ^ 28) * (S.N : ℝ) := by ring
      _ ≤ (h₀ / 12) * (S.N : ℝ) := mul_le_mul_of_nonneg_right hc hN_pos.le
      _ = h₀ * (S.N : ℝ) / 12 := by ring
  have h62a := lemma_6_2_a_integral_and_L_upper hN1 hk1 (by dsimp [A₀]; norm_num) hh₀_pos hh₀_le
    hN_ge_A₀ S.α S.hmean S.hα_bdd hv_le_quarter hvc_le S.x S.hx_ne β Z hZ_ne hβ_le1 zMap₀
    hβ_quad_seg zMap rfl hzMap_diff hzMap_spec hzMap_bilip hLam_small
  -- Universal upper bound on `log ‖F(zMap s)‖ + s.re` for ALL `‖s‖ ≤ 4 * R₀`:
  have hF_tail_small : ∀ s : ℂ, ‖s‖ ≤ 4 * R₀ →
      ‖Z‖ * (1 + 4 * h₀) * Real.exp (-(h₀ * (S.N : ℝ) / 3)) ≤ Real.exp (-s.re) := by
    intro s hs
    have h1 : s.re ≤ 4 * R₀ := (Complex.re_le_norm s).trans hs
    have h2 : 4 * R₀ = h₀ * (S.N : ℝ) / 50 := by dsimp [R₀]; ring
    have hexp_diff : ‖Z‖ * (1 + 4 * h₀) ≤ Real.exp (h₀ * (S.N : ℝ) / 4) := by
      have hZ_bdd : ‖Z‖ * (1 + 4 * h₀) ≤ 2 * (S.N : ℝ) := by
        have hc : (11 / 10 : ℝ) * (1 + 4 * (10 : ℝ)⁻¹ ^ 3) ≤ 2 := by norm_num
        calc ‖Z‖ * (1 + 4 * h₀) ≤ ((11 / 10 : ℝ) * (S.N : ℝ)) * (1 + 4 * h₀) :=
              mul_le_mul_of_nonneg_right hZ_hi (by positivity)
          _ = ((11 / 10 : ℝ) * (1 + 4 * h₀)) * (S.N : ℝ) := by ring
          _ ≤ 2 * (S.N : ℝ) := mul_le_mul_of_nonneg_right hc hN_pos.le
      -- `2 N ≤ exp (h₀ N / 4)` using `exp x ≥ 1 + x + x^2 / 2`? Even simpler: `exp u ≥ u^2 / 2` for `u ≥ 0`!
      have hu : 0 ≤ h₀ * (S.N : ℝ) / 4 := by positivity
      have hu_ge : (10 : ℝ) ^ 90 ≤ h₀ * (S.N : ℝ) / 4 := by
        have hc : (10 : ℝ) ^ 90 ≤ (10 : ℝ)⁻¹ ^ 3 * (10 : ℝ) ^ 99 / 4 := by norm_num
        have hm := mul_le_mul_of_nonneg_left hN_big (show (0 : ℝ) ≤ (10 : ℝ)⁻¹ ^ 3 / 4 by norm_num)
        dsimp [h₀]; linarith only [hc, hm]
      have hexp_sq : (h₀ * (S.N : ℝ) / 4) ^ 2 / 2 ≤ Real.exp (h₀ * (S.N : ℝ) / 4) := by
        have h2e := Real.sum_le_exp_of_nonneg hu 3
        simp [Finset.sum_range_succ, Nat.factorial] at h2e
        linarith only [h2e, hu]
      have h2N_le : 2 * (S.N : ℝ) ≤ (h₀ * (S.N : ℝ) / 4) ^ 2 / 2 := by
        have hcoef : (2 : ℝ) ≤ (h₀ ^ 2 / 32) * (S.N : ℝ) := by
          have hc : (2 : ℝ) ≤ ((10 : ℝ)⁻¹ ^ 3) ^ 2 / 32 * (10 : ℝ) ^ 99 := by norm_num
          have hm := mul_le_mul_of_nonneg_left hN_big (show (0 : ℝ) ≤ ((10 : ℝ)⁻¹ ^ 3) ^ 2 / 32 by positivity)
          dsimp [h₀]; linarith only [hc, hm]
        have hm := mul_le_mul_of_nonneg_right hcoef hN_pos.le
        have hrew : (h₀ ^ 2 / 32) * (S.N : ℝ) * (S.N : ℝ) = (h₀ * (S.N : ℝ) / 4) ^ 2 / 2 := by ring
        linarith only [hm, hrew]
      exact hZ_bdd.trans (h2N_le.trans hexp_sq)
    have h3 : -(h₀ * (S.N : ℝ) / 3) + h₀ * (S.N : ℝ) / 4 ≤ -s.re := by
      have hpos : 0 < h₀ * (S.N : ℝ) := mul_pos hh₀_pos hN_pos
      linarith only [h1, h2, hpos]
    calc ‖Z‖ * (1 + 4 * h₀) * Real.exp (-(h₀ * (S.N : ℝ) / 3))
        ≤ Real.exp (h₀ * (S.N : ℝ) / 4) * Real.exp (-(h₀ * (S.N : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right hexp_diff (Real.exp_pos _).le
      _ = Real.exp (-(h₀ * (S.N : ℝ) / 3) + h₀ * (S.N : ℝ) / 4) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-s.re) := Real.exp_le_exp.mpr h3
  have hF_log_upper_gen : ∀ s : ℂ, ‖s‖ ≤ 4 * R₀ → F_poly.eval (zMap s) ≠ 0 →
      Real.log ‖F_poly.eval (zMap s)‖ + s.re ≤ 2 + lambdaCount S.N S.k S.x (2 * ‖s‖ + 4 * (S.k : ℝ)) := by
    intro s hs hne
    have hs' : ‖s‖ ≤ 2 * (h₀ * (S.N : ℝ) / 100) := by dsimp [R₀] at hs; linarith only [hs]
    obtain ⟨hdiff, _, hImain⟩ := h62a s hs'
    have hZ3 : 3 * ‖Z‖ / (S.N : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hN_pos]; linarith only [hZ_hi, hN_pos]
    have hLam_nn : 0 ≤ lambdaCount S.N S.k S.x (2 * ‖s‖ + 4 * (S.k : ℝ)) := by
      unfold lambdaCount; refine Finset.sum_nonneg (fun i _ => Real.log_nonneg ?_)
      have : 0 ≤ (2 * ‖s‖ + 4 * (S.k : ℝ)) / ((S.N : ℝ) * ‖S.x i‖) := by positivity
      linarith only [this]
    have h1_le_exp : (1 : ℝ) ≤ Real.exp (lambdaCount S.N S.k S.x (2 * ‖s‖ + 4 * (S.k : ℝ))) :=
      Real.one_le_exp hLam_nn
    have hF_le : ‖F_poly.eval (zMap s)‖ ≤ 5 * Real.exp (-s.re + lambdaCount S.N S.k S.x (2 * ‖s‖ + 4 * (S.k : ℝ))) := by
      rw [hF_eq, Real.exp_add]
      have htri : ‖Z * (factoredAntideriv S.α S.x β - factoredAntideriv S.α S.x (zMap s))‖ ≤
          ‖Z‖ * (1 + 4 * h₀) * Real.exp (-(h₀ * (S.N : ℝ) / 3)) +
          (3 * ‖Z‖ / (S.N : ℝ)) * Real.exp (-s.re) * Real.exp (lambdaCount S.N S.k S.x (2 * ‖s‖ + 4 * (S.k : ℝ))) := by
        set I_m : ℂ := (Z / (S.N : ℂ)) * Complex.exp (-s) *
          ∫ t in (0 : ℝ)..(h₀ * (S.N : ℝ)),
            Complex.exp (-(t : ℂ)) * innerProd S.x (zMap (s + (t : ℂ))) *
              (outerNu S.α (zMap (s + (t : ℂ))) / deriv (sigmaCoord S.α) (zMap (s + (t : ℂ))))
        have htri0 : ‖Z * (factoredAntideriv S.α S.x β - factoredAntideriv S.α S.x (zMap s))‖ ≤
            ‖Z * (factoredAntideriv S.α S.x β - factoredAntideriv S.α S.x (zMap s)) - I_m‖ + ‖I_m‖ := by
          have := norm_add_le (Z * (factoredAntideriv S.α S.x β - factoredAntideriv S.α S.x (zMap s)) - I_m) I_m
          simpa using this
        exact htri0.trans (add_le_add hdiff hImain)
      have ht1 : ‖Z‖ * (1 + 4 * h₀) * Real.exp (-(h₀ * (S.N : ℝ) / 3)) ≤
          Real.exp (-s.re) * Real.exp (lambdaCount S.N S.k S.x (2 * ‖s‖ + 4 * (S.k : ℝ))) :=
        (hF_tail_small s hs).trans (by
          simpa using mul_le_mul_of_nonneg_left h1_le_exp (Real.exp_pos (-s.re)).le)
      have ht2 : (3 * ‖Z‖ / (S.N : ℝ)) * Real.exp (-s.re) * Real.exp (lambdaCount S.N S.k S.x (2 * ‖s‖ + 4 * (S.k : ℝ))) ≤
          4 * (Real.exp (-s.re) * Real.exp (lambdaCount S.N S.k S.x (2 * ‖s‖ + 4 * (S.k : ℝ)))) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hZ3 (by positivity)
      linarith only [htri, ht1, ht2]
    have hlog := Real.log_le_log (norm_pos_iff.mpr hne) hF_le
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hlog5 : Real.log 5 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have : (5 : ℝ) ≤ (2.7 : ℝ) ^ 2 := by norm_num
      exact this.trans (pow_le_pow_left₀ (by norm_num) h27 2)
    linarith only [hlog, hlog5]
  have hL_upper_disc : ∀ ρ : ℝ, ρ_in / 2 ≤ ρ → ρ ≤ R₀ / 16 → ∀ s : ℂ, ‖s‖ ≤ 32 * ρ →
      F_poly.eval (zMap s) ≠ 0 → Real.log ‖F_poly.eval (zMap s)‖ + s.re ≤ (10 : ℝ)⁻¹ ^ 7 * ρ := by
    intro ρ hρ_lo hρ_hi s hs hne
    have hs4R : ‖s‖ ≤ 4 * R₀ := by linarith only [hs, hρ_hi, hR0_pos]
    have h1 := hF_log_upper_gen s hs4R hne
    have harg_le : 2 * ‖s‖ + 4 * (S.k : ℝ) ≤ 2 * (S.N : ℝ) := by
      have hk_leN : (S.k : ℝ) ≤ (S.N : ℝ) / 4 := by
        have := mul_le_mul_of_nonneg_right hkN_le hN_pos.le
        have hrew : (S.k : ℝ) / (S.N : ℝ) * (S.N : ℝ) = (S.k : ℝ) := by field_simp [hN_pos.ne']
        have hc : 2 * (10 : ℝ)⁻¹ ^ 40 ≤ (1 / 4 : ℝ) := by norm_num
        nlinarith only [this, hrew, hc, hN_pos]
      have h4R_le : 4 * R₀ ≤ (S.N : ℝ) / 2 := by dsimp [R₀, h₀]; linarith only [hN_pos]
      linarith only [hs4R, h4R_le, hk_leN]
    have hLam := r3_lambda_le_klog S hk_big (by positivity) harg_le
    have h2_le : (2 : ℝ) ≤ (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) := by
      have hk1' : (2 : ℝ) ≤ (S.k : ℝ) := by exact_mod_cast (show 2 ≤ S.k by omega)
      nlinarith only [hk1', hlog_ge1]
    have h11 : 2 + lambdaCount S.N S.k S.x (2 * ‖s‖ + 4 * (S.k : ℝ)) ≤
        11 * ((S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))) := by linarith only [hLam, h2_le]
    have hρ_cmp : 11 * ((S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))) ≤ (10 : ℝ)⁻¹ ^ 7 * ρ := by
      have hc : (11 : ℝ) ≤ (10 : ℝ)⁻¹ ^ 7 * ((10 : ℝ) ^ 10 / 2) := by norm_num
      have hkl_pos : 0 < (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) := mul_pos hk_pos (by linarith only [hlog_ge1])
      calc 11 * ((S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))))
          ≤ ((10 : ℝ)⁻¹ ^ 7 * ((10 : ℝ) ^ 10 / 2)) * ((S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))) :=
            mul_le_mul_of_nonneg_right hc hkl_pos.le
        _ = (10 : ℝ)⁻¹ ^ 7 * (ρ_in / 2) := by dsimp [ρ_in]; ring
        _ ≤ (10 : ℝ)⁻¹ ^ 7 * ρ := mul_le_mul_of_nonneg_left hρ_lo (by positivity)
    linarith only [h1, h11, hρ_cmp]
  have hsite_re_4R0 : ∀ i : Fin S.k, ∀ s_i : ℂ, ‖s_i‖ ≤ 4 * R₀ → zMap s_i = S.x i →
      s_i.re ≤ 15 * (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) := by
    intro i s_i hsi_4R hsi_eq
    have hsi_ball : s_i ∈ Metric.ball (0 : ℂ) (2 * h₀ * (S.N : ℝ)) := by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖s_i‖ ≤ 4 * R₀ := hsi_4R
        _ < 2 * h₀ * (S.N : ℝ) := by dsimp [R₀, h₀]; linarith only [hN_pos]
    have hF_sub : ‖F_poly.eval (zMap s_i) - 1‖ ≤ 11 / 100 := by
      have hrew : F_poly.eval (zMap s_i) - 1 = -Z * factoredAntideriv S.α S.x (S.x i) := by
        rw [hF_eq, hsi_eq, mul_sub, hZ_eq, inv_mul_cancel₀ (fun h0 => hZ_ne (by rw [hZ_eq, h0, inv_zero]))]; ring
      rw [hrew, norm_mul, norm_neg]
      have hG_le : ‖factoredAntideriv S.α S.x (S.x i)‖ ≤ ‖S.x i‖ / (S.N : ℝ) := by
        rw [le_div_iff₀ hN_pos, mul_comm]; exact S.hG_inner_weak i
      have hx_le : ‖S.x i‖ ≤ 1 / 10 := by
        rw [← hsi_eq]
        have hz4 : ‖zMap s_i‖ < 4 * h₀ := by simpa [Metric.mem_ball, dist_zero_right] using (hzMap_spec s_i hsi_ball).1
        have hc : 4 * (10 : ℝ)⁻¹ ^ 3 ≤ (1 / 10 : ℝ) := by norm_num
        dsimp [h₀] at hz4; linarith only [hz4, hc]
      calc ‖Z‖ * ‖factoredAntideriv S.α S.x (S.x i)‖
          ≤ ((11 / 10 : ℝ) * (S.N : ℝ)) * (‖S.x i‖ / (S.N : ℝ)) :=
            mul_le_mul hZ_hi hG_le (norm_nonneg _) (by positivity)
        _ = (11 / 10 : ℝ) * ‖S.x i‖ := by field_simp [hN_pos.ne']
        _ ≤ 11 / 100 := by linarith only [hx_le]
    have hF_ge : (89 / 100 : ℝ) ≤ ‖F_poly.eval (zMap s_i)‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (F_poly.eval (zMap s_i))
      rw [norm_one, norm_sub_rev] at h1; linarith only [h1, hF_sub]
    have hF_ne_si : F_poly.eval (zMap s_i) ≠ 0 := norm_pos_iff.mp (by linarith only [hF_ge])
    have hlog_ge : -(1 : ℝ) ≤ Real.log ‖F_poly.eval (zMap s_i)‖ := by
      have he1 : Real.exp (-1) ≤ 89 / 100 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      have hl := Real.log_le_log (Real.exp_pos _) (he1.trans hF_ge)
      rwa [Real.log_exp] at hl
    have hup := hF_log_upper_gen s_i hsi_4R hF_ne_si
    have harg_le : 2 * ‖s_i‖ + 4 * (S.k : ℝ) ≤ 2 * (S.N : ℝ) := by
      have hk_leN : (S.k : ℝ) ≤ (S.N : ℝ) / 4 := by
        have := mul_le_mul_of_nonneg_right hkN_le hN_pos.le
        have hrew : (S.k : ℝ) / (S.N : ℝ) * (S.N : ℝ) = (S.k : ℝ) := by field_simp [hN_pos.ne']
        have hc : 2 * (10 : ℝ)⁻¹ ^ 40 ≤ (1 / 4 : ℝ) := by norm_num
        nlinarith only [this, hrew, hc, hN_pos]
      have h4R_le : 4 * R₀ ≤ (S.N : ℝ) / 2 := by dsimp [R₀, h₀]; linarith only [hN_pos]
      linarith only [hsi_4R, h4R_le, hk_leN]
    have hLam := r3_lambda_le_klog S hk_big (by positivity) harg_le
    have h3_le : (3 : ℝ) ≤ 5 * (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) := by
      have hk1' : (1 : ℝ) ≤ (S.k : ℝ) := by exact_mod_cast hk1
      nlinarith only [hk1', hlog_ge1]
    linarith only [hup, hlog_ge, hLam, h3_le]
  have hsite_re_abs : ∀ i : Fin S.k, ∀ s_i : ℂ, ‖s_i‖ ≤ 2 * R₀ → zMap s_i = S.x i →
      s_i.re ≤ 15 * (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) := fun i s_i hle heq =>
    hsite_re_4R0 i s_i (by linarith only [hle, hR0_pos]) heq
  -- Step 6: Cone distance & Lemma 6.2(b) asymptotics on `rightSector (ρ_in / 2) (2 * R₀) (δ / 2)`:
  have hsite_re_62b : ∀ i : Fin S.k, ∀ s_i : ℂ, ‖s_i‖ ≤ 2 * (h₀ * (S.N : ℝ) / 100) →
      zMap s_i = S.x i → (ρ_in / 2) / 8 ≤ ‖s_i‖ → s_i.re ≤ 8 * ((10 : ℝ)⁻¹ ^ 7) * ‖s_i‖ := by
    intro i s_i hsi_le hsi_eq hsi_lo
    have h1 := hsite_re_4R0 i s_i (by dsimp [R₀]; linarith only [hsi_le]) hsi_eq
    have hc : (15 : ℝ) ≤ 8 * (10 : ℝ)⁻¹ ^ 7 * ((10 : ℝ) ^ 10 / 16) := by norm_num
    have hkl_pos : 0 < (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) := mul_pos hk_pos (by linarith only [hlog_ge1])
    calc s_i.re ≤ 15 * ((S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))) := by linarith only [h1]
      _ ≤ (8 * (10 : ℝ)⁻¹ ^ 7 * ((10 : ℝ) ^ 10 / 16)) * ((S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))) :=
          mul_le_mul_of_nonneg_right hc hkl_pos.le
      _ = 8 * (10 : ℝ)⁻¹ ^ 7 * ((ρ_in / 2) / 8) := by dsimp [ρ_in]; ring
      _ ≤ 8 * (10 : ℝ)⁻¹ ^ 7 * ‖s_i‖ := mul_le_mul_of_nonneg_left hsi_lo (by positivity)
  have hsite_outside : ∀ i : Fin S.k, (∀ s_i : ℂ, ‖s_i‖ ≤ 2 * (h₀ * (S.N : ℝ) / 100) → zMap s_i ≠ S.x i) →
      ∀ s : ℂ, ‖s‖ ≤ h₀ * (S.N : ℝ) / 100 → (h₀ * (S.N : ℝ) / 100) / (2 * (S.N : ℝ)) ≤ ‖zMap s - S.x i‖ := by
    intro i hno s hs
    by_contra hlt; push_neg at hlt
    have hs_ball : s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (S.N : ℝ)) := by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖s‖ ≤ h₀ * (S.N : ℝ) / 100 := hs
        _ < 2 * h₀ * (S.N : ℝ) := by dsimp [h₀]; linarith only [hN_pos]
    have hzs_ball : zMap s ∈ Metric.ball (0 : ℂ) (4 * h₀) := (hzMap_spec s hs_ball).1
    have hlin_s := r3_sigmaCoord_close_linear S hk_big hzs_ball
    rw [(hzMap_spec s hs_ball).2.1] at hlin_s
    have hNzs_le : (S.N : ℝ) * ‖zMap s‖ ≤ (10 / 9 : ℝ) * ‖s‖ := by
      have htri := norm_sub_norm_le ((S.N : ℂ) * zMap s) s
      rw [norm_sub_rev, norm_mul, Complex.norm_natCast] at htri
      linarith only [htri, hlin_s]
    have hzs_le : ‖zMap s‖ ≤ (10 / 9 : ℝ) * (h₀ / 100) := by
      have h1 : (S.N : ℝ) * ‖zMap s‖ ≤ (S.N : ℝ) * ((10 / 9 : ℝ) * (h₀ / 100)) := by
        have h2 := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 10 / 9)
        linarith only [hNzs_le, h2]
      exact le_of_mul_le_mul_left h1 hN_pos
    have hdiff_le : ‖zMap s - S.x i‖ < h₀ / 200 := by
      have hrew : h₀ * (S.N : ℝ) / 100 / (2 * (S.N : ℝ)) = h₀ / 200 := by field_simp [hN_pos.ne']; ring
      rwa [hrew] at hlt
    have hxi_le : ‖S.x i‖ < (29 / 18 : ℝ) * (h₀ / 100) := by
      have htri : ‖S.x i‖ ≤ ‖zMap s‖ + ‖zMap s - S.x i‖ := by
        have := norm_sub_le (zMap s) (zMap s - S.x i); simpa using this
      linarith only [htri, hzs_le, hdiff_le]
    have hxi_ball : S.x i ∈ Metric.ball (0 : ℂ) (4 * h₀) := by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖S.x i‖ < (29 / 18 : ℝ) * (h₀ / 100) := hxi_le
        _ ≤ 4 * h₀ := by dsimp [h₀]; norm_num
    have hlin_x := r3_sigmaCoord_close_linear S hk_big hxi_ball
    set s_i : ℂ := sigmaCoord S.α (S.x i)
    have hsi_norm : ‖s_i‖ ≤ (11 / 10 : ℝ) * (S.N : ℝ) * ‖S.x i‖ := by
      have htri : ‖s_i‖ ≤ ‖(S.N : ℂ) * S.x i‖ + ‖s_i - (S.N : ℂ) * S.x i‖ := by
        have := norm_add_le ((S.N : ℂ) * S.x i) (s_i - (S.N : ℂ) * S.x i); simpa using this
      rw [norm_mul, Complex.norm_natCast] at htri
      linarith only [htri, hlin_x]
    have hsi_le : ‖s_i‖ ≤ 2 * (h₀ * (S.N : ℝ) / 100) := by
      have hmul := mul_le_mul_of_nonneg_left hxi_le.le (show (0 : ℝ) ≤ (11 / 10 : ℝ) * (S.N : ℝ) by positivity)
      have hc : (11 / 10 : ℝ) * (29 / 18 : ℝ) ≤ 2 := by norm_num
      have h2 := mul_le_mul_of_nonneg_right hc (show (0 : ℝ) ≤ h₀ * (S.N : ℝ) / 100 by positivity)
      linarith only [hsi_norm, hmul, h2]
    have hsi_ball : s_i ∈ Metric.ball (0 : ℂ) (2 * h₀ * (S.N : ℝ)) := by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖s_i‖ ≤ 2 * (h₀ * (S.N : ℝ) / 100) := hsi_le
        _ < 2 * h₀ * (S.N : ℝ) := by dsimp [h₀]; linarith only [hN_pos]
    exact hno s_i hsi_le (hzMap_left_inv (S.x i) hxi_ball hsi_ball)
  -- Helper: Lemma 6.2(b) cone distance + `F(zMap s) / M0 - 1` bound for ANY cone angle `δ₁ ∈ [1/250, 1/2]`!
  have h62b_cone : ∀ (δ₁ : ℝ), (1 / 250 : ℝ) ≤ δ₁ → δ₁ ≤ 1 / 2 →
      ∀ s : ℂ, ρ_in / 2 ≤ ‖s‖ → ‖s‖ ≤ 2 * R₀ → δ₁ * ‖s‖ ≤ s.re →
        (∀ i : Fin S.k, (δ₁ / 16) * max ‖s‖ ((S.N : ℝ) * ‖S.x i‖) ≤ siteDistD S.N zMap (S.x i) s) ∧
        F_poly.eval (zMap s) ≠ 0 ∧
        |Real.log ‖F_poly.eval (zMap s)‖ + s.re - Real.log (‖Z‖ / (S.N : ℝ)) - Real.log ‖innerProd S.x (zMap s)‖| ≤
          (10 : ℝ)⁻¹ ^ 4 ∧
        ‖(-deriv (fun w => F_poly.eval (zMap w)) s / F_poly.eval (zMap s)) - 1‖ ≤ (1 / 100 : ℝ) / 100 := by
    intro δ₁ hδ₁_lo hδ₁_hi s hs_lo hs_hi hs_cone
    have hδ₁_pos : 0 < δ₁ := by linarith only [hδ₁_lo]
    have h64ε : 64 * ((10 : ℝ)⁻¹ ^ 7 : ℝ) ≤ δ₁ := by
      have hc : 64 * ((10 : ℝ)⁻¹ ^ 7 : ℝ) ≤ 1 / 250 := by norm_num
      linarith only [hc, hδ₁_lo]
    have hcone := lemma_6_2_b_cone_distance_and_asymptotics hN1 hk1 (by dsimp [A₀]; norm_num)
      hh₀_pos hh₀_le hN_ge_A₀ (by linarith only [hρin_pos]) (by positivity) h64ε hδ₁_pos hδ₁_hi
      S.α S.hmean S.hα_bdd hvc_le S.x S.hx_ne zMap hzMap_spec hzMap_bilip hsite_re_62b hsite_outside
      s hs_lo (by dsimp [R₀] at hs_hi; linarith only [hs_hi]) hs_cone
    have hS_inv_le : (∑ i : Fin S.k, (siteDistD S.N zMap (S.x i) s)⁻¹) ≤ (10 : ℝ)⁻¹ ^ 6 := by
      have h1 := hcone.2
      have hden_lo : (1 / 250 : ℝ) * (ρ_in / 2) ≤ δ₁ * ‖s‖ :=
        mul_le_mul hδ₁_lo hs_lo (by linarith only [hρin_pos]) hδ₁_pos.le
      have hdiv := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 16 * (S.k : ℝ) by positivity)
        (by linarith only [hρin_pos] : (0 : ℝ) < (1 / 250 : ℝ) * (ρ_in / 2)) hden_lo
      have hcmp : 16 * (S.k : ℝ) / ((1 / 250 : ℝ) * (ρ_in / 2)) ≤ (10 : ℝ)⁻¹ ^ 6 := by
        rw [div_le_iff₀ (by linarith only [hρin_pos])]
        have hc : (16 : ℝ) ≤ (10 : ℝ)⁻¹ ^ 6 * ((1 / 250 : ℝ) * ((10 : ℝ) ^ 10 / 2)) := by norm_num
        have hkl : (S.k : ℝ) ≤ (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) := by nlinarith only [hk_pos, hlog_ge1]
        calc 16 * (S.k : ℝ) ≤ 16 * ((S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))) :=
              mul_le_mul_of_nonneg_left hkl (by norm_num)
          _ ≤ ((10 : ℝ)⁻¹ ^ 6 * ((1 / 250 : ℝ) * ((10 : ℝ) ^ 10 / 2))) *
                ((S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))) :=
              mul_le_mul_of_nonneg_right hc (mul_pos hk_pos (by linarith only [hlog_ge1])).le
          _ = (10 : ℝ)⁻¹ ^ 6 * ((1 / 250 : ℝ) * (ρ_in / 2)) := by dsimp [ρ_in]; ring
      exact h1.trans (hdiv.trans hcmp)
    have hE_ne_s : ∀ i : Fin S.k, zMap s ≠ S.x i := by
      intro i heq
      have h1 := hcone.1 i
      unfold siteDistD at h1; rw [heq, sub_self, norm_zero, mul_zero] at h1
      have h2 : 0 < (δ₁ / 16) * max ‖s‖ ((S.N : ℝ) * ‖S.x i‖) :=
        mul_pos (by positivity) (lt_of_lt_of_le (by linarith only [hρin_pos]) (hs_lo.trans (le_max_left _ _)))
      linarith only [h1, h2]
    have hs_le_62b : ‖s‖ ≤ h₀ * (S.N : ℝ) / 100 := by dsimp [R₀] at hs_hi; linarith only [hs_hi]
    have h62b := lemma_6_2_b_F_and_wderiv_asymptotics hN1 (by dsimp [A₀]; norm_num) hh₀_pos hh₀_le
      hN_ge_A₀ S.α S.hmean S.hα_bdd hvc_le S.x S.hx_ne β Z hZ_ne zMap hzMap_diff hzMap_spec hzMap_bilip
      hs_le_62b hE_ne_s (hS_inv_le.trans (by norm_num))
    obtain ⟨hM0_ne, hImain_rat, _, hlog_wderiv⟩ := h62b
    set M0 : ℂ := (Z / (S.N : ℂ)) * Complex.exp (-s) * innerProd S.x (zMap s)
    -- Lower bound `‖innerProd S.x (zMap s)‖ ≥ (1 / 4000)^k ≥ exp(-10 k)`:
    have hE_lo : Real.exp (-(10 * (S.k : ℝ))) ≤ ‖innerProd S.x (zMap s)‖ := by
      have hfac : ∀ i : Fin S.k, Real.exp (-10) ≤ ‖1 - zMap s / S.x i‖ := by
        intro i
        have h1 := hcone.1 i
        have h2 : (1 / 4000 : ℝ) * ((S.N : ℝ) * ‖S.x i‖) ≤ siteDistD S.N zMap (S.x i) s := by
          have hδ_le : (1 / 4000 : ℝ) ≤ δ₁ / 16 := by linarith only [hδ₁_lo]
          exact (mul_le_mul hδ_le (le_max_right _ _) (by positivity) (by positivity)).trans h1
        unfold siteDistD at h2
        have hrew : ‖1 - zMap s / S.x i‖ = ‖zMap s - S.x i‖ / ‖S.x i‖ := by
          have hx0 := S.hx_ne i
          have : 1 - zMap s / S.x i = -(zMap s - S.x i) / S.x i := by field_simp [hx0]; ring
          rw [this, norm_div, norm_neg]
        rw [hrew, le_div_iff₀ (norm_pos_iff.mpr (S.hx_ne i))]
        have h3 : (1 / 4000 : ℝ) * ‖S.x i‖ ≤ ‖zMap s - S.x i‖ := by
          have hNmul : (S.N : ℝ) * ((1 / 4000 : ℝ) * ‖S.x i‖) ≤ (S.N : ℝ) * ‖zMap s - S.x i‖ := by
            linarith only [h2]
          exact le_of_mul_le_mul_left hNmul hN_pos
        have he10 : Real.exp (-10) ≤ 1 / 4000 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          have hc : (1 / 4000 : ℝ)⁻¹ ≤ (2.7 : ℝ) ^ 10 := by norm_num
          exact hc.trans (pow_le_pow_left₀ (by norm_num) h27 10)
        exact (mul_le_mul_of_nonneg_right he10 (norm_nonneg _)).trans h3
      unfold innerProd; rw [norm_prod]
      have hprod := finset_prod_le_prod_nonneg' Finset.univ _ _ (fun _ _ => (Real.exp_pos (-10 : ℝ)).le) (fun i _ => hfac i)
      have heq : (∏ _i : Fin S.k, Real.exp (-10 : ℝ)) = Real.exp (-(10 * (S.k : ℝ))) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]; congr 1; ring
      rwa [heq] at hprod
    have hM0_lo : Real.exp (-s.re - 10 * (S.k : ℝ)) ≤ ‖M0‖ := by
      dsimp [M0]; rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_exp, Complex.neg_re]
      have hZN_ge1 : (1 : ℝ) ≤ ‖Z‖ / (S.N : ℝ) := by
        rw [one_le_div hN_pos]
        have : (S.N : ℝ) ≤ ((S.N + S.k + 1 : ℕ) : ℝ) := by push_cast; linarith only [hk_pos]
        exact this.trans hZ_lo
      rw [sub_eq_add_neg, Real.exp_add]
      have h1 := mul_le_mul_of_nonneg_right hZN_ge1 (Real.exp_pos (-s.re)).le
      rw [one_mul] at h1
      exact mul_le_mul h1 hE_lo (Real.exp_pos _).le (by positivity)
    -- Tail ratio `‖(F - I_main) / M0‖ ≤ 10⁻⁶`:
    have htail_rat : ‖(Z * (factoredAntideriv S.α S.x β - factoredAntideriv S.α S.x (zMap s)) -
        ((Z / (S.N : ℂ)) * Complex.exp (-s) *
          ∫ t in (0 : ℝ)..(h₀ * (S.N : ℝ)),
            Complex.exp (-(t : ℂ)) * innerProd S.x (zMap (s + (t : ℂ))) *
              (outerNu S.α (zMap (s + (t : ℂ))) / deriv (sigmaCoord S.α) (zMap (s + (t : ℂ)))))) / M0‖ ≤ (10 : ℝ)⁻¹ ^ 6 := by
      rw [norm_div]
      have hdiff := (h62a s (by linarith only [hs_le_62b, mul_pos hh₀_pos hN_pos])).1
      have hM0_pos : 0 < ‖M0‖ := lt_of_lt_of_le (Real.exp_pos _) hM0_lo
      rw [div_le_iff₀ hM0_pos]
      have h10k : 10 * (S.k : ℝ) ≤ h₀ * (S.N : ℝ) / 100 := by
        have hm := mul_le_mul_of_nonneg_right hkN_le hN_pos.le
        have hrew : (S.k : ℝ) / (S.N : ℝ) * (S.N : ℝ) = (S.k : ℝ) := by field_simp [hN_pos.ne']
        rw [hrew] at hm
        have hc : 10 * (2 * (10 : ℝ)⁻¹ ^ 40) ≤ (10 : ℝ)⁻¹ ^ 3 / 100 := by norm_num
        calc 10 * (S.k : ℝ) ≤ 10 * ((2 * (10 : ℝ)⁻¹ ^ 40) * (S.N : ℝ)) := mul_le_mul_of_nonneg_left hm (by norm_num)
          _ = (10 * (2 * (10 : ℝ)⁻¹ ^ 40)) * (S.N : ℝ) := by ring
          _ ≤ (h₀ / 100) * (S.N : ℝ) := mul_le_mul_of_nonneg_right hc hN_pos.le
          _ = h₀ * (S.N : ℝ) / 100 := by ring
      have hZ_bdd : ‖Z‖ * (1 + 4 * h₀) ≤ 2 * (S.N : ℝ) := by
        have hc : (11 / 10 : ℝ) * (1 + 4 * (10 : ℝ)⁻¹ ^ 3) ≤ 2 := by norm_num
        calc ‖Z‖ * (1 + 4 * h₀) ≤ ((11 / 10 : ℝ) * (S.N : ℝ)) * (1 + 4 * h₀) :=
              mul_le_mul_of_nonneg_right hZ_hi (by positivity)
          _ = ((11 / 10 : ℝ) * (1 + 4 * h₀)) * (S.N : ℝ) := by ring
          _ ≤ 2 * (S.N : ℝ) := mul_le_mul_of_nonneg_right hc hN_pos.le
      have hexp_dom : 2 * (S.N : ℝ) * Real.exp (-(h₀ * (S.N : ℝ) / 3)) ≤ (10 : ℝ)⁻¹ ^ 6 * Real.exp (-s.re - 10 * (S.k : ℝ)) := by
        have hs_re : s.re ≤ h₀ * (S.N : ℝ) / 100 := (Complex.re_le_norm s).trans hs_le_62b
        have h2N : 2 * (S.N : ℝ) * (10 : ℝ) ^ 6 ≤ Real.exp (h₀ * (S.N : ℝ) / 4) := by
          have hu : 0 ≤ h₀ * (S.N : ℝ) / 4 := by positivity
          have hexp_sq : (h₀ * (S.N : ℝ) / 4) ^ 2 / 2 ≤ Real.exp (h₀ * (S.N : ℝ) / 4) := by
            have h2e := Real.sum_le_exp_of_nonneg hu 3
            simp [Finset.sum_range_succ, Nat.factorial] at h2e; linarith only [h2e, hu]
          have hcoef : (2 : ℝ) * (10 : ℝ) ^ 6 ≤ (h₀ ^ 2 / 32) * (S.N : ℝ) := by
            have hc : (2 : ℝ) * (10 : ℝ) ^ 6 ≤ ((10 : ℝ)⁻¹ ^ 3) ^ 2 / 32 * (10 : ℝ) ^ 99 := by norm_num
            have hm := mul_le_mul_of_nonneg_left hN_big (show (0 : ℝ) ≤ ((10 : ℝ)⁻¹ ^ 3) ^ 2 / 32 by positivity)
            dsimp [h₀]; linarith only [hc, hm]
          have hm := mul_le_mul_of_nonneg_right hcoef hN_pos.le
          have hrew : (h₀ ^ 2 / 32) * (S.N : ℝ) * (S.N : ℝ) = (h₀ * (S.N : ℝ) / 4) ^ 2 / 2 := by ring
          linarith only [hm, hrew, hexp_sq]
        have hdiv_10 : 2 * (S.N : ℝ) ≤ (10 : ℝ)⁻¹ ^ 6 * Real.exp (h₀ * (S.N : ℝ) / 4) := by
          have hinv : (10 : ℝ)⁻¹ ^ 6 * ((10 : ℝ) ^ 6) = 1 := by norm_num
          have hm := mul_le_mul_of_nonneg_left h2N (by positivity : (0 : ℝ) ≤ (10 : ℝ)⁻¹ ^ 6)
          linarith only [hm, hinv]
        calc 2 * (S.N : ℝ) * Real.exp (-(h₀ * (S.N : ℝ) / 3))
            ≤ ((10 : ℝ)⁻¹ ^ 6 * Real.exp (h₀ * (S.N : ℝ) / 4)) * Real.exp (-(h₀ * (S.N : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_right hdiv_10 (Real.exp_pos _).le
          _ = (10 : ℝ)⁻¹ ^ 6 * Real.exp (-(h₀ * (S.N : ℝ) / 12)) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ (10 : ℝ)⁻¹ ^ 6 * Real.exp (-s.re - 10 * (S.k : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hs_re, h10k])) (by positivity)
      calc ‖Z * (factoredAntideriv S.α S.x β - factoredAntideriv S.α S.x (zMap s)) - _‖
          ≤ ‖Z‖ * (1 + 4 * h₀) * Real.exp (-(h₀ * (S.N : ℝ) / 3)) := hdiff
        _ ≤ 2 * (S.N : ℝ) * Real.exp (-(h₀ * (S.N : ℝ) / 3)) := mul_le_mul_of_nonneg_right hZ_bdd (Real.exp_pos _).le
        _ ≤ (10 : ℝ)⁻¹ ^ 6 * Real.exp (-s.re - 10 * (S.k : ℝ)) := hexp_dom
        _ ≤ (10 : ℝ)⁻¹ ^ 6 * ‖M0‖ := mul_le_mul_of_nonneg_left hM0_lo (by positivity)
    have hη_bound : ‖F_poly.eval (zMap s) / M0 - 1‖ ≤ (26 : ℝ) * (10 : ℝ)⁻¹ ^ 6 := by
      have hrew : F_poly.eval (zMap s) / M0 - 1 =
          (Z * (factoredAntideriv S.α S.x β - factoredAntideriv S.α S.x (zMap s)) -
            ((Z / (S.N : ℂ)) * Complex.exp (-s) *
              ∫ t in (0 : ℝ)..(h₀ * (S.N : ℝ)),
                Complex.exp (-(t : ℂ)) * innerProd S.x (zMap (s + (t : ℂ))) *
                  (outerNu S.α (zMap (s + (t : ℂ))) / deriv (sigmaCoord S.α) (zMap (s + (t : ℂ)))))) / M0 +
          (((Z / (S.N : ℂ)) * Complex.exp (-s) *
            ∫ t in (0 : ℝ)..(h₀ * (S.N : ℝ)),
              Complex.exp (-(t : ℂ)) * innerProd S.x (zMap (s + (t : ℂ))) *
                (outerNu S.α (zMap (s + (t : ℂ))) / deriv (sigmaCoord S.α) (zMap (s + (t : ℂ))))) / M0 - 1) := by
        rw [hF_eq]; ring
      rw [hrew]
      have hsmall_N : 8 * A₀ ^ 2 / (S.N : ℝ) + Real.exp (-(h₀ * (S.N : ℝ))) ≤ (10 : ℝ)⁻¹ ^ 6 := by
        have h1 : 8 * A₀ ^ 2 / (S.N : ℝ) ≤ (1 / 2 : ℝ) * (10 : ℝ)⁻¹ ^ 6 := by
          rw [div_le_iff₀ hN_pos]
          have hc : 8 * (3 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * (10 : ℝ)⁻¹ ^ 6 * (10 : ℝ) ^ 99 := by norm_num
          have hm := mul_le_mul_of_nonneg_left hN_big (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (10 : ℝ)⁻¹ ^ 6)
          dsimp [A₀]; linarith only [hc, hm]
        have h2 : Real.exp (-(h₀ * (S.N : ℝ))) ≤ (1 / 2 : ℝ) * (10 : ℝ)⁻¹ ^ 6 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
          have hc : ((1 / 2 : ℝ) * (10 : ℝ)⁻¹ ^ 6)⁻¹ ≤ h₀ * (S.N : ℝ) := by
            have hc1 : ((1 / 2 : ℝ) * (10 : ℝ)⁻¹ ^ 6)⁻¹ ≤ (10 : ℝ)⁻¹ ^ 3 * (10 : ℝ) ^ 99 := by norm_num
            have hm := mul_le_mul_of_nonneg_left hN_big (by positivity : (0 : ℝ) ≤ (10 : ℝ)⁻¹ ^ 3)
            dsimp [h₀]; linarith only [hc1, hm]
          have hexp1 := Real.add_one_le_exp (h₀ * (S.N : ℝ))
          exact hc.trans (by linarith only [hexp1])
        linarith only [h1, h2]
      have hImain_le : ‖((Z / (S.N : ℂ)) * Complex.exp (-s) *
            ∫ t in (0 : ℝ)..(h₀ * (S.N : ℝ)),
              Complex.exp (-(t : ℂ)) * innerProd S.x (zMap (s + (t : ℂ))) *
                (outerNu S.α (zMap (s + (t : ℂ))) / deriv (sigmaCoord S.α) (zMap (s + (t : ℂ))))) / M0 - 1‖ ≤
          25 * (10 : ℝ)⁻¹ ^ 6 := by
        linarith only [hImain_rat, hS_inv_le, hsmall_N]
      exact (norm_add_le _ _).trans (by linarith only [htail_rat, hImain_le])
    have hη_le : ‖Z * (factoredAntideriv S.α S.x β - factoredAntideriv S.α S.x (zMap s)) / M0 - 1‖ ≤ 26 * (10 : ℝ)⁻¹ ^ 6 := by
      have : F_poly.eval (zMap s) = Z * (factoredAntideriv S.α S.x β - factoredAntideriv S.α S.x (zMap s)) := hF_eq _
      rw [← this]; exact hη_bound
    have hF_ne_s : F_poly.eval (zMap s) ≠ 0 := by
      intro h0
      rw [hF_eq] at h0; rw [h0, zero_div, zero_sub, norm_neg, norm_one] at hη_le
      norm_num at hη_le
    obtain ⟨hlog_err, hw'_err⟩ := hlog_wderiv (26 * (10 : ℝ)⁻¹ ^ 6) (by positivity) (by norm_num) hη_le
    have h16N : 16 * A₀ ^ 2 / (S.N : ℝ) ≤ (10 : ℝ)⁻¹ ^ 6 := by
      rw [div_le_iff₀ hN_pos]
      have hc : 16 * (3 : ℝ) ^ 2 ≤ (10 : ℝ)⁻¹ ^ 6 * (10 : ℝ) ^ 99 := by norm_num
      have hm := mul_le_mul_of_nonneg_left hN_big (by positivity : (0 : ℝ) ≤ (10 : ℝ)⁻¹ ^ 6)
      dsimp [A₀]; linarith only [hc, hm]
    have hF_fun_eq : (fun w => F_poly.eval (zMap w)) = fun w => Z * (factoredAntideriv S.α S.x β - factoredAntideriv S.α S.x (zMap w)) :=
      funext fun w => hF_eq (zMap w)
    dsimp only at hlog_err hw'_err
    rw [← hF_eq (zMap s)] at hlog_err hw'_err
    rw [← hF_fun_eq] at hw'_err
    refine ⟨hcone.1, hF_ne_s, ?_, ?_⟩
    · have hc : 2 * (26 * (10 : ℝ)⁻¹ ^ 6) ≤ (10 : ℝ)⁻¹ ^ 4 := by norm_num
      linarith only [hlog_err, hc]
    · have hc : 2 * (26 * (10 : ℝ)⁻¹ ^ 6) + (10 : ℝ)⁻¹ ^ 6 ≤ (1 / 100 : ℝ) / 100 := by norm_num
      linarith only [hw'_err, h16N, hc]
  -- Deduce `hSig_ext`, `hSig_gpos`, `hL_p_4rho`, `hstart_g` from `h62b_cone`:
  have hsin_ge : ∀ δ' : ℝ, (0 : ℝ) < δ' → δ' ≤ 1 / 50 → (99 / 100 : ℝ) * δ' ≤ Real.sin δ' := by
    intro δ' hpos hhi
    have h2 := Real.sin_gt_sub_cube hpos
    have hsq : δ' ^ 2 ≤ 1 / 2500 := by nlinarith only [hpos, hhi]
    nlinarith only [h2, hsq, hpos]
  have hZN_ge1 : (1 : ℝ) ≤ ‖Z‖ / (S.N : ℝ) := by
    rw [one_le_div hN_pos]
    have : (S.N : ℝ) ≤ ((S.N + S.k + 1 : ℕ) : ℝ) := by push_cast; linarith only [hk_pos]
    exact this.trans hZ_lo
  have hlogZN_nn : 0 ≤ Real.log (‖Z‖ / (S.N : ℝ)) := Real.log_nonneg hZN_ge1
  have hlogZN_le1 : Real.log (‖Z‖ / (S.N : ℝ)) ≤ 1 := by
    have hrat : ‖Z‖ / (S.N : ℝ) ≤ 11 / 10 := by rw [div_le_iff₀ hN_pos]; linarith only [hZ_hi]
    exact (Real.log_le_log (by positivity) hrat).trans (by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 10); linarith only [this])
  have hSig_ext : ∀ s ∈ rightSector (ρ_in / 2) (2 * R₀) ((1 / 100 : ℝ) / 2),
      F_poly.eval (zMap s) ≠ 0 ∧
      ‖(-deriv (fun w => F_poly.eval (zMap w)) s / F_poly.eval (zMap s)) - 1‖ ≤ (1 / 100 : ℝ) / 100 := by
    intro s hs
    have hsin : (1 / 250 : ℝ) ≤ Real.sin ((1 / 100 : ℝ) / 2) := by
      have h1 := hsin_ge ((1 / 100 : ℝ) / 2) (by norm_num) (by norm_num)
      linarith only [h1]
    have hcone : (1 / 250 : ℝ) * ‖s‖ ≤ s.re := by
      have h1 := mul_le_mul_of_nonneg_left hsin (norm_nonneg s)
      linarith only [h1, hs.2.2]
    have h62 := h62b_cone (1 / 250) le_rfl (by norm_num) s hs.1.le hs.2.1.le hcone
    exact ⟨h62.2.1, h62.2.2.2⟩
  have hSig_gpos : ∀ s ∈ rightSector ρ_in R₀ (1 / 100), ‖F_poly.eval (zMap s)‖ < 1 := by
    intro s hs
    have hsin : (1 / 250 : ℝ) ≤ Real.sin (1 / 100) := by
      have h1 := hsin_ge (1 / 100) (by norm_num) (by norm_num); linarith only [h1]
    have hcone : (1 / 250 : ℝ) * ‖s‖ ≤ s.re := by
      have h1 := mul_le_mul_of_nonneg_left hsin (norm_nonneg s)
      linarith only [h1, hs.2.2]
    have h62 := h62b_cone (1 / 250) le_rfl (by norm_num) s (by linarith only [hs.1, hρin_pos]) (by linarith only [hs.2.1, hR0_pos]) hcone
    have hlogE_le : Real.log ‖innerProd S.x (zMap s)‖ ≤ 10 * (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) := by
      have hs_ball : s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (S.N : ℝ)) := by
        rw [Metric.mem_ball, dist_zero_right]
        calc ‖s‖ < R₀ := hs.2.1
          _ < 2 * h₀ * (S.N : ℝ) := by dsimp [R₀, h₀]; linarith only [hN_pos]
      have hzs_le : ‖zMap s‖ ≤ (2 / (S.N : ℝ)) * ‖s‖ := (hzMap_spec s hs_ball).2.2.1
      have hE_le : ‖innerProd S.x (zMap s)‖ ≤ ∏ i : Fin S.k, (1 + (2 * ‖s‖) / ((S.N : ℝ) * ‖S.x i‖)) := by
        unfold innerProd; rw [norm_prod]
        refine finset_prod_le_prod_nonneg' Finset.univ _ _ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
        calc ‖1 - zMap s / S.x i‖ ≤ ‖(1 : ℂ)‖ + ‖zMap s / S.x i‖ := norm_sub_le _ _
          _ = 1 + ‖zMap s‖ / ‖S.x i‖ := by rw [norm_one, norm_div]
          _ ≤ 1 + (2 / (S.N : ℝ)) * ‖s‖ / ‖S.x i‖ := add_le_add le_rfl (div_le_div_of_nonneg_right hzs_le (norm_nonneg _))
          _ = 1 + (2 * ‖s‖) / ((S.N : ℝ) * ‖S.x i‖) := by field_simp [hN_pos.ne', (norm_pos_iff.mpr (S.hx_ne i)).ne']
      have hE_pos : 0 < ‖innerProd S.x (zMap s)‖ := by
        unfold innerProd; rw [norm_prod]
        refine Finset.prod_pos (fun i _ => norm_pos_iff.mpr (fun h0 => ?_))
        have h1 := h62.1 i; unfold siteDistD at h1
        have heq : zMap s = S.x i := (div_eq_one_iff_eq (S.hx_ne i)).mp (sub_eq_zero.mp h0).symm
        rw [heq, sub_self, norm_zero, mul_zero] at h1
        have hpos : 0 < (1 / 250 / 16 : ℝ) * max ‖s‖ ((S.N : ℝ) * ‖S.x i‖) :=
          mul_pos (by norm_num) (lt_of_lt_of_le hρin_pos (hs.1.le.trans (le_max_left _ _)))
        linarith only [h1, hpos]
      have hl := Real.log_le_log hE_pos hE_le
      rw [Real.log_prod (fun i _ => by positivity)] at hl
      have h2s_le : 2 * ‖s‖ ≤ 2 * (S.N : ℝ) := by dsimp [R₀, h₀] at hs; linarith only [hs.2.1, hN_pos]
      exact hl.trans (r3_lambda_le_klog S hk_big (by linarith only [hs.1, hρin_pos]) h2s_le)
    have hlog_err := (abs_le.mp h62.2.2.1).2
    have hre_big : (1 / 250 : ℝ) * ρ_in ≤ s.re := by linarith only [hcone, hs.1]
    have hdom : Real.log ‖F_poly.eval (zMap s)‖ < 0 := by
      have hkl_pos : 0 < (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) := mul_pos hk_pos (by linarith only [hlog_ge1])
      have h12 : (1 + (10 : ℝ)⁻¹ ^ 4 : ℝ) ≤ 2 * ((S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))) := by
        have hk1' : (1 : ℝ) ≤ (S.k : ℝ) := by exact_mod_cast hk1
        nlinarith only [hk1', hlog_ge1]
      have h12_lt : 12 * ((S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))) < (1 / 250 : ℝ) * ρ_in := by
        have hc : (12 : ℝ) < (1 / 250 : ℝ) * (10 : ℝ) ^ 10 := by norm_num
        calc 12 * ((S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))))
            < ((1 / 250 : ℝ) * (10 : ℝ) ^ 10) * ((S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))) :=
              mul_lt_mul_of_pos_right hc hkl_pos
          _ = (1 / 250 : ℝ) * ρ_in := by dsimp [ρ_in]; ring
      linarith only [hlog_err, hlogZN_le1, hlogE_le, hre_big, h12, h12_lt]
    have hpos_F : 0 < ‖F_poly.eval (zMap s)‖ := norm_pos_iff.mpr h62.2.1
    rw [← Real.log_lt_log_iff hpos_F one_pos, Real.log_one]; exact hdom
  have hL_p_4rho : ∀ ρ : ℝ, 2 * ρ_in ≤ ρ → 32 * ρ < R₀ →
      F_poly.eval (zMap ((4 * ρ : ℝ) : ℂ)) ≠ 0 ∧
      -((1 : ℝ) * (10 : ℝ)⁻¹ ^ 7 * ρ) ≤ Real.log ‖F_poly.eval (zMap ((4 * ρ : ℝ) : ℂ))‖ + ((4 * ρ : ℝ) : ℂ).re := by
    intro ρ hρ_lo h32ρ
    have hρ_pos : 0 < ρ := by linarith only [hρ_lo, hρin_pos]
    set s : ℂ := ((4 * ρ : ℝ) : ℂ)
    have hs_norm : ‖s‖ = 4 * ρ := by dsimp [s]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hs_re : s.re = 4 * ρ := by simp [s]
    have h62 := h62b_cone (1 / 2) (by norm_num) le_rfl s (by rw [hs_norm]; linarith only [hρ_lo, hρin_pos])
      (by rw [hs_norm]; linarith only [h32ρ, hρ_pos]) (by rw [hs_norm, hs_re]; linarith only [hρ_pos])
    refine ⟨h62.2.1, ?_⟩
    have hlogE_lo : -(10 * (S.k : ℝ)) ≤ Real.log ‖innerProd S.x (zMap s)‖ := by
      have hfac : ∀ i : Fin S.k, Real.exp (-10) ≤ ‖1 - zMap s / S.x i‖ := by
        intro i
        have h1 := h62.1 i
        have h2 : (1 / 32 : ℝ) * ((S.N : ℝ) * ‖S.x i‖) ≤ siteDistD S.N zMap (S.x i) s := by
          have h32 : (1 / 32 : ℝ) = (1 / 2 : ℝ) / 16 := by norm_num
          rw [h32]; exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans h1
        unfold siteDistD at h2
        have hrew : ‖1 - zMap s / S.x i‖ = ‖zMap s - S.x i‖ / ‖S.x i‖ := by
          have hx0 := S.hx_ne i
          have : 1 - zMap s / S.x i = -(zMap s - S.x i) / S.x i := by field_simp [hx0]; ring
          rw [this, norm_div, norm_neg]
        rw [hrew, le_div_iff₀ (norm_pos_iff.mpr (S.hx_ne i))]
        have h3 : (1 / 32 : ℝ) * ‖S.x i‖ ≤ ‖zMap s - S.x i‖ :=
          le_of_mul_le_mul_left (by linarith only [h2] : (S.N : ℝ) * ((1 / 32 : ℝ) * ‖S.x i‖) ≤ (S.N : ℝ) * ‖zMap s - S.x i‖) hN_pos
        have he10 : Real.exp (-10) ≤ 1 / 32 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          have hc : (1 / 32 : ℝ)⁻¹ ≤ (2.7 : ℝ) ^ 10 := by norm_num
          exact hc.trans (pow_le_pow_left₀ (by norm_num) h27 10)
        exact (mul_le_mul_of_nonneg_right he10 (norm_nonneg _)).trans h3
      have hprod : Real.exp (-(10 * (S.k : ℝ))) ≤ ‖innerProd S.x (zMap s)‖ := by
        unfold innerProd; rw [norm_prod]
        have h1 := finset_prod_le_prod_nonneg' Finset.univ _ _ (fun _ _ => (Real.exp_pos (-10 : ℝ)).le) (fun i _ => hfac i)
        have heq : (∏ _i : Fin S.k, Real.exp (-10 : ℝ)) = Real.exp (-(10 * (S.k : ℝ))) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]; congr 1; ring
        rwa [heq] at h1
      have hl := Real.log_le_log (Real.exp_pos _) hprod
      rwa [Real.log_exp] at hl
    have hlog_err := (abs_le.mp h62.2.2.1).1
    have h10k_le : 10 * (S.k : ℝ) + (10 : ℝ)⁻¹ ^ 4 ≤ (1 : ℝ) * (10 : ℝ)⁻¹ ^ 7 * ρ := by
      have hkl : (S.k : ℝ) ≤ (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) := by nlinarith only [hk_pos, hlog_ge1]
      have h1_le : (1 : ℝ) ≤ (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) := by
        have hk1' : (1 : ℝ) ≤ (S.k : ℝ) := by exact_mod_cast hk1
        nlinarith only [hk1', hlog_ge1]
      have hc : (11 : ℝ) ≤ (10 : ℝ)⁻¹ ^ 7 * (2 * (10 : ℝ) ^ 10) := by norm_num
      have hkl_pos : 0 < (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) := mul_pos hk_pos (by linarith only [hlog_ge1])
      have h1 : 11 * ((S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))) ≤ (10 : ℝ)⁻¹ ^ 7 * (2 * ρ_in) := by
        calc 11 * ((S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))))
            ≤ ((10 : ℝ)⁻¹ ^ 7 * (2 * (10 : ℝ) ^ 10)) * ((S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))) :=
              mul_le_mul_of_nonneg_right hc hkl_pos.le
          _ = (10 : ℝ)⁻¹ ^ 7 * (2 * ρ_in) := by dsimp [ρ_in]; ring
      have h2 : (10 : ℝ)⁻¹ ^ 7 * (2 * ρ_in) ≤ (10 : ℝ)⁻¹ ^ 7 * ρ := mul_le_mul_of_nonneg_left hρ_lo (by positivity)
      linarith only [hkl, h1_le, h1, h2]
    linarith only [hlog_err, hlogZN_nn, hlogE_lo, h10k_le]
  have hstart_g : ∀ ρ : ℝ, 2 * ρ_in ≤ ρ → 32 * ρ < R₀ →
      ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∀ t ∈ Set.Icc (3 * ρ) (5 * ρ),
        let s := (t : ℂ) * Complex.exp (((sgn * (Real.pi / 2 - 1 / 100) : ℝ) : ℂ) * Complex.I);
        -Real.log ‖F_poly.eval (zMap s)‖ ≤ 51 / 10 * (1 / 100 : ℝ) * ρ := by
    intro ρ hρ_lo h32ρ sgn hsgn t ht s
    have hρ_pos : 0 < ρ := by linarith only [hρ_lo, hρin_pos]
    have ht_pos : 0 < t := by linarith only [ht.1, hρ_pos]
    have hs_norm : ‖s‖ = t := by
      dsimp [s]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hs_re : s.re = t * Real.sin (1 / 100) := by
      dsimp [s]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
      rcases hsgn with rfl | rfl
      · simp [Real.cos_pi_div_two_sub]
      · simp only [neg_one_mul, Real.cos_neg, Real.cos_pi_div_two_sub]
    have hsin_lo : (1 / 250 : ℝ) ≤ Real.sin (1 / 100) := by
      have := hsin_ge (1 / 100) (by norm_num) (by norm_num); linarith only [this]
    have hsin_hi : Real.sin (1 / 100) ≤ 1 / 100 := Real.sin_le (by norm_num)
    have h62 := h62b_cone (1 / 250) le_rfl (by norm_num) s (by rw [hs_norm]; linarith only [ht.1, hρ_lo, hρin_pos])
      (by rw [hs_norm]; linarith only [ht.2, h32ρ, hρ_pos])
      (by rw [hs_norm, hs_re]; have h := mul_le_mul_of_nonneg_right hsin_lo ht_pos.le; linarith only [h])
    have hlogE_lo : -(10 * (S.k : ℝ)) ≤ Real.log ‖innerProd S.x (zMap s)‖ := by
      have hfac : ∀ i : Fin S.k, Real.exp (-10) ≤ ‖1 - zMap s / S.x i‖ := by
        intro i
        have h1 := h62.1 i
        have h2 : (1 / 4000 : ℝ) * ((S.N : ℝ) * ‖S.x i‖) ≤ siteDistD S.N zMap (S.x i) s := by
          have h4000 : (1 / 4000 : ℝ) = (1 / 250 : ℝ) / 16 := by norm_num
          rw [h4000]; exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans h1
        unfold siteDistD at h2
        have hrew : ‖1 - zMap s / S.x i‖ = ‖zMap s - S.x i‖ / ‖S.x i‖ := by
          have hx0 := S.hx_ne i
          have : 1 - zMap s / S.x i = -(zMap s - S.x i) / S.x i := by field_simp [hx0]; ring
          rw [this, norm_div, norm_neg]
        rw [hrew, le_div_iff₀ (norm_pos_iff.mpr (S.hx_ne i))]
        have h3 : (1 / 4000 : ℝ) * ‖S.x i‖ ≤ ‖zMap s - S.x i‖ :=
          le_of_mul_le_mul_left (by linarith only [h2] : (S.N : ℝ) * ((1 / 4000 : ℝ) * ‖S.x i‖) ≤ (S.N : ℝ) * ‖zMap s - S.x i‖) hN_pos
        have he10 : Real.exp (-10) ≤ 1 / 4000 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          have hc : (1 / 4000 : ℝ)⁻¹ ≤ (2.7 : ℝ) ^ 10 := by norm_num
          exact hc.trans (pow_le_pow_left₀ (by norm_num) h27 10)
        exact (mul_le_mul_of_nonneg_right he10 (norm_nonneg _)).trans h3
      have hprod : Real.exp (-(10 * (S.k : ℝ))) ≤ ‖innerProd S.x (zMap s)‖ := by
        unfold innerProd; rw [norm_prod]
        have h1 := finset_prod_le_prod_nonneg' Finset.univ _ _ (fun _ _ => (Real.exp_pos (-10 : ℝ)).le) (fun i _ => hfac i)
        have heq : (∏ _i : Fin S.k, Real.exp (-10 : ℝ)) = Real.exp (-(10 * (S.k : ℝ))) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]; congr 1; ring
        rwa [heq] at h1
      have hl := Real.log_le_log (Real.exp_pos _) hprod
      rwa [Real.log_exp] at hl
    have hlog_err := (abs_le.mp h62.2.2.1).1
    have hs_re_hi : s.re ≤ 5 * (1 / 100 : ℝ) * ρ := by
      rw [hs_re]; nlinarith only [ht.2, hsin_hi, ht_pos, hρ_pos]
    have h10k_le : 10 * (S.k : ℝ) + (10 : ℝ)⁻¹ ^ 4 ≤ (1 / 10 : ℝ) * (1 / 100 : ℝ) * ρ := by
      have hkl : (S.k : ℝ) ≤ (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) := by nlinarith only [hk_pos, hlog_ge1]
      have h1_le : (1 : ℝ) ≤ (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) := by
        have hk1' : (1 : ℝ) ≤ (S.k : ℝ) := by exact_mod_cast hk1
        nlinarith only [hk1', hlog_ge1]
      have hc : (11 : ℝ) ≤ (1 / 10 : ℝ) * (1 / 100 : ℝ) * (2 * (10 : ℝ) ^ 10) := by norm_num
      have hkl_pos : 0 < (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) := mul_pos hk_pos (by linarith only [hlog_ge1])
      have h1 : 11 * ((S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))) ≤ (1 / 10 : ℝ) * (1 / 100 : ℝ) * (2 * ρ_in) := by
        calc 11 * ((S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))))
            ≤ ((1 / 10 : ℝ) * (1 / 100 : ℝ) * (2 * (10 : ℝ) ^ 10)) * ((S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))) :=
              mul_le_mul_of_nonneg_right hc hkl_pos.le
          _ = (1 / 10 : ℝ) * (1 / 100 : ℝ) * (2 * ρ_in) := by dsimp [ρ_in]; ring
      have h2 : (1 / 10 : ℝ) * (1 / 100 : ℝ) * (2 * ρ_in) ≤ (1 / 10 : ℝ) * (1 / 100 : ℝ) * ρ :=
        mul_le_mul_of_nonneg_left hρ_lo (by norm_num)
      linarith only [hkl, h1_le, h1, h2]
    linarith only [hlog_err, hlogZN_nn, hlogE_lo, hs_re_hi, h10k_le]
  -- Step 7: `Λ₀ := lambdaCount S.N S.k S.x (16 * R₁)` and the `R₁` bounds for Lemma 6.2(c):
  set Λ₀ : ℝ := lambdaCount S.N S.k S.x (16 * R₁)
  have hΛ₀_le : 0 ≤ Λ₀ ∧ Λ₀ ≤ 10 * (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) := by
    refine ⟨?_, ?_⟩
    · dsimp [Λ₀]; unfold lambdaCount
      refine Finset.sum_nonneg (fun i _ => Real.log_nonneg ?_)
      have : 0 ≤ 16 * R₁ / ((S.N : ℝ) * ‖S.x i‖) := by positivity
      linarith only [this]
    · have h16 : 16 * R₁ ≤ 2 * (S.N : ℝ) := by dsimp [R₁]; linarith only [hN_pos]
      exact r3_lambda_le_klog S hk_big (by positivity) h16
  have hL_upper_R₁ : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), F_poly.eval (zMap s) ≠ 0 →
      Real.log ‖F_poly.eval (zMap s)‖ + s.re ≤ Λ₀ + 10 * (S.k : ℝ) := by
    intro s hs hne
    have hs8 : ‖s‖ < 8 * R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hs
    have hs4R0 : ‖s‖ ≤ 4 * R₀ := by linarith only [hs8, h64R1_lt_R0, hR1_pos]
    have h1 := hF_log_upper_gen s hs4R0 hne
    have h4k_le : 4 * (S.k : ℝ) ≤ R₁ := by
      have hm := mul_le_mul_of_nonneg_right hkN_le hN_pos.le
      have hrew : (S.k : ℝ) / (S.N : ℝ) * (S.N : ℝ) = (S.k : ℝ) := by field_simp [hN_pos.ne']
      rw [hrew] at hm
      have hc : 4 * (2 * (10 : ℝ)⁻¹ ^ 40) ≤ (10 : ℝ)⁻¹ ^ 9 := by norm_num
      calc 4 * (S.k : ℝ) ≤ 4 * ((2 * (10 : ℝ)⁻¹ ^ 40) * (S.N : ℝ)) := mul_le_mul_of_nonneg_left hm (by norm_num)
        _ = (4 * (2 * (10 : ℝ)⁻¹ ^ 40)) * (S.N : ℝ) := by ring
        _ ≤ R₁ := mul_le_mul_of_nonneg_right hc hN_pos.le
    have hLam_cmp : lambdaCount S.N S.k S.x (2 * ‖s‖ + 4 * (S.k : ℝ)) ≤ Λ₀ + (S.k : ℝ) := by
      dsimp [Λ₀]; unfold lambdaCount
      have hsum : ∑ i : Fin S.k, Real.log (1 + (2 * ‖s‖ + 4 * (S.k : ℝ)) / ((S.N : ℝ) * ‖S.x i‖)) ≤
          ∑ i : Fin S.k, (Real.log (1 + 16 * R₁ / ((S.N : ℝ) * ‖S.x i‖)) + 1) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hd_pos : 0 < (S.N : ℝ) * ‖S.x i‖ := mul_pos hN_pos (norm_pos_iff.mpr (S.hx_ne i))
        have harg : 1 + (2 * ‖s‖ + 4 * (S.k : ℝ)) / ((S.N : ℝ) * ‖S.x i‖) ≤
            2 * (1 + 16 * R₁ / ((S.N : ℝ) * ‖S.x i‖)) := by
          have h17 : 2 * ‖s‖ + 4 * (S.k : ℝ) ≤ 32 * R₁ := by linarith only [hs8, h4k_le, hR1_pos]
          have hdiv := div_le_div_of_nonneg_right h17 hd_pos.le
          have hrew : 2 * (16 * R₁ / ((S.N : ℝ) * ‖S.x i‖)) = 32 * R₁ / ((S.N : ℝ) * ‖S.x i‖) := by ring
          linarith only [hdiv, hrew]
        have hl := Real.log_le_log (by positivity) harg
        rw [Real.log_mul (by norm_num) (by positivity)] at hl
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
        linarith only [hl, hlog2]
      rw [Finset.sum_add_distrib] at hsum; simpa using hsum
    have h2_le : (2 : ℝ) ≤ 9 * (S.k : ℝ) := by
      have hk1' : (1 : ℝ) ≤ (S.k : ℝ) := by exact_mod_cast hk1
      linarith only [hk1']
    linarith only [h1, hLam_cmp, h2_le]
  have h62_R₁ := h62b_cone (1 / 2) (by norm_num) le_rfl (R₁ : ℂ)
    (by rw [Complex.norm_real, Real.norm_of_nonneg hR1_pos.le]; linarith only [hρin_lt_R1, hρin_pos])
    (by rw [Complex.norm_real, Real.norm_of_nonneg hR1_pos.le]; linarith only [h64R1_lt_R0, hR1_pos])
    (by rw [Complex.norm_real, Real.norm_of_nonneg hR1_pos.le, Complex.ofReal_re]; linarith only [hR1_pos])
  have hF_p_ne_R₁ : F_poly.eval (zMap (R₁ : ℂ)) ≠ 0 := h62_R₁.2.1
  have hE_p_ne_R₁ : E_poly.eval (zMap (R₁ : ℂ)) ≠ 0 := by
    rw [hE_eq]; unfold innerProd
    refine Finset.prod_ne_zero_iff.mpr (fun i _ h0 => ?_)
    have heq : zMap (R₁ : ℂ) = S.x i := (div_eq_one_iff_eq (S.hx_ne i)).mp (sub_eq_zero.mp h0).symm
    have h1 := h62_R₁.1 i; unfold siteDistD at h1; rw [heq, sub_self, norm_zero, mul_zero] at h1
    have hpos : 0 < ((1 / 2 : ℝ) / 16) * max ‖(R₁ : ℂ)‖ ((S.N : ℝ) * ‖S.x i‖) :=
      mul_pos (by norm_num) (lt_of_lt_of_le (by rw [Complex.norm_real, Real.norm_of_nonneg hR1_pos.le]; exact hR1_pos) (le_max_left _ _))
    linarith only [h1, hpos]
  have hE_p_7 : Λ₀ - 7 * (S.k : ℝ) ≤ Real.log ‖innerProd S.x (zMap (R₁ : ℂ))‖ := by
    unfold innerProd; rw [norm_prod]
    have hpos_i : ∀ i : Fin S.k, 0 < ‖1 - zMap (R₁ : ℂ) / S.x i‖ := by
      intro i
      have h1 := h62_R₁.1 i
      have hpos : 0 < siteDistD S.N zMap (S.x i) (R₁ : ℂ) :=
        lt_of_lt_of_le (mul_pos (by norm_num) (lt_of_lt_of_le (mul_pos hN_pos (norm_pos_iff.mpr (S.hx_ne i))) (le_max_right _ _))) h1
      unfold siteDistD at hpos
      have hne : zMap (R₁ : ℂ) ≠ S.x i := fun heq => by rw [heq, sub_self, norm_zero, mul_zero] at hpos; exact lt_irrefl 0 hpos
      refine norm_pos_iff.mpr (fun h0 => hne ((div_eq_one_iff_eq (S.hx_ne i)).mp (sub_eq_zero.mp h0).symm))
    rw [Real.log_prod (fun i _ => (hpos_i i).ne')]
    dsimp [Λ₀]; unfold lambdaCount
    have hterm : ∀ i : Fin S.k,
        Real.log (1 + 16 * R₁ / ((S.N : ℝ) * ‖S.x i‖)) - 7 ≤ Real.log ‖1 - zMap (R₁ : ℂ) / S.x i‖ := by
      intro i
      have h1 := h62_R₁.1 i
      have hd_pos : 0 < (S.N : ℝ) * ‖S.x i‖ := mul_pos hN_pos (norm_pos_iff.mpr (S.hx_ne i))
      have hmax : (1 + 16 * R₁ / ((S.N : ℝ) * ‖S.x i‖)) * ((S.N : ℝ) * ‖S.x i‖) ≤
          17 * max ‖(R₁ : ℂ)‖ ((S.N : ℝ) * ‖S.x i‖) := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ hd_pos.ne']
        have hRnorm : ‖(R₁ : ℂ)‖ = R₁ := by rw [Complex.norm_real, Real.norm_of_nonneg hR1_pos.le]
        have hle1 : (S.N : ℝ) * ‖S.x i‖ ≤ max ‖(R₁ : ℂ)‖ ((S.N : ℝ) * ‖S.x i‖) := le_max_right _ _
        have hle2 : R₁ ≤ max ‖(R₁ : ℂ)‖ ((S.N : ℝ) * ‖S.x i‖) := by
          calc R₁ = ‖(R₁ : ℂ)‖ := hRnorm.symm
            _ ≤ max ‖(R₁ : ℂ)‖ ((S.N : ℝ) * ‖S.x i‖) := le_max_left _ _
        linarith only [hle1, hle2]
      have hratio : 1 + 16 * R₁ / ((S.N : ℝ) * ‖S.x i‖) ≤ 544 * ‖1 - zMap (R₁ : ℂ) / S.x i‖ := by
        have hrew : ‖1 - zMap (R₁ : ℂ) / S.x i‖ = siteDistD S.N zMap (S.x i) (R₁ : ℂ) / ((S.N : ℝ) * ‖S.x i‖) := by
          unfold siteDistD
          have hx0 := S.hx_ne i
          have : 1 - zMap (R₁ : ℂ) / S.x i = -(zMap (R₁ : ℂ) - S.x i) / S.x i := by field_simp [hx0]; ring
          rw [this, norm_div, norm_neg]; field_simp [hN_pos.ne', (norm_pos_iff.mpr hx0).ne']
        rw [hrew, ← mul_div_assoc, le_div_iff₀ hd_pos]
        have h32 : 17 * max ‖(R₁ : ℂ)‖ ((S.N : ℝ) * ‖S.x i‖) ≤ 544 * siteDistD S.N zMap (S.x i) (R₁ : ℂ) := by
          linarith only [h1]
        exact hmax.trans h32
      have hl := Real.log_le_log (by positivity) hratio
      rw [Real.log_mul (by norm_num) (hpos_i i).ne'] at hl
      have hlog544 : Real.log 544 ≤ 7 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        have hc : (544 : ℝ) ≤ (2.7 : ℝ) ^ 7 := by norm_num
        exact hc.trans (pow_le_pow_left₀ (by norm_num) h27 7)
      linarith only [hl, hlog544]
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
    rw [Finset.sum_sub_distrib] at hsum; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith only [hsum]
  have hE_p_R₁ : Λ₀ - 10 * (S.k : ℝ) ≤ Real.log ‖E_poly.eval (zMap (R₁ : ℂ))‖ := by
    rw [hE_eq]; linarith only [hE_p_7, hk_pos]
  have hL_p_R₁ : Λ₀ - 10 * (S.k : ℝ) ≤ Real.log ‖F_poly.eval (zMap (R₁ : ℂ))‖ + ((R₁ : ℂ)).re := by
    have hlog_err := (abs_le.mp h62_R₁.2.2.1).1
    have hk1' : (1 : ℝ) ≤ (S.k : ℝ) := by exact_mod_cast hk1
    have hc : (10 : ℝ)⁻¹ ^ 4 ≤ 3 * (S.k : ℝ) := by linarith only [hk1']
    linarith only [hlog_err, hlogZN_nn, hE_p_7, hc]
  have hE_upper_R₁ : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), Real.log ‖E_poly.eval (zMap s)‖ ≤ Λ₀ + 10 * (S.k : ℝ) := by
    intro s hs
    by_cases h0 : E_poly.eval (zMap s) = 0
    · rw [h0, norm_zero, Real.log_zero]; linarith only [hΛ₀_le.1, hk_pos]
    · have hs8 : ‖s‖ < 8 * R₁ := by simpa [Metric.mem_ball, dist_zero_right] using hs
      have hs_ball : s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (S.N : ℝ)) := by
        rw [Metric.mem_ball, dist_zero_right]; dsimp [R₁, h₀] at hs8 ⊢; linarith only [hs8, hN_pos]
      have hzs_le : ‖zMap s‖ ≤ (2 / (S.N : ℝ)) * (8 * R₁) :=
        (hzMap_spec s hs_ball).2.2.1.trans (mul_le_mul_of_nonneg_left hs8.le (by positivity))
      have hE_le : ‖E_poly.eval (zMap s)‖ ≤ ∏ i : Fin S.k, (1 + 16 * R₁ / ((S.N : ℝ) * ‖S.x i‖)) := by
        rw [hE_eq]; unfold innerProd; rw [norm_prod]
        refine finset_prod_le_prod_nonneg' Finset.univ _ _ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
        calc ‖1 - zMap s / S.x i‖ ≤ ‖(1 : ℂ)‖ + ‖zMap s / S.x i‖ := norm_sub_le _ _
          _ = 1 + ‖zMap s‖ / ‖S.x i‖ := by rw [norm_one, norm_div]
          _ ≤ 1 + (2 / (S.N : ℝ)) * (8 * R₁) / ‖S.x i‖ := add_le_add le_rfl (div_le_div_of_nonneg_right hzs_le (norm_nonneg _))
          _ = 1 + 16 * R₁ / ((S.N : ℝ) * ‖S.x i‖) := by field_simp [hN_pos.ne', (norm_pos_iff.mpr (S.hx_ne i)).ne']; ring
      have hl := Real.log_le_log (norm_pos_iff.mpr h0) hE_le
      rw [Real.log_prod (fun i _ => by positivity)] at hl
      change Real.log ‖E_poly.eval (zMap s)‖ ≤ Λ₀ at hl
      linarith only [hl, hk_pos]
  have hZN_R₁ : |Real.log (‖Z‖ / (S.N : ℝ))| ≤ 10 * (S.k : ℝ) := by
    rw [abs_of_nonneg hlogZN_nn]
    have hk1' : (1 : ℝ) ≤ (S.k : ℝ) := by exact_mod_cast hk1
    linarith only [hlogZN_le1, hk1']
  -- Step 8: Local chart `s_loc` and local germ `w₀` near `0`:
  have hF_eval_μ : ∀ z : ℂ, F_poly.eval (S.μ₁ * z) = 1 - Z * S.μ₁ * normalizedEval d c z := by
    intro z
    rw [hF_eq (S.μ₁ * z), S.hG_eq (S.μ₁ * z), mul_div_cancel_left₀ z S.hμ₁_ne, mul_sub,
      hZ_eq, inv_mul_cancel₀ (fun h0 => hZ_ne (by rw [hZ_eq, h0, inv_zero]))]
    ring
  obtain ⟨ζ, hζ_cont, hζ_inj, hζ_spec, hζ_uniq⟩ :=
    r3_local_chart_contraction hd2 c hA S.hμ₁_ne F_poly hF_eval_μ hlam_close happrox
  let s_loc : ℂ → ℂ := fun w => sigmaCoord S.α (S.μ₁ * ζ w)
  set W_S : Set ℂ := {w : ℂ | 0 < w.re ∧ w.re ≤ 2 ∧ |w.im| ≤ 1000}
  have hWS_sub : W_S ⊆ {w : ℂ | -1 ≤ w.re ∧ w.re ≤ 3 ∧ |w.im| ≤ 1100} := fun w hw =>
    ⟨by linarith only [hw.1], by linarith only [hw.2.1], by linarith only [hw.2.2]⟩
  have hμζ_small : ∀ w ∈ W_S, S.μ₁ * ζ w ∈ Metric.ball (0 : ℂ) (4 * h₀) ∧
      sigmaCoord S.α (S.μ₁ * ζ w) ∈ Metric.ball (0 : ℂ) (2 * h₀ * (S.N : ℝ)) ∧
      ‖s_loc w‖ ≤ ρ_in := by
    intro w hw
    have hw_big := hWS_sub hw
    have hw_norm : ‖w‖ ≤ 1002 := by
      have hre_abs : |w.re| ≤ 2 := abs_le.mpr ⟨by linarith only [hw.1], hw.2.1⟩
      linarith only [Complex.norm_le_abs_re_add_abs_im w, hre_abs, hw.2.2]
    have hζ_norm : ‖ζ w‖ ≤ 1003 := by
      have h1 := (hζ_spec w hw_big).1
      have htri : ‖ζ w‖ ≤ ‖A_d * w‖ + ‖ζ w - A_d * w‖ := by
        have := norm_add_le (A_d * w) (ζ w - A_d * w); simpa using this
      rw [norm_mul, hA, one_mul] at htri
      have he : Real.exp (-80) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith only [htri, hw_norm, h1, he]
    have hμ_hi : ‖S.μ₁‖ ≤ (2 : ℝ) / (S.N : ℝ) :=
      S.hμ₁_hi.trans (div_le_div_of_nonneg_right (by norm_num) hN_pos.le)
    have hμζ_norm : ‖S.μ₁ * ζ w‖ ≤ 2006 / (S.N : ℝ) := by
      rw [norm_mul]
      have hm := mul_le_mul hμ_hi hζ_norm (norm_nonneg _) (by positivity)
      have hrew : 2 / (S.N : ℝ) * 1003 = 2006 / (S.N : ℝ) := by ring
      linarith only [hm, hrew]
    have hmem_4h : S.μ₁ * ζ w ∈ Metric.ball (0 : ℂ) (4 * h₀) := by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : 2006 / (S.N : ℝ) < 4 * h₀ := by
        rw [div_lt_iff₀ hN_pos]
        have hc : (2006 : ℝ) < 4 * (10 : ℝ)⁻¹ ^ 3 * (10 : ℝ) ^ 99 := by norm_num
        have hm := mul_le_mul_of_nonneg_left hN_big (by positivity : (0 : ℝ) ≤ 4 * (10 : ℝ)⁻¹ ^ 3)
        dsimp [h₀]; linarith only [hc, hm]
      exact lt_of_le_of_lt hμζ_norm h1
    have hlin := r3_sigmaCoord_close_linear S hk_big hmem_4h
    have hs_norm : ‖s_loc w‖ ≤ 2500 := by
      dsimp [s_loc]
      have htri : ‖sigmaCoord S.α (S.μ₁ * ζ w)‖ ≤ ‖(S.N : ℂ) * (S.μ₁ * ζ w)‖ + ‖sigmaCoord S.α (S.μ₁ * ζ w) - (S.N : ℂ) * (S.μ₁ * ζ w)‖ := by
        have := norm_add_le ((S.N : ℂ) * (S.μ₁ * ζ w)) (sigmaCoord S.α (S.μ₁ * ζ w) - (S.N : ℂ) * (S.μ₁ * ζ w))
        simpa using this
      rw [norm_mul, Complex.norm_natCast] at htri
      have hmul := mul_le_mul_of_nonneg_left hμζ_norm hN_pos.le
      rw [mul_div_cancel₀ _ hN_pos.ne'] at hmul
      linarith only [htri, hlin, hmul]
    have hmem_s : sigmaCoord S.α (S.μ₁ * ζ w) ∈ Metric.ball (0 : ℂ) (2 * h₀ * (S.N : ℝ)) := by
      rw [Metric.mem_ball, dist_zero_right]
      have hc : (2500 : ℝ) < 2 * (10 : ℝ)⁻¹ ^ 3 * (10 : ℝ) ^ 99 := by norm_num
      have hm := mul_le_mul_of_nonneg_left hN_big (by positivity : (0 : ℝ) ≤ 2 * (10 : ℝ)⁻¹ ^ 3)
      dsimp [h₀] at hm ⊢; exact lt_of_le_of_lt hs_norm (by linarith only [hc, hm])
    have hs_le_ρin : ‖s_loc w‖ ≤ ρ_in := by
      have hk1' : (1 : ℝ) ≤ (S.k : ℝ) := by exact_mod_cast hk1
      have hkl : (1 : ℝ) ≤ (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) := by nlinarith only [hk1', hlog_ge1]
      have hc : (2500 : ℝ) ≤ (10 : ℝ) ^ 10 := by norm_num
      have hρ_ge : (10 : ℝ) ^ 10 ≤ ρ_in := by dsimp [ρ_in]; nlinarith only [hkl]
      linarith only [hs_norm, hc, hρ_ge]
    exact ⟨hmem_4h, hmem_s, hs_le_ρin⟩
  have hs_loc_cont : ContinuousOn s_loc W_S := by
    have hmul_c : ContinuousOn (fun w => S.μ₁ * ζ w) W_S := continuousOn_const.mul (hζ_cont.mono hWS_sub)
    exact hσ_diff.continuousOn.comp hmul_c (fun w hw => (hμζ_small w hw).1)
  have hs_loc_inj : InjOn s_loc W_S := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 := hzMap_left_inv (S.μ₁ * ζ w₁) (hμζ_small w₁ hw₁).1 (hμζ_small w₁ hw₁).2.1
    have h2 := hzMap_left_inv (S.μ₁ * ζ w₂) (hμζ_small w₂ hw₂).1 (hμζ_small w₂ hw₂).2.1
    have hzeq : S.μ₁ * ζ w₁ = S.μ₁ * ζ w₂ := by rw [← h1, ← h2]; exact congrArg zMap heq
    exact hζ_inj (hWS_sub hw₁) (hWS_sub hw₂) (mul_left_cancel₀ S.hμ₁_ne hzeq)
  have hs_loc_spec : ∀ w : ℂ, 0 < w.re → w.re ≤ 2 → |w.im| ≤ 1000 →
      ‖s_loc w‖ ≤ ρ_in ∧ F_poly.eval (zMap (s_loc w)) = Complex.exp (-w) ∧
      deriv (fun s => F_poly.eval (zMap s)) (s_loc w) ≠ 0 := by
    intro w h1 h2 h3
    have hw : w ∈ W_S := ⟨h1, h2, h3⟩
    have hsm := hμζ_small w hw
    have hz_eq : zMap (s_loc w) = S.μ₁ * ζ w := hzMap_left_inv (S.μ₁ * ζ w) hsm.1 hsm.2.1
    have hsp := hζ_spec w (hWS_sub hw)
    refine ⟨hsm.2.2, by rw [hz_eq]; exact hsp.2.1, ?_⟩
    have hd : HasDerivAt (fun s => F_poly.eval (zMap s))
        (F_poly.derivative.eval (zMap (s_loc w)) * deriv zMap (s_loc w)) (s_loc w) := by
      have hz_d := (hzMap_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hsm.2.1)).hasDerivAt
      simpa [Function.comp_def] using (F_poly.hasDerivAt (zMap (s_loc w))).comp (s_loc w) hz_d
    rw [hd.deriv, hz_eq]
    exact mul_ne_zero hsp.2.2 (hzMap_dne (s_loc w) hsm.2.1)
  -- Local germ `w₀ s := -Complex.log (F_poly.eval (zMap s))` on `B(0, 1/20)`:
  let w₀ : ℂ → ℂ := fun s => -Complex.log (F_poly.eval (zMap s))
  have hw₀_small_ball : ∀ s ∈ Metric.ball (0 : ℂ) (1 / 20),
      s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (S.N : ℝ)) ∧
      ‖zMap s / S.μ₁‖ ≤ 1 / 15 ∧
      ‖F_poly.eval (zMap s) - Complex.exp (-(zMap s / S.μ₁) / A_d)‖ ≤ 100 * Real.exp (-100) ∧
      ‖F_poly.eval (zMap s) - 1‖ ≤ 1 / 4 := by
    intro s hs
    have hs_lt : ‖s‖ < 1 / 20 := by simpa [Metric.mem_ball, dist_zero_right] using hs
    have hs_big : s ∈ Metric.ball (0 : ℂ) (2 * h₀ * (S.N : ℝ)) := by
      rw [Metric.mem_ball, dist_zero_right]
      have hc : (1 / 20 : ℝ) ≤ 2 * (10 : ℝ)⁻¹ ^ 3 * (10 : ℝ) ^ 99 := by norm_num
      have hm := mul_le_mul_of_nonneg_left hN_big (by positivity : (0 : ℝ) ≤ 2 * (10 : ℝ)⁻¹ ^ 3)
      dsimp [h₀] at hm ⊢; linarith only [hs_lt, hc, hm]
    have hzs_ball : zMap s ∈ Metric.ball (0 : ℂ) (4 * h₀) := (hzMap_spec s hs_big).1
    have hlin := r3_sigmaCoord_close_linear S hk_big hzs_ball
    rw [(hzMap_spec s hs_big).2.1] at hlin
    have hNzs : (S.N : ℝ) * ‖zMap s‖ ≤ (10 / 9 : ℝ) * (1 / 20) := by
      have htri := norm_sub_norm_le ((S.N : ℂ) * zMap s) s
      rw [norm_sub_rev, norm_mul, Complex.norm_natCast] at htri
      linarith only [htri, hlin, hs_lt]
    have hμ_lo : (9 / 10 : ℝ) / (S.N : ℝ) ≤ ‖S.μ₁‖ :=
      (div_le_div_of_nonneg_right (by norm_num) hN_pos.le).trans S.hμ₁_lo
    have hzμ_le : ‖zMap s / S.μ₁‖ ≤ 1 / 15 := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr S.hμ₁_ne)]
      have h1 : (S.N : ℝ) * ‖zMap s‖ ≤ (S.N : ℝ) * ((1 / 15 : ℝ) * ‖S.μ₁‖) := by
        have h2 := mul_le_mul_of_nonneg_left hμ_lo (show (0 : ℝ) ≤ (1 / 15 : ℝ) * (S.N : ℝ) by positivity)
        have hrew : (1 / 15 : ℝ) * (S.N : ℝ) * ((9 / 10 : ℝ) / (S.N : ℝ)) = 3 / 50 := by field_simp [hN_pos.ne']; ring
        rw [hrew] at h2
        have h3 : (10 / 9 : ℝ) * (1 / 20) ≤ 3 / 50 := by norm_num
        linarith only [hNzs, h2, h3]
      exact le_of_mul_le_mul_left h1 hN_pos
    set u : ℂ := zMap s / S.μ₁
    have hu_4S : ‖u‖ ≤ 4 * (4 * Real.exp (8 * (10 : ℝ) ^ 16)) := by
      have he : (1 : ℝ) ≤ Real.exp (8 * (10 : ℝ) ^ 16) := Real.one_le_exp (by positivity)
      linarith only [hzμ_le, he]
    have hP := happrox u hu_4S
    have hFE_rew : F_poly.eval (zMap s) - Complex.exp (-u / A_d) =
        -(Z * S.μ₁ * A_d - 1) * (1 - Complex.exp (-u / A_d)) -
        Z * S.μ₁ * (normalizedEval d c u - A_d * (1 - Complex.exp (-u / A_d))) := by
      have h1 : F_poly.eval (zMap s) = 1 - Z * S.μ₁ * normalizedEval d c u := by
        have : S.μ₁ * u = zMap s := mul_div_cancel₀ _ S.hμ₁_ne
        rw [← this, hF_eval_μ u]
      rw [h1]; ring
    have hexp_u : ‖Complex.exp (-u / A_d) - 1‖ ≤ 2 / 15 := by
      have hnorm : ‖-u / A_d‖ ≤ 1 / 15 := by rw [norm_div, norm_neg, hA, div_one]; exact hzμ_le
      have hc := Complex.norm_exp_sub_one_le (x := -u / A_d) (by linarith only [hnorm])
      linarith only [hc, hnorm]
    have hE_small : ‖F_poly.eval (zMap s) - Complex.exp (-u / A_d)‖ ≤ 100 * Real.exp (-100) := by
      rw [hFE_rew]
      have hZμ : ‖Z * S.μ₁‖ ≤ 2 := by
        have h1 : ‖Z * S.μ₁‖ = ‖Z * S.μ₁ * A_d‖ := by rw [norm_mul (Z * S.μ₁) A_d, hA, mul_one]
        have htri : ‖Z * S.μ₁ * A_d‖ ≤ 1 + ‖Z * S.μ₁ * A_d - 1‖ := by
          have := norm_add_le (1 : ℂ) (Z * S.μ₁ * A_d - 1); rw [norm_one] at this; simpa using this
        have he : Real.exp (-100) ≤ 1 / 10 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith [Real.add_one_le_exp (100 : ℝ)]
        linarith only [h1, htri, hlam_close, he]
      have h1me : ‖1 - Complex.exp (-u / A_d)‖ ≤ 1 := by rw [norm_sub_rev]; linarith only [hexp_u]
      have ht1 : ‖-(Z * S.μ₁ * A_d - 1) * (1 - Complex.exp (-u / A_d))‖ ≤ 4 * Real.exp (-100) := by
        rw [norm_mul, norm_neg]
        have hm := mul_le_mul hlam_close h1me (norm_nonneg _) (by positivity)
        linarith only [hm]
      have ht2 : ‖Z * S.μ₁ * (normalizedEval d c u - A_d * (1 - Complex.exp (-u / A_d)))‖ ≤ Real.exp (-100) := by
        rw [norm_mul]
        have h4S : Real.exp (-4 * (4 * Real.exp (8 * (10 : ℝ) ^ 16))) ≤ Real.exp (-100) := by
          refine Real.exp_le_exp.mpr ?_
          have h100 : (10 : ℝ) ≤ Real.exp (8 * (10 : ℝ) ^ 16) := by linarith [Real.add_one_le_exp (8 * (10 : ℝ) ^ 16 : ℝ)]
          linarith only [h100]
        have hm := mul_le_mul hZμ hP (norm_nonneg _) (by norm_num)
        have hc : 2 * (10 : ℝ)⁻¹ ^ 6 ≤ 1 := by norm_num
        calc ‖Z * S.μ₁‖ * ‖normalizedEval d c u - A_d * (1 - Complex.exp (-u / A_d))‖
            ≤ 2 * ((10 : ℝ)⁻¹ ^ 6 * Real.exp (-4 * (4 * Real.exp (8 * (10 : ℝ) ^ 16)))) := hm
          _ = (2 * (10 : ℝ)⁻¹ ^ 6) * Real.exp (-4 * (4 * Real.exp (8 * (10 : ℝ) ^ 16))) := by ring
          _ ≤ 1 * Real.exp (-100) := mul_le_mul hc h4S (Real.exp_pos _).le (by norm_num)
          _ = Real.exp (-100) := one_mul _
      calc ‖-(Z * S.μ₁ * A_d - 1) * (1 - Complex.exp (-u / A_d)) -
              Z * S.μ₁ * (normalizedEval d c u - A_d * (1 - Complex.exp (-u / A_d)))‖
          ≤ 4 * Real.exp (-100) + Real.exp (-100) := (norm_sub_le _ _).trans (add_le_add ht1 ht2)
        _ ≤ 100 * Real.exp (-100) := by linarith [Real.exp_pos (-100 : ℝ)]
    have hF_sub1 : ‖F_poly.eval (zMap s) - 1‖ ≤ 1 / 4 := by
      have he : 100 * Real.exp (-100) ≤ 1 / 100 := by
        rw [Real.exp_neg]
        have h100 : (10000 : ℝ) ≤ Real.exp 100 := by
          have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h10 : (2.7 : ℝ) ^ 10 ≤ Real.exp 10 := by
            rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (by norm_num) h27 10
          have hc : (10000 : ℝ) ≤ (2.7 : ℝ) ^ 10 := by norm_num
          linarith [hc, h10, Real.exp_le_exp.mpr (by norm_num : (10 : ℝ) ≤ 100)]
        have hinv : (Real.exp 100)⁻¹ ≤ (10000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h100
        linarith only [hinv]
      have htri : ‖F_poly.eval (zMap s) - 1‖ ≤ ‖F_poly.eval (zMap s) - Complex.exp (-u / A_d)‖ + ‖Complex.exp (-u / A_d) - 1‖ := by
        have hid : F_poly.eval (zMap s) - 1 = (F_poly.eval (zMap s) - Complex.exp (-u / A_d)) + (Complex.exp (-u / A_d) - 1) := by ring
        rw [hid]; exact norm_add_le _ _
      linarith only [htri, hE_small, he, hexp_u]
    exact ⟨hs_big, hzμ_le, hE_small, hF_sub1⟩
  have hw₀_diff : DifferentiableOn ℂ w₀ (Metric.ball 0 (1 / 20)) := by
    intro s hs
    have hsm := hw₀_small_ball s hs
    have hre_pos : 0 < (F_poly.eval (zMap s)).re := by
      have h1 := Complex.abs_re_le_norm (F_poly.eval (zMap s) - 1)
      rw [Complex.sub_re, Complex.one_re] at h1
      linarith only [(abs_le.mp (h1.trans hsm.2.2.2)).1]
    have hF_d : DifferentiableAt ℂ (fun w => F_poly.eval (zMap w)) s :=
      (F_poly.differentiableAt).comp s (hzMap_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hsm.1))
    have hlog_d : DifferentiableAt ℂ (fun w => Complex.log (F_poly.eval (zMap w))) s := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_log (Or.inl hre_pos)).differentiableAt.comp s hF_d
    exact hlog_d.neg.differentiableWithinAt
  have hw₀_0 : w₀ 0 = 0 := by dsimp [w₀]; rw [hzMap_0, hF0, Complex.log_one, neg_zero]
  have hw₀_d0 : deriv w₀ 0 = Z / deriv (sigmaCoord S.α) 0 := by
    have h0_big : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * h₀ * (S.N : ℝ)) := Metric.mem_ball_self (by positivity)
    have hF0_d : HasDerivAt (fun w => F_poly.eval (zMap w)) (-Z / deriv (sigmaCoord S.α) 0) 0 := by
      have h1 := hFs_deriv 0 h0_big
      rw [hzMap_0] at h1
      have hB0 : outerProd S.α 0 = 1 := by unfold outerProd; simp
      have hE0 : innerProd S.x 0 = 1 := by unfold innerProd; simp
      have hz0_d : deriv zMap 0 = (deriv (sigmaCoord S.α) 0)⁻¹ := by
        have h2 := (hzMap_spec 0 h0_big).2.2.2.1; rw [hzMap_0] at h2; exact h2.deriv
      rw [hB0, hE0, hz0_d] at h1
      exact h1.congr_deriv (by ring)
    have hlog_d : HasDerivAt w₀ (-(1 : ℂ)⁻¹ * (-Z / deriv (sigmaCoord S.α) 0)) 0 := by
      have hF0_val : F_poly.eval (zMap 0) = 1 := by rw [hzMap_0, hF0]
      have hlog1 : HasDerivAt Complex.log (1 : ℂ)⁻¹ (F_poly.eval (zMap 0)) := by
        rw [hF0_val]; exact Complex.hasDerivAt_log (Or.inl (by simp))
      have hc0 := HasDerivAt.comp (0 : ℂ) hlog1 hF0_d
      have hc : HasDerivAt (fun w => Complex.log (F_poly.eval (zMap w))) ((1 : ℂ)⁻¹ * (-Z / deriv (sigmaCoord S.α) 0)) 0 := hc0
      exact hc.fun_neg.congr_deriv (by ring)
    rw [hlog_d.deriv]; simp [div_eq_mul_inv]
  have hw₀_re : ∀ s ∈ Metric.ball (0 : ℂ) (1 / 20),
      (w₀ s).re = -Real.log ‖F_poly.eval (zMap s)‖ ∧ F_poly.eval (zMap s) ≠ 0 := by
    intro s hs
    have hsm := hw₀_small_ball s hs
    have hre_pos : 0 < (F_poly.eval (zMap s)).re := by
      have h1 := Complex.abs_re_le_norm (F_poly.eval (zMap s) - 1)
      rw [Complex.sub_re, Complex.one_re] at h1
      linarith only [(abs_le.mp (h1.trans hsm.2.2.2)).1]
    have hne : F_poly.eval (zMap s) ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
    exact ⟨by dsimp [w₀]; rw [Complex.log_re], hne⟩
  have hw₀_sloc : ∀ s ∈ Metric.ball (0 : ℂ) (1 / 20), 0 < (w₀ s).re →
      s_loc (w₀ s) = s ∧ (w₀ s).re ≤ 2 ∧ |(w₀ s).im| ≤ 1000 := by
    intro s hs hre_pos
    have hsm := hw₀_small_ball s hs
    have hF_ne_s : F_poly.eval (zMap s) ≠ 0 := (hw₀_re s hs).2
    -- Show `‖w₀ s‖ ≤ 1` directly from `‖F_s s - 1‖ ≤ 1/4` via `r3_log_one_sub_cubic`:
    have hw₀_norm : ‖w₀ s‖ ≤ 1 / 2 := by
      set v' : ℂ := 1 - F_poly.eval (zMap s)
      have hv'_le : ‖v'‖ ≤ 1 / 4 := by dsimp [v']; rw [norm_sub_rev]; exact hsm.2.2.2
      have hcub := r3_log_one_sub_cubic (hv'_le.trans (by norm_num))
      have h1v : 1 - v' = F_poly.eval (zMap s) := by dsimp [v']; ring
      rw [h1v] at hcub
      have htri : ‖w₀ s‖ ≤ ‖v'‖ + ‖v'‖ ^ 2 / 2 + ‖v'‖ ^ 3 := by
        dsimp [w₀]
        have hid : -Complex.log (F_poly.eval (zMap s)) =
            (-Complex.log (F_poly.eval (zMap s)) - v' - v' ^ 2 / 2) + (v' + v' ^ 2 / 2) := by ring
        rw [hid]
        have h1 := norm_add_le (-Complex.log (F_poly.eval (zMap s)) - v' - v' ^ 2 / 2) (v' + v' ^ 2 / 2)
        have h2 : ‖v' + v' ^ 2 / 2‖ ≤ ‖v'‖ + ‖v'‖ ^ 2 / 2 :=
          (norm_add_le _ _).trans (by rw [norm_div, norm_pow, Complex.norm_ofNat])
        linarith only [h1, h2, hcub]
      nlinarith only [htri, hv'_le, norm_nonneg v']
    have hw₀_re_le : (w₀ s).re ≤ 2 := (Complex.re_le_norm _).trans (by linarith only [hw₀_norm])
    have hw₀_im_le : |(w₀ s).im| ≤ 1000 := (Complex.abs_im_le_norm _).trans (by linarith only [hw₀_norm])
    have hw₀_big : w₀ s ∈ {w : ℂ | -1 ≤ w.re ∧ w.re ≤ 3 ∧ |w.im| ≤ 1100} :=
      ⟨by linarith only [hre_pos], by linarith only [hw₀_re_le], by linarith only [hw₀_im_le]⟩
    -- Prove `‖zMap s / S.μ₁ - A_d * w₀ s‖ ≤ 1 / 10` using `hE_small` and `Complex.exp_log`:
    set u : ℂ := zMap s / S.μ₁
    have hclose_u : ‖u - A_d * w₀ s‖ ≤ 1 / 10 := by
      have hexp_w0 : Complex.exp (-w₀ s) = F_poly.eval (zMap s) := by
        dsimp [w₀]; rw [neg_neg, Complex.exp_log hF_ne_s]
      have hdiff_exp : ‖Complex.exp (-w₀ s) - Complex.exp (-u / A_d)‖ ≤ 100 * Real.exp (-100) := by
        rw [hexp_w0]; exact hsm.2.2.1
      -- Divide by `exp(-u / A_d)` (norm `≥ exp(-1/15) ≥ 1/2`):
      have hexp_u_ge : (1 / 2 : ℝ) ≤ ‖Complex.exp (-u / A_d)‖ := by
        rw [Complex.norm_exp]
        have hre_u : -(1 / 15 : ℝ) ≤ (-u / A_d).re := by
          have h1 := Complex.abs_re_le_norm (-u / A_d)
          rw [norm_div, norm_neg, hA, div_one] at h1
          linarith only [(abs_le.mp (h1.trans hsm.2.1)).1]
        have he : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 15 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 15 : ℝ))]
        exact he.trans (Real.exp_le_exp.mpr hre_u)
      set δw : ℂ := -w₀ s + u / A_d
      have hδw_exp : ‖Complex.exp δw - 1‖ ≤ 200 * Real.exp (-100) := by
        have hrew : Complex.exp δw - 1 = (Complex.exp (-w₀ s) - Complex.exp (-u / A_d)) / Complex.exp (-u / A_d) := by
          dsimp [δw]; rw [sub_div, div_self (Complex.exp_ne_zero _), ← Complex.exp_sub]; congr 2; ring
        rw [hrew, norm_div, div_le_iff₀ (by linarith only [hexp_u_ge])]
        nlinarith only [hdiff_exp, hexp_u_ge, Real.exp_pos (-100 : ℝ)]
      have hδw_norm_le : ‖δw‖ ≤ 1 := by
        have h1 : ‖w₀ s‖ ≤ 1 / 2 := hw₀_norm
        have h2 : ‖u / A_d‖ ≤ 1 / 15 := by rw [norm_div, hA, div_one]; exact hsm.2.1
        dsimp [δw]; exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith only [h1, h2])
      -- Since `‖δw‖ ≤ 1 < π`, `Complex.log (Complex.exp δw) = δw`, and `‖Complex.exp δw - 1‖ ≤ 200 exp(-100) ≤ 1/100`:
      have hδw_small : ‖δw‖ ≤ 1 / 10 := by
        have hlog_eq : Complex.log (Complex.exp δw) = δw := by
          refine Complex.log_exp ?_ ?_
          · have h1 := (abs_le.mp ((Complex.abs_im_le_norm δw).trans hδw_norm_le)).1; linarith [Real.pi_gt_three]
          · have h1 := (abs_le.mp ((Complex.abs_im_le_norm δw).trans hδw_norm_le)).2; linarith [Real.pi_gt_three]
        set q' : ℂ := 1 - Complex.exp δw
        have hq'_le : ‖q'‖ ≤ 1 / 100 := by
          dsimp [q']; rw [norm_sub_rev]
          have he : 200 * Real.exp (-100) ≤ 1 / 100 := by
            rw [Real.exp_neg]
            have h100 : (20000 : ℝ) ≤ Real.exp 100 := by
              have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              have h10 : (2.7 : ℝ) ^ 10 ≤ Real.exp 10 := by
                rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
                exact pow_le_pow_left₀ (by norm_num) h27 10
              have hc : (20000 : ℝ) ≤ (2.7 : ℝ) ^ 10 := by norm_num
              linarith [hc, h10, Real.exp_le_exp.mpr (by norm_num : (10 : ℝ) ≤ 100)]
            have hinv : (Real.exp 100)⁻¹ ≤ (20000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h100
            linarith only [hinv]
          exact hδw_exp.trans he
        have hcub := r3_log_one_sub_cubic (hq'_le.trans (by norm_num))
        have h1q : 1 - q' = Complex.exp δw := by dsimp [q']; ring
        rw [h1q, hlog_eq] at hcub
        have htri : ‖-δw‖ ≤ ‖q'‖ + ‖q'‖ ^ 2 / 2 + ‖q'‖ ^ 3 := by
          have hid : -δw = (-δw - q' - q' ^ 2 / 2) + (q' + q' ^ 2 / 2) := by ring
          rw [hid]
          have h1 := norm_add_le (-δw - q' - q' ^ 2 / 2) (q' + q' ^ 2 / 2)
          have h2 : ‖q' + q' ^ 2 / 2‖ ≤ ‖q'‖ + ‖q'‖ ^ 2 / 2 :=
            (norm_add_le _ _).trans (by rw [norm_div, norm_pow, Complex.norm_ofNat])
          linarith only [h1, h2, hcub]
        rw [norm_neg] at htri; nlinarith only [htri, hq'_le, norm_nonneg q']
      have heq_u : u - A_d * w₀ s = A_d * δw := by dsimp [δw]; field_simp [hA_ne]; ring
      rw [heq_u, norm_mul, hA, one_mul]; exact hδw_small
    have hu_eq_ζ : u = ζ (w₀ s) := by
      refine hζ_uniq (w₀ s) hw₀_big u hclose_u ?_
      have h1 : S.μ₁ * u = zMap s := mul_div_cancel₀ _ S.hμ₁_ne
      rw [h1]; dsimp [w₀]; rw [neg_neg, Complex.exp_log hF_ne_s]
    have hsloc_eq : s_loc (w₀ s) = s := by
      dsimp [s_loc]; rw [← hu_eq_ζ, mul_div_cancel₀ _ S.hμ₁_ne]
      exact (hzMap_spec s hsm.1).2.1
    exact ⟨hsloc_eq, hw₀_re_le, hw₀_im_le⟩
  exact ⟨{
    S := S
    hk_big := hk_big
    β := β
    Z := Z
    zMap := zMap
    F_poly := F_poly
    E_poly := E_poly
    s_loc := s_loc
    w₀ := w₀
    Λ₀ := Λ₀
    hZ_ne := hZ_ne
    hZ_lo := hZ_lo
    hZ_hi := hZ_hi
    hZ_ratio_sq := hZ_ratio_sq
    hF_eq := hF_eq
    hE_eq := hE_eq
    hF_ne := hF_ne
    hE_ne := hE_ne
    hF0 := hF0
    hσ_d0 := hσ_d0
    hσ_d0_ne := hσ_d0_ne
    hzMap_0 := hzMap_0
    hzMap_diff := hzMap_diff
    hzMap_spec := hzMap_spec
    hzMap_bilip := hzMap_bilip
    hzMap_inj := hzMap_inj
    hzMap_dne := hzMap_dne
    hcrit_F := hcrit_F
    hzeros_simple := hzeros_simple
    hcrits_g_lt1 := hcrits_g_lt1
    hL_upper_disc := hL_upper_disc
    hsite_re_abs := hsite_re_abs
    hSig_ext := hSig_ext
    hSig_gpos := hSig_gpos
    hL_p_4rho := hL_p_4rho
    hstart_g := hstart_g
    hΛ₀_le := hΛ₀_le
    hL_upper_R₁ := hL_upper_R₁
    hF_p_ne_R₁ := hF_p_ne_R₁
    hL_p_R₁ := hL_p_R₁
    hE_upper_R₁ := hE_upper_R₁
    hE_p_ne_R₁ := hE_p_ne_R₁
    hE_p_R₁ := hE_p_R₁
    hZN_R₁ := hZN_R₁
    hs_loc_cont := hs_loc_cont
    hs_loc_inj := hs_loc_inj
    hs_loc_spec := hs_loc_spec
    hw₀_diff := hw₀_diff
    hw₀_0 := hw₀_0
    hw₀_d0 := hw₀_d0
    hw₀_re := hw₀_re
    hw₀_sloc := hw₀_sloc
    hnonsmall_re := hnonsmall_re
  }⟩


