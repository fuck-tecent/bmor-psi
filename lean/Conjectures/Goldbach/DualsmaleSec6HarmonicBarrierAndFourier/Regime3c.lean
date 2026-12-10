import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Regime3b
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.Sec6Barrier2

noncomputable section
namespace DualSmale.Sec6

open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical Polynomial

/-- Complete analytic setup for Regime 3 (`k > 10^15`), providing all inputs to
    Lemmas 6.2(c), 6.3, 6.4, 6.5, and Theorem 1.1 Fourier upper bound. -/
structure Regime3Setup (d : ℕ) (c : Fin (d - 1) → ℂ) (A_d u₀ : ℂ) where
  S : Sec6SplitData d c A_d u₀
  hk_big : 10 ^ 15 < S.k
  β : ℂ
  Z : ℂ
  zMap : ℂ → ℂ
  F_poly : ℂ[X]
  E_poly : ℂ[X]
  s_loc : ℂ → ℂ
  w₀ : ℂ → ℂ
  Λ₀ : ℝ
  hZ_ne : Z ≠ 0
  hZ_lo : ((S.N + S.k + 1 : ℕ) : ℝ) ≤ ‖Z‖
  hZ_hi : ‖Z‖ ≤ (11 / 10 : ℝ) * (S.N : ℝ)
  hZ_ratio_sq : 1 + (199 / 100 : ℝ) * ((S.k : ℝ) / (S.N : ℝ)) ≤
    ‖Z‖ ^ 2 / ‖deriv (sigmaCoord S.α) 0‖ ^ 2
  hF_eq : ∀ z : ℂ, F_poly.eval z = Z * (factoredAntideriv S.α S.x β - factoredAntideriv S.α S.x z)
  hE_eq : ∀ z : ℂ, E_poly.eval z = innerProd S.x z
  hF_ne : F_poly ≠ 0
  hE_ne : E_poly ≠ 0
  hF0 : F_poly.eval 0 = 1
  hσ_d0 : deriv (sigmaCoord S.α) 0 = (S.N : ℂ) + 1 + ((S.N : ℂ)⁻¹) * ∑ l : Fin S.N, (S.α l - 1) ^ 2
  hσ_d0_ne : deriv (sigmaCoord S.α) 0 ≠ 0
  hzMap_0 : zMap 0 = 0
  hzMap_diff : DifferentiableOn ℂ zMap (Metric.ball 0 (2 * (10 : ℝ)⁻¹ ^ 3 * (S.N : ℝ)))
  hzMap_spec : ∀ s ∈ Metric.ball (0 : ℂ) (2 * (10 : ℝ)⁻¹ ^ 3 * (S.N : ℝ)),
    zMap s ∈ Metric.ball (0 : ℂ) (4 * (10 : ℝ)⁻¹ ^ 3) ∧
    sigmaCoord S.α (zMap s) = s ∧
    ‖zMap s‖ ≤ (2 / (S.N : ℝ)) * ‖s‖ ∧
    HasDerivAt zMap ((deriv (sigmaCoord S.α) (zMap s))⁻¹) s ∧
    1 / (2 * (S.N : ℝ)) ≤ ‖deriv zMap s‖ ∧
    ‖deriv zMap s‖ ≤ 2 / (S.N : ℝ)
  hzMap_bilip : ∀ s₁ ∈ Metric.ball (0 : ℂ) (2 * (10 : ℝ)⁻¹ ^ 3 * (S.N : ℝ)),
    ∀ s₂ ∈ Metric.ball (0 : ℂ) (2 * (10 : ℝ)⁻¹ ^ 3 * (S.N : ℝ)),
    (1 / (2 * (S.N : ℝ))) * ‖s₁ - s₂‖ ≤ ‖zMap s₁ - zMap s₂‖ ∧
    ‖zMap s₁ - zMap s₂‖ ≤ (2 / (S.N : ℝ)) * ‖s₁ - s₂‖
  hzMap_inj : InjOn zMap (Metric.ball 0 (2 * (10 : ℝ)⁻¹ ^ 3 * (S.N : ℝ)))
  hzMap_dne : ∀ s ∈ Metric.ball (0 : ℂ) (2 * (10 : ℝ)⁻¹ ^ 3 * (S.N : ℝ)), deriv zMap s ≠ 0
  hcrit_F : ∀ s ∈ Metric.ball (0 : ℂ) ((10 : ℝ)⁻¹ ^ 3 * (S.N : ℝ) / 200),
    deriv (fun w => F_poly.eval (zMap w)) s = 0 →
    0 < ‖zMap s‖ ∧ ‖zMap s‖ ≤ 1 / 10 ∧ ‖F_poly.eval (zMap s) - 1‖ ≤ (11 / 10 : ℝ) * ‖zMap s‖
  hzeros_simple : ∀ q ∈ Metric.ball (0 : ℂ) ((10 : ℝ)⁻¹ ^ 3 * (S.N : ℝ) / 200),
    F_poly.eval (zMap q) = 0 → deriv (fun w => F_poly.eval (zMap w)) q ≠ 0
  hcrits_g_lt1 : ∀ s ∈ Metric.ball (0 : ℂ) ((10 : ℝ)⁻¹ ^ 3 * (S.N : ℝ) / 200),
    deriv (fun w => F_poly.eval (zMap w)) s = 0 → Real.exp (-1) < ‖F_poly.eval (zMap s)‖
  hL_upper_disc :
    let R₀ : ℝ := (10 : ℝ)⁻¹ ^ 3 * (S.N : ℝ) / 200
    let ρ_in : ℝ := (10 : ℝ) ^ 10 * (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))
    ∀ ρ : ℝ, ρ_in / 2 ≤ ρ → ρ ≤ R₀ / 16 → ∀ s : ℂ, ‖s‖ ≤ 32 * ρ →
      F_poly.eval (zMap s) ≠ 0 → Real.log ‖F_poly.eval (zMap s)‖ + s.re ≤ (10 : ℝ)⁻¹ ^ 7 * ρ
  hsite_re_abs :
    let R₀ : ℝ := (10 : ℝ)⁻¹ ^ 3 * (S.N : ℝ) / 200
    ∀ i : Fin S.k, ∀ s_i : ℂ, ‖s_i‖ ≤ 2 * R₀ → zMap s_i = S.x i →
      s_i.re ≤ 15 * (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))
  hSig_ext :
    let R₀ : ℝ := (10 : ℝ)⁻¹ ^ 3 * (S.N : ℝ) / 200
    let ρ_in : ℝ := (10 : ℝ) ^ 10 * (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))
    ∀ s ∈ rightSector (ρ_in / 2) (2 * R₀) ((1 / 100 : ℝ) / 2),
      F_poly.eval (zMap s) ≠ 0 ∧
      ‖(-deriv (fun w => F_poly.eval (zMap w)) s / F_poly.eval (zMap s)) - 1‖ ≤ (1 / 100 : ℝ) / 100
  hSig_gpos :
    let R₀ : ℝ := (10 : ℝ)⁻¹ ^ 3 * (S.N : ℝ) / 200
    let ρ_in : ℝ := (10 : ℝ) ^ 10 * (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))
    ∀ s ∈ rightSector ρ_in R₀ (1 / 100), ‖F_poly.eval (zMap s)‖ < 1
  hL_p_4rho :
    let R₀ : ℝ := (10 : ℝ)⁻¹ ^ 3 * (S.N : ℝ) / 200
    let ρ_in : ℝ := (10 : ℝ) ^ 10 * (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))
    ∀ ρ : ℝ, 2 * ρ_in ≤ ρ → 32 * ρ < R₀ →
      F_poly.eval (zMap ((4 * ρ : ℝ) : ℂ)) ≠ 0 ∧
      -((1 : ℝ) * (10 : ℝ)⁻¹ ^ 7 * ρ) ≤ Real.log ‖F_poly.eval (zMap ((4 * ρ : ℝ) : ℂ))‖ + ((4 * ρ : ℝ) : ℂ).re
  hstart_g :
    let R₀ : ℝ := (10 : ℝ)⁻¹ ^ 3 * (S.N : ℝ) / 200
    let ρ_in : ℝ := (10 : ℝ) ^ 10 * (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))
    ∀ ρ : ℝ, 2 * ρ_in ≤ ρ → 32 * ρ < R₀ →
      ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 → ∀ t ∈ Set.Icc (3 * ρ) (5 * ρ),
        let s := (t : ℂ) * Complex.exp (((sgn * (Real.pi / 2 - 1 / 100) : ℝ) : ℂ) * Complex.I);
        -Real.log ‖F_poly.eval (zMap s)‖ ≤ 51 / 10 * (1 / 100 : ℝ) * ρ
  hΛ₀_le : 0 ≤ Λ₀ ∧ Λ₀ ≤ 10 * (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))
  hL_upper_R₁ :
    let R₁ : ℝ := (10 : ℝ)⁻¹ ^ 9 * (S.N : ℝ)
    ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), F_poly.eval (zMap s) ≠ 0 →
      Real.log ‖F_poly.eval (zMap s)‖ + s.re ≤ Λ₀ + 10 * (S.k : ℝ)
  hF_p_ne_R₁ : F_poly.eval (zMap (((10 : ℝ)⁻¹ ^ 9 * (S.N : ℝ) : ℝ) : ℂ)) ≠ 0
  hL_p_R₁ :
    let R₁ : ℝ := (10 : ℝ)⁻¹ ^ 9 * (S.N : ℝ)
    Λ₀ - 10 * (S.k : ℝ) ≤ Real.log ‖F_poly.eval (zMap (R₁ : ℂ))‖ + ((R₁ : ℂ)).re
  hE_upper_R₁ :
    let R₁ : ℝ := (10 : ℝ)⁻¹ ^ 9 * (S.N : ℝ)
    ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), Real.log ‖E_poly.eval (zMap s)‖ ≤ Λ₀ + 10 * (S.k : ℝ)
  hE_p_ne_R₁ : E_poly.eval (zMap (((10 : ℝ)⁻¹ ^ 9 * (S.N : ℝ) : ℝ) : ℂ)) ≠ 0
  hE_p_R₁ :
    let R₁ : ℝ := (10 : ℝ)⁻¹ ^ 9 * (S.N : ℝ)
    Λ₀ - 10 * (S.k : ℝ) ≤ Real.log ‖E_poly.eval (zMap (R₁ : ℂ))‖
  hZN_R₁ : |Real.log (‖Z‖ / (S.N : ℝ))| ≤ 10 * (S.k : ℝ)
  hs_loc_cont : ContinuousOn s_loc {w : ℂ | 0 < w.re ∧ w.re ≤ 2 ∧ |w.im| ≤ 1000}
  hs_loc_inj : InjOn s_loc {w : ℂ | 0 < w.re ∧ w.re ≤ 2 ∧ |w.im| ≤ 1000}
  hs_loc_spec :
    let ρ_in : ℝ := (10 : ℝ) ^ 10 * (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))
    ∀ w : ℂ, 0 < w.re → w.re ≤ 2 → |w.im| ≤ 1000 →
      ‖s_loc w‖ ≤ ρ_in ∧ F_poly.eval (zMap (s_loc w)) = Complex.exp (-w) ∧
      deriv (fun s => F_poly.eval (zMap s)) (s_loc w) ≠ 0
  hw₀_diff : DifferentiableOn ℂ w₀ (Metric.ball 0 (1 / 20))
  hw₀_0 : w₀ 0 = 0
  hw₀_d0 : deriv w₀ 0 = Z / deriv (sigmaCoord S.α) 0
  hw₀_re : ∀ s ∈ Metric.ball (0 : ℂ) (1 / 20),
    (w₀ s).re = -Real.log ‖F_poly.eval (zMap s)‖ ∧ F_poly.eval (zMap s) ≠ 0
  hw₀_sloc : ∀ s ∈ Metric.ball (0 : ℂ) (1 / 20), 0 < (w₀ s).re →
    s_loc (w₀ s) = s ∧ (w₀ s).re ≤ 2 ∧ |(w₀ s).im| ≤ 1000
  hnonsmall_re : ∀ i : Fin S.k, (1 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 9 ≤ ‖S.x i‖ → (S.x i)⁻¹.re < 3 / 4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Helper: construct `β`, `Z`, and the convexity-based nonsmall bound `Re(x_j⁻¹) < 3/4`. -/
lemma r3_build_beta_Z {d : ℕ} {c : Fin (d - 1) → ℂ} {A_d u₀ : ℂ}
    (S : Sec6SplitData d c A_d u₀) (hk_big : 10 ^ 15 < S.k) (hA : ‖A_d‖ = 1) :
    ∃ β Z : ℂ,
      ‖β‖ ≤ 1 ∧ Z ≠ 0 ∧
      Z = (factoredAntideriv S.α S.x β)⁻¹ ∧
      ((S.N + S.k + 1 : ℕ) : ℝ) ≤ ‖Z‖ ∧
      ‖Z‖ ≤ (11 / 10 : ℝ) * (S.N : ℝ) ∧
      ‖Z * S.μ₁ * A_d - 1‖ ≤ 4 * Real.exp (-100) ∧
      (let v : ℝ := ((S.N : ℝ)⁻¹) * ∑ l : Fin S.N, ‖S.α l - 1‖ ^ 2
       quadMajorant S.N v β ≤ -((S.N : ℝ) / 36)) ∧
      (∀ i : Fin S.k, (1 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 9 ≤ ‖S.x i‖ → (S.x i)⁻¹.re < 3 / 4) := by
  have hN1 : 1 ≤ S.N := by have := S.hN_ge2; omega
  have hN_le_d : (S.N : ℝ) ≤ (d : ℝ) := by have := S.hNk; exact_mod_cast (show S.N ≤ d by omega)
  obtain ⟨hk_pos, hN_pos, _, hkN_le, _, hkN_log1, _, _, _, _, _, _, _⟩ :=
    r3_scale_arith S.hd_big hk_big S.hk_le S.hN_ge hN_le_d
  have hN_big : (10 : ℝ) ^ 99 ≤ (S.N : ℝ) := by
    have h1 : (1 / 2 : ℝ) * (d : ℝ) ≤ (S.N : ℝ) := by
      have h2 : (1 / 2 : ℝ) ≤ 1 - 2 * (10 : ℝ)⁻¹ ^ 40 := by norm_num
      exact le_trans (mul_le_mul_of_nonneg_right h2 (by linarith [S.hd_big])) S.hN_ge
    have h3 : (10 : ℝ) ^ 99 ≤ (1 / 2 : ℝ) * (10 : ℝ) ^ 100 := by norm_num
    exact le_trans h3 (le_trans (mul_le_mul_of_nonneg_left S.hd_big (by norm_num)) h1)
  have hLam_2N : lambdaCount S.N S.k S.x (2 * (S.N : ℝ)) ≤ (10 : ℝ)⁻¹ ^ 27 * (S.N : ℝ) := by
    have h1 := r3_lambda_le_klog S hk_big (by positivity : (0 : ℝ) < 2 * (S.N : ℝ)) le_rfl
    have h2 : (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) ≤ (10 : ℝ)⁻¹ ^ 28 * (S.N : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hkN_log1 hN_pos.le
      have hrew : (S.k : ℝ) / (S.N : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) * (S.N : ℝ) =
          (S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ))) := by field_simp [hN_pos.ne']
      rwa [hrew] at hm
    calc lambdaCount S.N S.k S.x (2 * (S.N : ℝ))
        ≤ 10 * ((S.k : ℝ) * (1 + Real.log ((S.N : ℝ) / (S.k : ℝ)))) := by linarith only [h1]
      _ ≤ 10 * ((10 : ℝ)⁻¹ ^ 28 * (S.N : ℝ)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = (10 : ℝ)⁻¹ ^ 27 * (S.N : ℝ) := by ring
  set v : ℝ := ((S.N : ℝ)⁻¹) * ∑ l : Fin S.N, ‖S.α l - 1‖ ^ 2
  have hv_nn : 0 ≤ v := mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hv_le : v ≤ (10 : ℝ)⁻¹ ^ 19 := S.hv_le
  -- Pick `j₀` with `1 ≤ (α j₀).re` and set `β := (α j₀)⁻¹`:
  obtain ⟨j₀, hj₀_re⟩ := exists_outer_re_ge_one hN1 S.α S.hmean
  set β : ℂ := (S.α j₀)⁻¹
  have hα₀_ge1 : 1 ≤ ‖S.α j₀‖ := hj₀_re.trans (Complex.re_le_norm _)
  have hα₀_le3 : ‖S.α j₀‖ ≤ 3 := S.hα_bdd j₀
  have hβ_le1 : ‖β‖ ≤ 1 := by
    dsimp [β]; rw [norm_inv]; exact inv_le_one_of_one_le₀ hα₀_ge1
  have hβ_ge : 1 / 3 ≤ ‖β‖ := by
    dsimp [β]; rw [norm_inv, one_div]; exact inv_anti₀ (by linarith only [hα₀_ge1]) hα₀_le3
  have hβ_quad_val : quadMajorant S.N v β ≤ -((S.N : ℝ) / 36) := by
    unfold quadMajorant
    have hre : ‖β‖ ^ 2 ≤ β.re := by
      dsimp [β]; rw [Complex.inv_re, Complex.normSq_eq_norm_sq, norm_inv, inv_pow]
      have hpos : 0 < ‖S.α j₀‖ ^ 2 := by positivity
      rw [← one_div]; exact div_le_div_of_nonneg_right hj₀_re hpos.le
    have hv1 : (1 + v) / 2 ≤ 3 / 4 := by
      have : (10 : ℝ)⁻¹ ^ 19 ≤ (1 / 2 : ℝ) := by norm_num
      linarith only [hv_le, this]
    have h1 : -β.re + (1 + v) * ‖β‖ ^ 2 / 2 ≤ -(1 / 4 : ℝ) * ‖β‖ ^ 2 := by
      have h2 : (1 + v) * ‖β‖ ^ 2 / 2 = ((1 + v) / 2) * ‖β‖ ^ 2 := by ring
      rw [h2]; nlinarith only [hre, hv1, sq_nonneg ‖β‖]
    have h3 : (1 / 9 : ℝ) ≤ ‖β‖ ^ 2 := by nlinarith only [hβ_ge]
    have h4 : -β.re + (1 + v) * ‖β‖ ^ 2 / 2 ≤ -(1 / 36 : ℝ) := by linarith only [h1, h3]
    have hm := mul_le_mul_of_nonneg_left h4 hN_pos.le
    linarith only [hm]
  -- Pick `jK` from `S.hex_jK` and set `β_K := (α jK)⁻¹`:
  obtain ⟨jK, hjK_close, hjK_eval⟩ := S.hex_jK
  set βK : ℂ := (S.α jK)⁻¹
  have hαK_lo : 9 / 10 ≤ (S.α jK).re := by
    have h1 := Complex.re_le_norm (1 - S.α jK)
    rw [norm_sub_rev, Complex.sub_re, Complex.one_re] at h1
    have h2 : (10 : ℝ)⁻¹ ^ 5 ≤ 1 / 10 := by norm_num
    linarith only [h1, hjK_close, h2]
  have hαK_hi : ‖S.α jK‖ ≤ 11 / 10 := by
    have h1 := norm_sub_norm_le (S.α jK) 1
    rw [norm_one] at h1
    have h2 : (10 : ℝ)⁻¹ ^ 5 ≤ 1 / 10 := by norm_num
    linarith only [h1, hjK_close, h2]
  have hβK_lo : 10 / 11 ≤ ‖βK‖ := by
    dsimp [βK]; rw [norm_inv]
    have hpos : 0 < ‖S.α jK‖ := lt_of_lt_of_le (by norm_num) (hαK_lo.trans (Complex.re_le_norm _))
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 11), mul_comm, ← div_eq_mul_inv, le_div_iff₀ hpos]
    linarith only [hαK_hi]
  have hβK_hi : ‖βK‖ ≤ 10 / 9 := by
    dsimp [βK]; rw [norm_inv]
    have hlo : 9 / 10 ≤ ‖S.α jK‖ := hαK_lo.trans (Complex.re_le_norm _)
    rw [inv_le_comm₀ (lt_of_lt_of_le (by norm_num) hlo) (by norm_num)]
    norm_num; exact hlo
  have hβK_quad_val : quadMajorant S.N v βK ≤ -((S.N : ℝ) / 36) := by
    unfold quadMajorant
    have hre : (9 / 10 : ℝ) * ‖βK‖ ^ 2 ≤ βK.re := by
      dsimp [βK]; rw [Complex.inv_re, Complex.normSq_eq_norm_sq, norm_inv, inv_pow]
      have hpos : 0 < ‖S.α jK‖ ^ 2 := by
        have := hαK_lo.trans (Complex.re_le_norm _); positivity
      rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_right hαK_lo hpos.le
    have hv1 : (1 + v) / 2 ≤ 3 / 5 := by
      have : (10 : ℝ)⁻¹ ^ 19 ≤ (1 / 5 : ℝ) := by norm_num
      linarith only [hv_le, this]
    have h1 : -βK.re + (1 + v) * ‖βK‖ ^ 2 / 2 ≤ -(3 / 10 : ℝ) * ‖βK‖ ^ 2 := by
      have h2 : (1 + v) * ‖βK‖ ^ 2 / 2 = ((1 + v) / 2) * ‖βK‖ ^ 2 := by ring
      rw [h2]; nlinarith only [hre, hv1, sq_nonneg ‖βK‖]
    have h3 : (1 / 2 : ℝ) ≤ ‖βK‖ ^ 2 := by nlinarith only [hβK_lo]
    have h4 : -βK.re + (1 + v) * ‖βK‖ ^ 2 / 2 ≤ -(1 / 36 : ℝ) := by linarith only [h1, h3]
    have hm := mul_le_mul_of_nonneg_left h4 hN_pos.le
    linarith only [hm]
  -- Compare `G(β)` with `G(βK) = μ₁ * normalizedEval d c (c (eG jK).1)`!
  have hG_diff : ‖factoredAntideriv S.α S.x β - factoredAntideriv S.α S.x βK‖ ≤
      3 * Real.exp (-((S.N : ℝ) / 40)) := by
    have hseg := factoredAntideriv_sub_norm_le_segment hN1 S.α S.hmean S.x S.hx_ne βK β (M := (S.N : ℝ) / 36)
      (fun u hu => (quadMajorant_convex_segment hv_nn βK β hu).trans (max_le hβK_quad_val hβ_quad_val))
      (fun u hu => by
        calc ‖(1 - (u : ℂ)) * βK + (u : ℂ) * β‖
            ≤ ‖(1 - (u : ℂ)) * βK‖ + ‖(u : ℂ) * β‖ := norm_add_le _ _
          _ = (1 - u) * ‖βK‖ + u * ‖β‖ := by
              rw [norm_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
                Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu.2),
                Real.norm_of_nonneg hu.1]
          _ ≤ (1 - u) * (10 / 9) + u * 1 := add_le_add
              (mul_le_mul_of_nonneg_left hβK_hi (sub_nonneg.mpr hu.2))
              (mul_le_mul_of_nonneg_left hβ_le1 hu.1)
          _ ≤ 2 := by linarith only [hu.1, hu.2])
    have hnorm_b : ‖β - βK‖ ≤ 3 := by
      calc ‖β - βK‖ ≤ ‖β‖ + ‖βK‖ := norm_sub_le _ _
        _ ≤ 1 + 10 / 9 := add_le_add hβ_le1 hβK_hi
        _ ≤ 3 := by norm_num
    have hexp : -((S.N : ℝ) / 36) + lambdaCount S.N S.k S.x (2 * (S.N : ℝ)) ≤ -((S.N : ℝ) / 40) := by
      have hc : (10 : ℝ)⁻¹ ^ 27 ≤ (1 / 36 : ℝ) - (1 / 40 : ℝ) := by norm_num
      have h1 : (10 : ℝ)⁻¹ ^ 27 * (S.N : ℝ) ≤ ((1 / 36 : ℝ) - (1 / 40 : ℝ)) * (S.N : ℝ) :=
        mul_le_mul_of_nonneg_right hc hN_pos.le
      linarith only [hLam_2N, h1]
    exact hseg.trans (mul_le_mul hnorm_b (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by norm_num))
  have hGK_eq : factoredAntideriv S.α S.x βK = S.μ₁ * normalizedEval d c (c (S.eG jK).1) := by
    rw [S.hG_eq βK]
    have harg : βK / S.μ₁ = c (S.eG jK).1 := by
      have hαK_def := S.hα_def jK
      have hne_c : c (S.eG jK).1 ≠ 0 := by
        intro h0; rw [h0, inv_zero, zero_div] at hαK_def
        rw [hαK_def, Complex.zero_re] at hαK_lo; linarith
      dsimp [βK]; rw [hαK_def]; field_simp [S.hμ₁_ne, hne_c]
    rw [harg]
  have hGβ_close_μA : ‖factoredAntideriv S.α S.x β - S.μ₁ * A_d‖ ≤ (3 / 2 : ℝ) * ‖S.μ₁‖ * Real.exp (-100) := by
    have hsplit : factoredAntideriv S.α S.x β - S.μ₁ * A_d =
        (factoredAntideriv S.α S.x β - factoredAntideriv S.α S.x βK) +
        S.μ₁ * (normalizedEval d c (c (S.eG jK).1) - A_d) := by rw [hGK_eq]; ring
    rw [hsplit]
    have hterm2 : ‖S.μ₁ * (normalizedEval d c (c (S.eG jK).1) - A_d)‖ ≤ ‖S.μ₁‖ * Real.exp (-100) := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left hjK_eval.le (norm_nonneg _)
    have hterm1 : 3 * Real.exp (-((S.N : ℝ) / 40)) ≤ (1 / 2 : ℝ) * ‖S.μ₁‖ * Real.exp (-100) := by
      have hμ_lo := S.hμ₁_lo
      have hN40 : (1000 : ℝ) + (S.N : ℝ) / 80 ≤ (S.N : ℝ) / 40 := by linarith only [hN_big]
      have h1 : Real.exp (-((S.N : ℝ) / 40)) ≤ Real.exp (-1000) * Real.exp (-((S.N : ℝ) / 80)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hN40])
      have h2 : Real.exp (-((S.N : ℝ) / 80)) ≤ 80 / (S.N : ℝ) := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
        have hlin := Real.add_one_le_exp ((S.N : ℝ) / 80)
        rw [inv_div]; linarith only [hlin]
      have h3 : (240 : ℝ) * Real.exp (-1000) ≤ (99 / 200 : ℝ) * Real.exp (-100) := by
        have heq : Real.exp (-100) = Real.exp 900 * Real.exp (-1000) := by rw [← Real.exp_add]; norm_num
        rw [heq]
        have h900 : (1000 : ℝ) ≤ Real.exp 900 := by
          have := Real.add_one_le_exp (900 : ℝ)
          have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h10 : (2.7 : ℝ) ^ 10 ≤ Real.exp 10 := by
            rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (by norm_num) h27 10
          have hc : (1000 : ℝ) ≤ (2.7 : ℝ) ^ 10 := by norm_num
          have hle : Real.exp 10 ≤ Real.exp 900 := Real.exp_le_exp.mpr (by norm_num)
          linarith only [hc, h10, hle]
        nlinarith only [h900, Real.exp_pos (-1000 : ℝ)]
      calc 3 * Real.exp (-((S.N : ℝ) / 40))
          ≤ 3 * (Real.exp (-1000) * (80 / (S.N : ℝ))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)) (by norm_num)
        _ = (240 * Real.exp (-1000)) / (S.N : ℝ) := by ring
        _ ≤ ((99 / 200 : ℝ) * Real.exp (-100)) / (S.N : ℝ) := div_le_div_of_nonneg_right h3 hN_pos.le
        _ = (1 / 2 : ℝ) * ((99 / 100 : ℝ) / (S.N : ℝ)) * Real.exp (-100) := by ring
        _ ≤ (1 / 2 : ℝ) * ‖S.μ₁‖ * Real.exp (-100) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left hμ_lo (by norm_num)
    exact (norm_add_le _ _).trans (by linarith only [hG_diff, hterm1, hterm2])
  have hGβ_lo : (98 / 100 : ℝ) * ‖S.μ₁‖ ≤ ‖factoredAntideriv S.α S.x β‖ := by
    have htri := norm_sub_norm_le (S.μ₁ * A_d) (factoredAntideriv S.α S.x β)
    rw [norm_mul, hA, mul_one, norm_sub_rev] at htri
    have he : (3 / 2 : ℝ) * Real.exp (-100) ≤ 2 / 100 := by
      have : Real.exp (-100) ≤ 1 / 100 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith [Real.add_one_le_exp (100 : ℝ)]
      linarith only [this]
    have hmul : (3 / 2 : ℝ) * ‖S.μ₁‖ * Real.exp (-100) ≤ (2 / 100 : ℝ) * ‖S.μ₁‖ := by
      have := mul_le_mul_of_nonneg_right he (norm_nonneg S.μ₁); linarith only [this]
    linarith only [htri, hGβ_close_μA, hmul]
  have hGβ_pos : 0 < ‖factoredAntideriv S.α S.x β‖ :=
    lt_of_lt_of_le (mul_pos (by norm_num) (norm_pos_iff.mpr S.hμ₁_ne)) hGβ_lo
  have hGβ_ne : factoredAntideriv S.α S.x β ≠ 0 := norm_pos_iff.mp hGβ_pos
  set Z : ℂ := (factoredAntideriv S.α S.x β)⁻¹
  have hZ_ne : Z ≠ 0 := inv_ne_zero hGβ_ne
  have hZ_lo : ((S.N + S.k + 1 : ℕ) : ℝ) ≤ ‖Z‖ := by
    have hfac : factoredAntideriv S.α S.x β =
        β * ∫ t in (0 : ℝ)..1, outerProd S.α ((t : ℂ) * β) * innerProd S.x ((t : ℂ) * β) := by
      unfold factoredAntideriv; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ => by ring
    have hw := S.hG_outer_weak j₀
    have hG_le : ‖factoredAntideriv S.α S.x β‖ ≤ 1 / ((S.N + S.k + 1 : ℕ) : ℝ) := by
      rw [hfac, norm_mul]
      have hd_pos : (0 : ℝ) < ((S.N + S.k + 1 : ℕ) : ℝ) := by positivity
      have hI_le : ‖∫ t in (0 : ℝ)..1, outerProd S.α ((t : ℂ) * β) * innerProd S.x ((t : ℂ) * β)‖ ≤
          1 / ((S.N + S.k + 1 : ℕ) : ℝ) := (le_div_iff₀ hd_pos).mpr (by linarith only [hw])
      calc ‖β‖ * ‖∫ t in (0 : ℝ)..1, outerProd S.α ((t : ℂ) * β) * innerProd S.x ((t : ℂ) * β)‖
          ≤ 1 * (1 / ((S.N + S.k + 1 : ℕ) : ℝ)) := mul_le_mul hβ_le1 hI_le (norm_nonneg _) zero_le_one
        _ = 1 / ((S.N + S.k + 1 : ℕ) : ℝ) := one_mul _
    dsimp [Z]; rw [norm_inv, le_inv_comm₀ (by positivity) hGβ_pos, ← one_div]; exact hG_le
  have hZ_hi : ‖Z‖ ≤ (11 / 10 : ℝ) * (S.N : ℝ) := by
    have hG_loN : (95 / 100 : ℝ) / (S.N : ℝ) ≤ ‖factoredAntideriv S.α S.x β‖ := by
      calc (95 / 100 : ℝ) / (S.N : ℝ) ≤ (98 / 100 : ℝ) * ((99 / 100 : ℝ) / (S.N : ℝ)) := by
            rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by norm_num) hN_pos.le
        _ ≤ (98 / 100 : ℝ) * ‖S.μ₁‖ := mul_le_mul_of_nonneg_left S.hμ₁_lo (by norm_num)
        _ ≤ ‖factoredAntideriv S.α S.x β‖ := hGβ_lo
    dsimp [Z]; rw [norm_inv, inv_le_comm₀ hGβ_pos (by positivity)]
    have h1 : ((11 / 10 : ℝ) * (S.N : ℝ))⁻¹ = (10 / 11 : ℝ) / (S.N : ℝ) := by field_simp [hN_pos.ne']
    rw [h1]; exact (div_le_div_of_nonneg_right (by norm_num) hN_pos.le).trans hG_loN
  have hlam_close : ‖Z * S.μ₁ * A_d - 1‖ ≤ 4 * Real.exp (-100) := by
    have hrew : Z * S.μ₁ * A_d - 1 = Z * (S.μ₁ * A_d - factoredAntideriv S.α S.x β) := by
      dsimp [Z]; field_simp [hGβ_ne]
    rw [hrew, norm_mul, norm_sub_rev]
    have hZμ : ‖Z‖ * ‖S.μ₁‖ ≤ 2 := by
      have h1 : ‖Z‖ * ‖S.μ₁‖ ≤ ((11 / 10 : ℝ) * (S.N : ℝ)) * ((101 / 100 : ℝ) / (S.N : ℝ)) :=
        mul_le_mul hZ_hi S.hμ₁_hi (norm_nonneg _) (by positivity)
      have h2 : ((11 / 10 : ℝ) * (S.N : ℝ)) * ((101 / 100 : ℝ) / (S.N : ℝ)) = 1111 / 1000 := by
        field_simp [hN_pos.ne']; ring
      linarith only [h1, h2]
    calc ‖Z‖ * ‖factoredAntideriv S.α S.x β - S.μ₁ * A_d‖
        ≤ ‖Z‖ * ((3 / 2 : ℝ) * ‖S.μ₁‖ * Real.exp (-100)) := mul_le_mul_of_nonneg_left hGβ_close_μA (norm_nonneg _)
      _ = (3 / 2 : ℝ) * (‖Z‖ * ‖S.μ₁‖) * Real.exp (-100) := by ring
      _ ≤ (3 / 2 : ℝ) * 2 * Real.exp (-100) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZμ (by norm_num)) (Real.exp_pos _).le
      _ ≤ 4 * Real.exp (-100) := by linarith [Real.exp_pos (-100 : ℝ)]
  -- Convexity-of-`quadMajorant` proof of `Re((S.x i)⁻¹) < 3 / 4` for ALL `‖S.x i‖ ≥ (1/4) * 10⁻⁹`!
  have hnonsmall_re : ∀ i : Fin S.k, (1 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 9 ≤ ‖S.x i‖ → (S.x i)⁻¹.re < 3 / 4 := by
    intro i hxi_lo
    by_contra hge
    have hre_ge : (3 / 4 : ℝ) ≤ (S.x i)⁻¹.re := not_lt.mp hge
    have hxi_quad : quadMajorant S.N v (S.x i) ≤ -((10 : ℝ)⁻¹ ^ 20 * (S.N : ℝ)) := by
      unfold quadMajorant
      have hre : (3 / 4 : ℝ) * ‖S.x i‖ ^ 2 ≤ (S.x i).re := by
        have h1 : (S.x i).re = ‖S.x i‖ ^ 2 * (S.x i)⁻¹.re := by
          rw [Complex.inv_re, Complex.normSq_eq_norm_sq]; field_simp [norm_ne_zero_iff.mpr (S.hx_ne i)]
        rw [h1]; nlinarith only [hre_ge, sq_nonneg ‖S.x i‖]
      have hv1 : (1 + v) / 2 ≤ 11 / 20 := by
        have : (10 : ℝ)⁻¹ ^ 19 ≤ (1 / 10 : ℝ) := by norm_num
        linarith only [hv_le, this]
      have h1 : -(S.x i).re + (1 + v) * ‖S.x i‖ ^ 2 / 2 ≤ -(1 / 5 : ℝ) * ‖S.x i‖ ^ 2 := by
        have h2 : (1 + v) * ‖S.x i‖ ^ 2 / 2 = ((1 + v) / 2) * ‖S.x i‖ ^ 2 := by ring
        rw [h2]; nlinarith only [hre, hv1, sq_nonneg ‖S.x i‖]
      have hsq : (10 : ℝ)⁻¹ ^ 20 ≤ (1 / 5 : ℝ) * ‖S.x i‖ ^ 2 := by
        have h2 := pow_le_pow_left₀ (by positivity) hxi_lo 2
        have hc : (10 : ℝ)⁻¹ ^ 20 ≤ (1 / 5 : ℝ) * ((1 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 9) ^ 2 := by norm_num
        exact hc.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
      have h4 : -(S.x i).re + (1 + v) * ‖S.x i‖ ^ 2 / 2 ≤ -((10 : ℝ)⁻¹ ^ 20) := by linarith only [h1, hsq]
      have hm := mul_le_mul_of_nonneg_left h4 hN_pos.le
      linarith only [hm]
    have hβ_q2 : quadMajorant S.N v β ≤ -((10 : ℝ)⁻¹ ^ 20 * (S.N : ℝ)) := by
      have hc : (10 : ℝ)⁻¹ ^ 20 ≤ (1 / 36 : ℝ) := by norm_num
      have hm := mul_le_mul_of_nonneg_right hc hN_pos.le
      linarith only [hβ_quad_val, hm]
    have hseg := factoredAntideriv_sub_norm_le_segment hN1 S.α S.hmean S.x S.hx_ne (S.x i) β
      (M := (10 : ℝ)⁻¹ ^ 20 * (S.N : ℝ))
      (fun u hu => (quadMajorant_convex_segment hv_nn (S.x i) β hu).trans (max_le hxi_quad hβ_q2))
      (fun u hu => by
        calc ‖(1 - (u : ℂ)) * S.x i + (u : ℂ) * β‖
            ≤ (1 - u) * ‖S.x i‖ + u * ‖β‖ := by
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
                  Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
              · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
          _ ≤ (1 - u) * (2 / 3) + u * 1 := add_le_add
              (mul_le_mul_of_nonneg_left (S.hx_hi i) (sub_nonneg.mpr hu.2))
              (mul_le_mul_of_nonneg_left hβ_le1 hu.1)
          _ ≤ 2 := by linarith only [hu.1, hu.2])
    have hdiff_lo : (1 / 5 : ℝ) / (S.N : ℝ) ≤ ‖factoredAntideriv S.α S.x β - factoredAntideriv S.α S.x (S.x i)‖ := by
      have hGβ_loN : (95 / 100 : ℝ) / (S.N : ℝ) ≤ ‖factoredAntideriv S.α S.x β‖ := by
        calc (95 / 100 : ℝ) / (S.N : ℝ) ≤ (98 / 100 : ℝ) * ((99 / 100 : ℝ) / (S.N : ℝ)) := by
              rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by norm_num) hN_pos.le
          _ ≤ (98 / 100 : ℝ) * ‖S.μ₁‖ := mul_le_mul_of_nonneg_left S.hμ₁_lo (by norm_num)
          _ ≤ ‖factoredAntideriv S.α S.x β‖ := hGβ_lo
      have hGxi_hi : ‖factoredAntideriv S.α S.x (S.x i)‖ ≤ (2 / 3 : ℝ) / (S.N : ℝ) := by
        rw [le_div_iff₀ hN_pos, mul_comm]; exact (S.hG_inner_weak i).trans (S.hx_hi i)
      have htri := norm_sub_norm_le (factoredAntideriv S.α S.x β) (factoredAntideriv S.α S.x (S.x i))
      have hsub : (95 / 100 : ℝ) / (S.N : ℝ) - (2 / 3 : ℝ) / (S.N : ℝ) = (85 / 300 : ℝ) / (S.N : ℝ) := by ring
      have hcmp : (1 / 5 : ℝ) / (S.N : ℝ) ≤ (85 / 300 : ℝ) / (S.N : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hN_pos.le
      linarith only [htri, hGβ_loN, hGxi_hi, hsub, hcmp]
    have hdiff_hi : ‖factoredAntideriv S.α S.x β - factoredAntideriv S.α S.x (S.x i)‖ < (1 / 5 : ℝ) / (S.N : ℝ) := by
      have hnorm_b : ‖β - S.x i‖ ≤ 2 := by
        calc ‖β - S.x i‖ ≤ ‖β‖ + ‖S.x i‖ := norm_sub_le _ _
          _ ≤ 1 + 2 / 3 := add_le_add hβ_le1 (S.hx_hi i)
          _ ≤ 2 := by norm_num
      have hexp : -((10 : ℝ)⁻¹ ^ 20 * (S.N : ℝ)) + lambdaCount S.N S.k S.x (2 * (S.N : ℝ)) ≤
          -((1 / 2 : ℝ) * (10 : ℝ)⁻¹ ^ 20 * (S.N : ℝ)) := by
        have hc : (10 : ℝ)⁻¹ ^ 27 ≤ (1 / 2 : ℝ) * (10 : ℝ)⁻¹ ^ 20 := by norm_num
        have hm := mul_le_mul_of_nonneg_right hc hN_pos.le
        linarith only [hLam_2N, hm]
      set u : ℝ := (1 / 2 : ℝ) * (10 : ℝ)⁻¹ ^ 20 * (S.N : ℝ)
      have hu_ge : (10 : ℝ) ^ 78 ≤ u := by
        dsimp [u]
        have hc : (10 : ℝ) ^ 78 ≤ (1 / 2 : ℝ) * (10 : ℝ)⁻¹ ^ 20 * (10 : ℝ) ^ 99 := by norm_num
        exact hc.trans (mul_le_mul_of_nonneg_left hN_big (by positivity))
      have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
      have hsq : u ^ 2 / 2 ≤ Real.exp u := by
        have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 3
        have hmem : 2 ∈ Finset.range 3 := Finset.mem_range.mpr (by norm_num)
        have h2 := Finset.single_le_sum (f := fun m : ℕ => u ^ m / (m.factorial : ℝ)) (fun _ _ => by positivity) hmem
        have hf : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
        rw [hf] at h2; linarith only [hsum, h2]
      have hexp_inv : Real.exp (-u) ≤ 2 / u ^ 2 := by
        rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hu_pos)]; linarith only [hsq]
      have h2_lt : 2 * (2 / u ^ 2) < (1 / 5 : ℝ) / (S.N : ℝ) := by
        rw [mul_div_assoc', div_lt_div_iff₀ (sq_pos_of_pos hu_pos) hN_pos]
        have hu_eq : u ^ 2 = ((1 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 40) * (S.N : ℝ) ^ 2 := by dsimp [u]; ring
        rw [hu_eq]
        have hc : (2 * 2 : ℝ) < (1 / 5 : ℝ) * ((1 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 40) * (10 : ℝ) ^ 99 := by norm_num
        have hN2 : (10 : ℝ) ^ 99 * (S.N : ℝ) ≤ (S.N : ℝ) ^ 2 := by
          simpa [sq] using mul_le_mul_of_nonneg_right hN_big hN_pos.le
        calc (2 * 2) * (S.N : ℝ) < ((1 / 5 : ℝ) * ((1 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 40) * (10 : ℝ) ^ 99) * (S.N : ℝ) :=
              mul_lt_mul_of_pos_right hc hN_pos
          _ = (1 / 5 : ℝ) * ((1 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 40) * ((10 : ℝ) ^ 99 * (S.N : ℝ)) := by ring
          _ ≤ (1 / 5 : ℝ) * ((1 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 40) * (S.N : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hN2 (by positivity)
          _ = (1 / 5 : ℝ) * (((1 / 4 : ℝ) * (10 : ℝ)⁻¹ ^ 40) * (S.N : ℝ) ^ 2) := by ring
      calc ‖factoredAntideriv S.α S.x β - factoredAntideriv S.α S.x (S.x i)‖
          ≤ 2 * Real.exp (-u) := hseg.trans (mul_le_mul hnorm_b (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by norm_num))
        _ ≤ 2 * (2 / u ^ 2) := mul_le_mul_of_nonneg_left hexp_inv (by norm_num)
        _ < (1 / 5 : ℝ) / (S.N : ℝ) := h2_lt
    linarith only [hdiff_lo, hdiff_hi]
  exact ⟨β, Z, hβ_le1, hZ_ne, rfl, hZ_lo, hZ_hi, hlam_close, hβ_quad_val, hnonsmall_re⟩

end DualSmale.Sec6
