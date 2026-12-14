import Mathlib
import Conjectures.Tfc.Tf023.MomentHelpers
import Conjectures.Tfc.Tf023.AlignedPde

open MeasureTheory Set Filter TF022Prior
open scoped Topology

namespace TfcTf023

/-! ### Main Theorem: Contradiction Across All Three Regimes -/

set_option maxHeartbeats 5000000 in
theorem moment_contradiction {N : ℕ} {α p : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < min 2 (N : ℝ)) (hp : 2 < p)
    {q : ℕ → ℝ} {u₁ u₂ : ℕ → Euc N → ℝ}
    (hq_anti : Antitone q)
    (hqr : ∀ j, 2 * (N : ℝ) * p / ((N : ℝ) + α) < q j)
    (hq_lim : Tendsto q atTop (𝓝 (2 * (N : ℝ) * p / ((N : ℝ) + α))))
    (hu₂ : ∀ j, HardCap.frozenGround N α p (q j) (u₂ j))
    (D : AlignedData N α p q u₁ u₂)
    (L : WeightedLimit N α p q u₁ u₂ D) : False := by
  classical
  let r := 2 * (N : ℝ) * p / ((N : ℝ) + α)
  let m := (N : ℝ) - α
  let a₀ := CriticalScale.bubbleScale N α
  let v₀ : Euc N → ℝ := fun x => (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2)
  let w₀ : Euc N → ℝ := fun x => (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-((N : ℝ) + α) / (2 * p))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hαN : α < (N : ℝ) := hαn.trans_le (min_le_right _ _)
  have hm_pos : 0 < m := sub_pos.mpr hαN
  have hNa_pos : 0 < (N : ℝ) + α := by linarith
  have hpr : p < r := by dsimp only [r]; rw [lt_div_iff₀ hNa_pos]; nlinarith
  have hr2 : 2 < r := hp.trans hpr
  have hCgam_pos : 0 < Real.Gamma (m / 2) / ((2 : ℝ) ^ α * Real.Gamma (((N : ℝ) + α) / 2)) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by linarith)))
  have ha₀_pos : 0 < a₀ := Real.rpow_pos_of_pos hCgam_pos _
  -- Subsequence shorthands
  let M₁ : ℕ → ℝ := fun n => essSup (u₁ (L.φ n)) volume
  let ℓ₁ : ℕ → ℝ := fun n => (M₁ n) ^ ((q (L.φ n) - 2 * p) / α)
  let lam : ℕ → ℝ := fun n => D.R₂ (L.φ n) / D.R₁ (L.φ n)
  let ρ : ℕ → ℝ := fun n => D.R₁ (L.φ n) / ℓ₁ n
  let μ : ℕ → ℝ := fun n => (M₁ n) ^ (2 - q (L.φ n))
  let w₁ : ℕ → Euc N → ℝ := fun n y => D.v₁ (L.φ n) (ℓ₁ n • y) / M₁ n
  let w₂ : ℕ → Euc N → ℝ := fun n y => D.v₂ (L.φ n) ((lam n * ℓ₁ n) • y) / M₁ n
  let Φ₁ : ℕ → Euc N → ℝ := fun n y => TfcTf000.potential ⟨N, α, p, q (L.φ n)⟩ (w₁ n) y
  let Φ₂ : ℕ → Euc N → ℝ := fun n y => (lam n) ^ α * TfcTf000.potential ⟨N, α, p, q (L.φ n)⟩ (w₂ n) y
  let h_n : ℕ → Euc N → ℝ := fun n y => (Φ₁ n y - Φ₂ n y) / L.s n
  let h_lim : Euc N → ℝ := fun y => 2 * L.γ / (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1)
  have hM₁_pos : ∀ n, 0 < M₁ n := fun n => D.hM₁_pos (L.φ n)
  have hℓ₁_pos : ∀ n, 0 < ℓ₁ n := fun n => Real.rpow_pos_of_pos (hM₁_pos n) _
  have hlam_pos : ∀ n, 0 < lam n := fun n => div_pos (D.hW₂ (L.φ n)).2.2.2.1 (D.hW₁ (L.φ n)).2.2.2.1
  have hμ_pos : ∀ n, 0 < μ n := fun n => Real.rpow_pos_of_pos (hM₁_pos n) _
  have hq_sub : Tendsto (fun n => q (L.φ n)) atTop (𝓝 r) := hq_lim.comp L.hφ.tendsto_atTop
  have hlam_sub : Tendsto lam atTop (𝓝 1) := D.hlam_lim.comp L.hφ.tendsto_atTop
  have hρ_sub : Tendsto ρ atTop atTop := D.hrho_top.comp L.hφ.tendsto_atTop
  have hM₁_sub : Tendsto M₁ atTop atTop := D.hM₁_top.comp L.hφ.tendsto_atTop
  have hμ_sub : Tendsto μ atTop (𝓝 0) := by
    have h1 : ∀ᶠ n in atTop, μ n ≤ (M₁ n) ^ (2 - r) := by
      filter_upwards [hM₁_sub.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
      exact Real.rpow_le_rpow_of_exponent_le hn (by linarith [hqr (L.φ n)])
    have h2 : Tendsto (fun n => (M₁ n) ^ (2 - r)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show 0 < r - 2 by linarith)).comp hM₁_sub |>.congr fun n => by dsimp only [Function.comp_def]; congr 1; ring
    exact squeeze_zero' (Eventually.of_forall fun n => (hμ_pos n).le) h1 h2
  have hv₁_nn : ∀ n x, 0 ≤ D.v₁ (L.φ n) x := fun n x => by
    rcases lt_or_ge ‖x‖ (D.R₁ (L.φ n)) with h | h
    · exact ((D.hW₁ (L.φ n)).2.2.2.2.1 _ h).le
    · rw [(D.hW₁ (L.φ n)).2.2.2.2.2.1 _ h]
  have hv₂_nn : ∀ n x, 0 ≤ D.v₂ (L.φ n) x := fun n x => by
    rcases lt_or_ge ‖x‖ (D.R₂ (L.φ n)) with h | h
    · exact ((D.hW₂ (L.φ n)).2.2.2.2.1 _ h).le
    · rw [(D.hW₂ (L.φ n)).2.2.2.2.2.1 _ h]
  have hw₁_nn : ∀ n x, 0 ≤ w₁ n x := fun n x => div_nonneg (hv₁_nn n _) (hM₁_pos n).le
  have hw₂_nn : ∀ n x, 0 ≤ w₂ n x := fun n x => div_nonneg (hv₂_nn n _) (hM₁_pos n).le
  have hw₁_sq_int : ∀ n, Integrable (fun x : Euc N => (w₁ n x) ^ (2 : ℕ)) volume := fun n => by
    have hdil := TfcTf000.memLp_dilate (D.hW₁ (L.φ n)).2.2.2.2.2.2.1.isSolution.1.1 (inv_pos.mpr (hℓ₁_pos n))
    have hdiv := hdil.const_mul (M₁ n)⁻¹
    have hsq := hdiv.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    refine hsq.congr (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, TfcTf000.dilate, inv_inv, inv_mul_eq_div, w₁, sq_abs]

  have hw₂_sq_int : ∀ n, Integrable (fun x : Euc N => (w₂ n x) ^ (2 : ℕ)) volume := fun n => by
    have hdil := TfcTf000.memLp_dilate (D.hW₂ (L.φ n)).2.2.2.2.2.2.1.isSolution.1.1
      (inv_pos.mpr (mul_pos (hlam_pos n) (hℓ₁_pos n)))
    have hdiv := hdil.const_mul (M₁ n)⁻¹
    have hsq := hdiv.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    refine hsq.congr (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, TfcTf000.dilate, inv_inv, inv_mul_eq_div, w₂, sq_abs]

  -- Core L2 difference identity for w₁, w₂
  have hmass_w : ∀ n,
      (∫ x : Euc N, ((w₁ n x) ^ (2 : ℕ) - (w₂ n x) ^ (2 : ℕ)) / L.s n) =
      (((lam n) ^ N - 1) / L.s n) * (∫ x : Euc N, (w₂ n x) ^ (2 : ℕ)) := by
    intro n
    have h1 := D.hmass_eq (L.φ n)
    rw [massL2_dilate_div (D.v₁ (L.φ n)) (hℓ₁_pos n) (hM₁_pos n) (hv₁_nn n),
      massL2_dilate_div (D.v₂ (L.φ n)) (mul_pos (hlam_pos n) (hℓ₁_pos n)) (hM₁_pos n) (hv₂_nn n),
      mul_pow] at h1
    have hcancel_pos : 0 < (ℓ₁ n) ^ N * (M₁ n) ^ (2 : ℕ) := mul_pos (pow_pos (hℓ₁_pos n) N) (sq_pos_of_pos (hM₁_pos n))
    have heq_int : (∫ x : Euc N, (w₁ n x) ^ (2 : ℕ)) = (lam n) ^ N * (∫ x : Euc N, (w₂ n x) ^ (2 : ℕ)) := by
      have h2 : (ℓ₁ n) ^ N * (M₁ n) ^ (2 : ℕ) * (∫ x : Euc N, (w₁ n x) ^ (2 : ℕ)) =
          (ℓ₁ n) ^ N * (M₁ n) ^ (2 : ℕ) * ((lam n) ^ N * (∫ x : Euc N, (w₂ n x) ^ (2 : ℕ))) := by
        calc _ = _ := h1
          _ = _ := by ring
      exact mul_left_cancel₀ hcancel_pos.ne' h2
    rw [integral_div, integral_sub (hw₁_sq_int n) (hw₂_sq_int n), heq_int]
    ring
  -- Pointwise convergence w₁ n x → w₀ x and w₂ n x → w₀ x for x ≠ 0
  have hw_pt : ∀ x : Euc N, x ≠ 0 →
      Tendsto (fun n => w₁ n x) atTop (𝓝 (w₀ x)) ∧ Tendsto (fun n => w₂ n x) atTop (𝓝 (w₀ x)) := by
    intro x hx
    obtain ⟨h1, h2⟩ := (aligned_pointwise_and_pde hN hα0 hαn hp hqr hq_lim D).1 x hx
    exact ⟨h1.comp L.hφ.tendsto_atTop, h2.comp L.hφ.tendsto_atTop⟩
  -- Unpack decay envelope from D.hdecay
  obtain ⟨β, C_dec, hβ_gtN, hC_dec, hdec_ev⟩ := D.hdecay
  have hdec_sub := L.hφ.tendsto_atTop.eventually hdec_ev
  -- Branch into the three regimes: p < 2(N+α)/N, p = 2(N+α)/N, p > 2(N+α)/N
  rcases lt_trichotomy p (2 * ((N : ℝ) + α) / (N : ℝ)) with hp_lt | hp_eq | hp_gt
  · -- ========================================================================
    -- REGIME 1: r < 4  (p < 2(N + α)/N, i.e., s_exp := (N + α)/p > N / 2)
    -- ========================================================================
    let s_exp : ℝ := ((N : ℝ) + α) / p
    have hs_gt : (N : ℝ) / 2 < s_exp := by
      dsimp only [s_exp]
      rw [div_lt_div_iff₀ two_pos (by linarith : (0 : ℝ) < p)]
      have := (lt_div_iff₀ hNpos).mp hp_lt
      linarith
    have hs_ltN : s_exp < (N : ℝ) := by
      dsimp only [s_exp]; rw [div_lt_iff₀ (by linarith : (0 : ℝ) < p)]; nlinarith
    have hr_lt4 : r < 4 := by
      dsimp only [r]; rw [div_lt_iff₀ hNa_pos]
      have := (lt_div_iff₀ hNpos).mp hp_lt; linarith
    have hp2r : 0 < p + 2 - r := by linarith
    let σ₀ : ℝ := ((N : ℝ) / 2 + s_exp) / 2
    have hσ₀_gt : (N : ℝ) / 2 < σ₀ := by dsimp only [σ₀]; linarith
    have hσ₀_lt : σ₀ < s_exp := by dsimp only [σ₀]; linarith
    have hm_div_lim : Tendsto (fun n => m / (q (L.φ n) - p)) atTop (𝓝 s_exp) := by
      have h1 := (tendsto_const_nhds (x := m)).div (hq_sub.sub tendsto_const_nhds) (sub_pos.mpr hpr).ne'
      have heq : m / (r - p) = s_exp := by
        have hrp : r - p = m * p / ((N : ℝ) + α) := by dsimp only [r, m]; field_simp [hNa_pos.ne']; ring
        rw [hrp]; dsimp only [s_exp]; field_simp [hNa_pos.ne', hm_pos.ne', (by linarith : p ≠ 0)]
      rwa [heq] at h1
    have hdom_int : Integrable (fun x : Euc N => (1 + ‖x‖ ^ (2 : ℕ)) ^ (-σ₀)) volume := by
      have hdim : Module.finrank ℝ (Euc N) = N := by simp [Euc]
      have h1 := integrable_rpow_neg_one_add_norm_sq (E := Euc N) (μ := volume) (r := 2 * σ₀)
        (by rw [hdim]; linarith)
      simpa [show -(2 * σ₀) / 2 = -σ₀ by ring] using h1
    let C_Φ : ℝ := max C_dec 1
    have hC_Φ : 1 ≤ C_Φ := le_max_right _ _
    let C_h_max : ℝ := 1 + 2 * |L.γ| * (max 1 (a₀ ^ (2 : ℕ))) ^ (m / 2)
    have hC_h_pos : 0 < C_h_max := by positivity
    -- Uniform upper bound on |h_n x| ≤ C_h_max * (1 + ‖x‖^2)^(-m/2)
    have hh_n_bd : ∀ᶠ n in atTop, ∀ x : Euc N,
        (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |h_n n x| ≤ C_h_max := by
      filter_upwards [L.h_unif 1 zero_lt_one] with n hn x
      have h1 := hn x
      let C₀ : ℝ := max 1 (a₀ ^ (2 : ℕ))
      have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hbr_le : 1 + ‖x‖ ^ (2 : ℕ) ≤ C₀ * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
        rw [mul_add, mul_one]
        have h3 : ‖x‖ ^ (2 : ℕ) ≤ C₀ * (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
          rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos ha₀_pos), mul_comm C₀]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
        linarith [le_max_left (1 : ℝ) (a₀ ^ (2 : ℕ))]
      have hh_lim_wt : (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |h_lim x| ≤ 2 * |L.γ| * C₀ ^ (m / 2) := by
        dsimp only [h_lim]
        have hbr_pos : 0 < 1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ) := by positivity
        have hge1 : 1 ≤ 1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ) := by linarith [div_nonneg (sq_nonneg ‖x‖) (sq_nonneg a₀)]
        have hpow_ge : (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2) ≤ (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1) :=
          Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
        rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.rpow_pos_of_pos hbr_pos _)]
        have hdiv_le : 2 * |L.γ| / (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1) ≤
            2 * |L.γ| / (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hbr_pos _) hpow_ge
        calc (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (2 * |L.γ| / (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1))
            ≤ (C₀ * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ))) ^ (m / 2) *
              (2 * |L.γ| / (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2)) :=
                mul_le_mul (Real.rpow_le_rpow (by positivity) hbr_le (by positivity)) hdiv_le (by positivity) (by positivity)
          _ = 2 * |L.γ| * C₀ ^ (m / 2) := by
              rw [Real.mul_rpow hC₀.le (by positivity)]
              field_simp [(Real.rpow_pos_of_pos hbr_pos (m / 2)).ne']
      have htri : |h_n n x| ≤ |h_n n x - h_lim x| + |h_lim x| := by
        have := abs_add_le (h_n n x - h_lim x) (h_lim x); simpa using this
      have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2))
      dsimp only [C_h_max]; linarith
    -- Uniform domination of (w₂ n x)^2 and |((w₁ n x)^2 - (w₂ n x)^2) / L.s n|
    let K_dom1 : ℝ := C_Φ ^ (2 / (r - p))
    let K_dom2 : ℝ := (2 * (p + 2) / ((r - 2) * (r - p))) * C_Φ ^ ((p + 2 - r) / (r - p)) * C_h_max
    have hdom_ev : ∀ᶠ n in atTop,
        (∀ x : Euc N, x ≠ 0 → (w₂ n x) ^ (2 : ℕ) ≤ K_dom1 * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-σ₀)) ∧
        (∀ x : Euc N, x ≠ 0 → |((w₁ n x) ^ (2 : ℕ) - (w₂ n x) ^ (2 : ℕ)) / L.s n| ≤
          K_dom2 * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-σ₀)) := by
      filter_upwards [hdec_sub, hh_n_bd,
        hm_div_lim.eventually (Ioi_mem_nhds hσ₀_lt),
        hq_sub.eventually (Iio_mem_nhds (by linarith : r < p + 2))] with n hdec hh_bd hσ_n hq_lt
      have hpq : p < q (L.φ n) := hpr.trans (hqr (L.φ n))
      have hw_rpow_le : ∀ x : Euc N, x ≠ 0 →
          (w₁ n x) ^ (q (L.φ n) - p) ≤ C_Φ * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) ∧
          (w₂ n x) ^ (q (L.φ n) - p) ≤ C_Φ * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) := by
        intro x hx
        rcases lt_or_ge ‖x‖ (ρ n) with hlt | hge
        · obtain ⟨hge₁, hge₂, hb₁, hb₂⟩ := (aligned_equations hN hα0 hp D (L.φ n)).1 x (norm_pos_iff.mpr hx) hlt
          have h1 : (w₁ n x) ^ (q (L.φ n) - p) ≤ Φ₁ n x := by
            change scaledBoundary p (q (L.φ n)) (μ n) (w₁ n x) = Φ₁ n x at hb₁; rw [← hb₁]; unfold scaledBoundary
            exact le_add_of_nonneg_left (mul_nonneg (hμ_pos n).le (Real.rpow_nonneg (hw₁_nn n x) _))
          have h2 : (w₂ n x) ^ (q (L.φ n) - p) ≤ Φ₂ n x := by
            change scaledBoundary p (q (L.φ n)) (μ n) (w₂ n x) = Φ₂ n x at hb₂; rw [← hb₂]; unfold scaledBoundary
            exact le_add_of_nonneg_left (mul_nonneg (hμ_pos n).le (Real.rpow_nonneg (hw₂_nn n x) _))
          exact ⟨h1.trans ((hdec x).2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))),
            h2.trans ((hdec x).2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))⟩
        · obtain ⟨hz₁, hz₂⟩ := (aligned_equations hN hα0 hp D (L.φ n)).2.1 x hge
          change w₁ n x = 0 at hz₁; change w₂ n x = 0 at hz₂; rw [hz₁, hz₂, Real.zero_rpow (sub_pos.mpr hpq).ne']
          exact ⟨by positivity, by positivity⟩
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (hw₂_nn n x) _) (hw_rpow_le x hx).2
          (div_nonneg two_pos.le (sub_pos.mpr hpq).le)
        rw [← Real.rpow_mul (hw₂_nn n x), mul_div_cancel₀ _ (sub_pos.mpr hpq).ne',
          Real.rpow_two, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)] at h1
        have hC_le : C_Φ ^ (2 / (q (L.φ n) - p)) ≤ K_dom1 :=
          Real.rpow_le_rpow_of_exponent_le hC_Φ (div_le_div_of_nonneg_left two_pos.le (sub_pos.mpr hpr) (by linarith [hqr (L.φ n)]))
        have hexp_le : -m / 2 * (2 / (q (L.φ n) - p)) ≤ -σ₀ := by
          have : -m / 2 * (2 / (q (L.φ n) - p)) = -(m / (q (L.φ n) - p)) := by ring
          linarith
        exact h1.trans (mul_le_mul hC_le (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖]) hexp_le)
          (by positivity) (by positivity))
      · rcases lt_or_ge ‖x‖ (ρ n) with hlt | hge
        · obtain ⟨hge₁, hge₂, hb₁, hb₂⟩ := (aligned_equations hN hα0 hp D (L.φ n)).1 x (norm_pos_iff.mpr hx) hlt
          obtain ⟨ξ, hξ_mem, hW_pos, hmvt, hW_le⟩ :=
            upper_branch_cauchy_mvt hp hpq (hμ_pos n) two_pos hge₁ hge₂
          have hdiff : ((w₁ n x) ^ (2 : ℕ) - (w₂ n x) ^ (2 : ℕ)) / L.s n =
              (2 * ξ ^ (p + 2 - 2) / ((q (L.φ n) - p) * ξ ^ (q (L.φ n) - 2) - (p - 2) * μ n)) * h_n n x := by
            rw [← Real.rpow_two (w₁ n x), ← Real.rpow_two (w₂ n x), hmvt, hb₁, hb₂, mul_div_assoc]
          rw [hdiff, abs_mul, abs_of_pos hW_pos]
          have hξ_pos : 0 < ξ := (scaledJump_pos hp hpq (hμ_pos n)).trans_le ((le_min hge₁ hge₂).trans hξ_mem.1)
          have hξ_qp : ξ ^ (q (L.φ n) - p) ≤ C_Φ * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) := by
            have hmax : (max (w₁ n x) (w₂ n x)) ^ (q (L.φ n) - p) ≤ C_Φ * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) := by
              rcases le_total (w₁ n x) (w₂ n x) with h | h
              · rw [max_eq_right h]; exact (hw_rpow_le x hx).2
              · rw [max_eq_left h]; exact (hw_rpow_le x hx).1
            exact (Real.rpow_le_rpow hξ_pos.le hξ_mem.2 (sub_pos.mpr hpq).le).trans hmax
          have hξ_pow : ξ ^ (p + 2 - q (L.φ n)) ≤
              C_Φ ^ ((p + 2 - r) / (r - p)) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-(m / 2) * ((p + 2 - q (L.φ n)) / (q (L.φ n) - p))) := by
            have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hξ_pos.le _) hξ_qp
              (div_nonneg (by linarith : 0 ≤ p + 2 - q (L.φ n)) (sub_pos.mpr hpq).le)
            rw [← Real.rpow_mul hξ_pos.le, mul_div_cancel₀ _ (sub_pos.mpr hpq).ne',
              Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)] at h1
            have hC_le : C_Φ ^ ((p + 2 - q (L.φ n)) / (q (L.φ n) - p)) ≤ C_Φ ^ ((p + 2 - r) / (r - p)) := by
              refine Real.rpow_le_rpow_of_exponent_le hC_Φ ?_
              exact div_le_div₀ (by linarith) (by linarith [hqr (L.φ n)]) (sub_pos.mpr hpr) (by linarith [hqr (L.φ n)])
            have hexp : -m / 2 * ((p + 2 - q (L.φ n)) / (q (L.φ n) - p)) =
                -(m / 2) * ((p + 2 - q (L.φ n)) / (q (L.φ n) - p)) := by ring
            rw [hexp] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right hC_le (by positivity))
          have hcoeff_le : 2 * q (L.φ n) / ((q (L.φ n) - 2) * (q (L.φ n) - p)) ≤
              2 * (p + 2) / ((r - 2) * (r - p)) :=
            div_le_div₀ (by positivity) (by linarith) (mul_pos (by linarith) (by linarith))
              (mul_le_mul (by linarith [hqr (L.φ n)]) (by linarith [hqr (L.φ n)]) (by linarith) (by linarith))
          have hh_x : |h_n n x| ≤ C_h_max * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) := by
            rw [neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
            exact hh_bd x
          have hcomb_exp : -(m / 2) * ((p + 2 - q (L.φ n)) / (q (L.φ n) - p)) + -m / 2 = -(m / (q (L.φ n) - p)) := by
            have hne : q (L.φ n) - p ≠ 0 := (sub_pos.mpr hpq).ne'
            field_simp [hne]; ring
          calc (2 * ξ ^ (p + 2 - 2) / ((q (L.φ n) - p) * ξ ^ (q (L.φ n) - 2) - (p - 2) * μ n)) * |h_n n x|
              ≤ ((2 * (p + 2) / ((r - 2) * (r - p))) * (C_Φ ^ ((p + 2 - r) / (r - p)) *
                  (1 + ‖x‖ ^ (2 : ℕ)) ^ (-(m / 2) * ((p + 2 - q (L.φ n)) / (q (L.φ n) - p))))) *
                  (C_h_max * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2)) :=
                mul_le_mul (hW_le.trans (mul_le_mul hcoeff_le hξ_pow (by positivity) (by positivity))) hh_x (abs_nonneg _) (by positivity)
            _ = K_dom2 * ((1 + ‖x‖ ^ (2 : ℕ)) ^ (-(m / 2) * ((p + 2 - q (L.φ n)) / (q (L.φ n) - p))) *
                  (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2)) := by dsimp only [K_dom2]; ring
            _ = K_dom2 * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-(m / (q (L.φ n) - p))) := by
                  rw [← Real.rpow_add (by positivity), hcomb_exp]
            _ ≤ K_dom2 * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-σ₀) :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖])
                    (by linarith)) (by positivity)
        · obtain ⟨hz₁, hz₂⟩ := (aligned_equations hN hα0 hp D (L.φ n)).2.1 x hge
          change w₁ n x = 0 at hz₁; change w₂ n x = 0 at hz₂; rw [hz₁, hz₂]; simp; positivity
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hdom_ev
    -- Limit of ∫ (w₂ (n + n₀))^2 → ∫ (w₀)^2
    have hI_w₂ : Tendsto (fun n => ∫ x : Euc N, (w₂ (n + n₀) x) ^ (2 : ℕ)) atTop
        (𝓝 (∫ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s_exp))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun x => K_dom1 * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-σ₀)) ?_ (hdom_int.const_mul K_dom1) ?_ ?_
      · intro n; exact (hw₂_sq_int (n + n₀)).aestronglyMeasurable
      · intro n
        let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
        filter_upwards [(volume : Measure (Euc N)).ae_ne (0 : Euc N)] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (hn₀ (n + n₀) (Nat.le_add_left n₀ n)).1 x hx
      · let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
        filter_upwards [(volume : Measure (Euc N)).ae_ne (0 : Euc N)] with x hx
        have h1 := ((hw_pt x hx).2.comp (tendsto_add_atTop_nat n₀)).pow 2
        have hw₀2 : (w₀ x) ^ (2 : ℕ) = (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s_exp) := by
          dsimp only [w₀, s_exp]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
          congr 1; ring
        rwa [hw₀2] at h1
    -- Limit of ∫ ((w₁ (n + n₀))^2 - (w₂ (n + n₀))^2) / L.s (n + n₀)
    have hI_diff : Tendsto (fun n => ∫ x : Euc N, ((w₁ (n + n₀) x) ^ (2 : ℕ) - (w₂ (n + n₀) x) ^ (2 : ℕ)) / L.s (n + n₀))
        atTop (𝓝 (((4 * s_exp / m) * L.γ) * ∫ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s_exp - 1))) := by
      rw [← integral_const_mul]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun x => K_dom2 * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-σ₀)) ?_ (hdom_int.const_mul K_dom2) ?_ ?_
      · intro n; exact (((hw₁_sq_int _).sub (hw₂_sq_int _)).div_const _).aestronglyMeasurable
      · intro n
        let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
        filter_upwards [(volume : Measure (Euc N)).ae_ne (0 : Euc N)] with x hx
        rw [Real.norm_eq_abs]
        exact (hn₀ (n + n₀) (Nat.le_add_left n₀ n)).2 x hx
      · let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
        filter_upwards [(volume : Measure (Euc N)).ae_ne (0 : Euc N)] with x hx
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hw₀x : 0 < w₀ x := Real.rpow_pos_of_pos (by positivity) _
        have hw₁_x := (hw_pt x hx).1.comp (tendsto_add_atTop_nat n₀)
        have hw₂_x := (hw_pt x hx).2.comp (tendsto_add_atTop_nat n₀)
        have hh_x : Tendsto (fun n => h_n (n + n₀) x) atTop (𝓝 (h_lim x)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_add_atTop_nat n₀).eventually (L.h_unif ε hε))
          refine ⟨N₁, fun n hn => ?_⟩
          have h := hN₁ n hn x
          have hge1 : 1 ≤ (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) := Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) (by positivity)
          rw [Real.dist_eq]; nlinarith [abs_nonneg (h_n (n + n₀) x - h_lim x)]
        have hex_ξ : ∀ᶠ n in atTop, ∃ ξ ∈ Set.Icc (min (w₁ (n + n₀) x) (w₂ (n + n₀) x))
            (max (w₁ (n + n₀) x) (w₂ (n + n₀) x)),
            ((w₁ (n + n₀) x) ^ (2 : ℕ) - (w₂ (n + n₀) x) ^ (2 : ℕ)) / L.s (n + n₀) =
            (2 * ξ ^ p / ((q (L.φ (n + n₀)) - p) * ξ ^ (q (L.φ (n + n₀)) - 2) - (p - 2) * μ (n + n₀))) *
              h_n (n + n₀) x := by
          filter_upwards [(hρ_sub.comp (tendsto_add_atTop_nat n₀)).eventually (eventually_gt_atTop ‖x‖)] with n hn
          have hpq : p < q (L.φ (n + n₀)) := hpr.trans (hqr (L.φ (n + n₀)))
          obtain ⟨hge₁, hge₂, hb₁, hb₂⟩ := (aligned_equations hN hα0 hp D (L.φ (n + n₀))).1 x hx_pos hn
          obtain ⟨ξ, hξ_mem, _, hmvt, _⟩ := upper_branch_cauchy_mvt hp hpq (hμ_pos (n + n₀)) two_pos hge₁ hge₂
          refine ⟨ξ, hξ_mem, ?_⟩
          rw [← Real.rpow_two (w₁ _ x), ← Real.rpow_two (w₂ _ x), hmvt, hb₁, hb₂, mul_div_assoc]
          simp only [add_sub_cancel_right]; rfl
        let ξ_seq : ℕ → ℝ := fun n => if h : ∃ ξ ∈ Set.Icc (min (w₁ (n + n₀) x) (w₂ (n + n₀) x))
            (max (w₁ (n + n₀) x) (w₂ (n + n₀) x)),
            ((w₁ (n + n₀) x) ^ (2 : ℕ) - (w₂ (n + n₀) x) ^ (2 : ℕ)) / L.s (n + n₀) =
            (2 * ξ ^ p / ((q (L.φ (n + n₀)) - p) * ξ ^ (q (L.φ (n + n₀)) - 2) - (p - 2) * μ (n + n₀))) *
              h_n (n + n₀) x
            then Classical.choose h else w₀ x
        have hξ_lim : Tendsto ξ_seq atTop (𝓝 (w₀ x)) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hw₁_x.min hw₂_x |>.trans_eq (by rw [min_self]))
            (hw₁_x.max hw₂_x |>.trans_eq (by rw [max_self])) ?_ ?_
          · filter_upwards [hex_ξ] with n hn; dsimp only [ξ_seq]; simp only [hn, ↓reduceDIte]; exact (Classical.choose_spec hn).1.1
          · filter_upwards [hex_ξ] with n hn; dsimp only [ξ_seq]; simp only [hn, ↓reduceDIte]; exact (Classical.choose_spec hn).1.2
        have hq_n := hq_sub.comp (tendsto_add_atTop_nat n₀)
        have hμ_n := hμ_sub.comp (tendsto_add_atTop_nat n₀)
        have hnum := ((Real.continuousAt_rpow_const (w₀ x) p (Or.inl hw₀x.ne')).tendsto.comp hξ_lim).const_mul 2
        have hden : Tendsto (fun n => (q (L.φ (n + n₀)) - p) * (ξ_seq n) ^ (q (L.φ (n + n₀)) - 2) - (p - 2) * μ (n + n₀))
            atTop (𝓝 ((r - p) * (w₀ x) ^ (r - 2))) := by
          have h1 := (hq_n.sub (tendsto_const_nhds (x := p))).mul (Filter.Tendsto.rpow hξ_lim (hq_n.sub (tendsto_const_nhds (x := (2 : ℝ)))) (Or.inl hw₀x.ne'))
          simpa using h1.sub (hμ_n.const_mul (p - 2))
        have hden_ne : (r - p) * (w₀ x) ^ (r - 2) ≠ 0 := mul_ne_zero (sub_pos.mpr hpr).ne' (Real.rpow_pos_of_pos hw₀x _).ne'
        have hprod := (hnum.div hden hden_ne).mul hh_x
        have hlim_eq : 2 * (w₀ x) ^ p / ((r - p) * (w₀ x) ^ (r - 2)) * h_lim x =
            4 * s_exp / m * L.γ * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s_exp - 1) := by
          have hbr_pos : 0 < 1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ) := by positivity
          have hpow1 : (w₀ x) ^ p / (w₀ x) ^ (r - 2) =
              (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s_exp + m / 2) := by
            rw [← Real.rpow_sub hw₀x]
            dsimp only [w₀]
            rw [← Real.rpow_mul hbr_pos.le]
            congr 1
            dsimp only [r, m, s_exp]; field_simp [hNa_pos.ne', (by linarith : p ≠ 0)]; ring
          have hpow2 : (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s_exp + m / 2) /
              (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1) =
              (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s_exp - 1) := by
            rw [← Real.rpow_sub hbr_pos]; congr 1; ring
          have hcoeff : 2 / (r - p) * (2 * L.γ) = 4 * s_exp / m * L.γ := by
            have hrp : r - p = m * p / ((N : ℝ) + α) := by dsimp only [r, m]; field_simp [hNa_pos.ne']; ring
            rw [hrp]; dsimp only [s_exp]; field_simp [hNa_pos.ne', hm_pos.ne', (by linarith : p ≠ 0)]; ring
          dsimp only [h_lim]
          calc 2 * (w₀ x) ^ p / ((r - p) * (w₀ x) ^ (r - 2)) *
                (2 * L.γ / (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1))
              = (2 / (r - p) * (2 * L.γ)) * (((w₀ x) ^ p / (w₀ x) ^ (r - 2)) /
                (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1)) := by rw [← div_mul_div_comm]; ring
            _ = _ := by rw [hcoeff, hpow1, hpow2]
        rw [hlim_eq] at hprod
        refine hprod.congr' ?_
        filter_upwards [hex_ξ] with n hn
        change 2 * (ξ_seq n) ^ p / ((q (L.φ (n + n₀)) - p) * (ξ_seq n) ^ (q (L.φ (n + n₀)) - 2) - (p - 2) * μ (n + n₀)) * h_n (n + n₀) x = _; dsimp only [ξ_seq]; simp only [hn, ↓reduceDIte]; exact (Classical.choose_spec hn).2.symm
    -- Equate LHS and RHS limits!
    have hRhs := (L.h_lamN.comp (tendsto_add_atTop_nat n₀)).mul hI_w₂
    have hLhs_eq_Rhs := tendsto_nhds_unique hI_diff (hRhs.congr fun n => (hmass_w (n + n₀)).symm)
    obtain ⟨hI_pos, hratio⟩ := bubble_moment_ratio hN ha₀_pos hs_gt
    have hLhs_simp : 4 * s_exp / m * L.γ * (∫ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s_exp - 1)) =
        (4 * (s_exp - (N : ℝ) / 2) / m * L.γ) * (∫ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s_exp)) := by
      have h1 : 4 * s_exp / m * L.γ * (∫ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s_exp - 1)) =
          4 / m * L.γ * (s_exp * (∫ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s_exp - 1))) := by ring
      rw [h1, hratio]; ring
    rw [hLhs_simp] at hLhs_eq_Rhs
    have hcancel_I := mul_right_cancel₀ hI_pos.ne' hLhs_eq_Rhs
    have hdiff_zero : 4 * (s_exp - (N : ℝ)) / m * L.γ = 0 := by dsimp only [m] at hcancel_I ⊢; linear_combination hcancel_I
    have hcoeff_ne : 4 * (s_exp - (N : ℝ)) / m ≠ 0 := div_ne_zero (by linarith) hm_pos.ne'
    exact L.hγ_ne ((mul_eq_zero.mp hdiff_zero).resolve_left hcoeff_ne)
  · -- ========================================================================
    -- REGIME 2: r = 4  (p = 2(N + α)/N)
    -- ========================================================================
    have hr4 : r = 4 := by dsimp only [r]; rw [hp_eq]; field_simp [hNpos.ne', hNa_pos.ne']; ring
    have hp2r : 0 < p + 2 - r := by linarith
    -- Step 2a: ∫ (w₂ n)^2 → +∞
    have hI_w₂_top : Tendsto (fun n => ∫ x : Euc N, (w₂ n x) ^ (2 : ℕ)) atTop atTop := by
      rw [tendsto_atTop]
      intro M
      obtain ⟨R, hR_pos, hR_gt⟩ := critical_bubble_L2_diverges (N := N) hN ha₀_pos (M + 1)
      have hball_lim : Tendsto (fun n => ∫ x in Metric.ball (0 : Euc N) R, (w₂ n x) ^ (2 : ℕ)) atTop
          (𝓝 (∫ x in Metric.ball (0 : Euc N) R, (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-(N : ℝ) / 2))) := by
        obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp hdec_sub
        have hdom_B : IntegrableOn (fun _ : Euc N => (C_dec ^ (2 / p))) (Metric.ball (0 : Euc N) R) volume :=
          integrableOn_const (hs := measure_ball_lt_top.ne)
        have hlim_shift : Tendsto (fun n => ∫ x in Metric.ball (0 : Euc N) R, (w₂ (n + n₁) x) ^ (2 : ℕ)) atTop
            (𝓝 (∫ x in Metric.ball (0 : Euc N) R, (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-(N : ℝ) / 2))) := by
          refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => C_dec ^ (2 / p)) ?_ hdom_B ?_ ?_
          · intro n; exact (hw₂_sq_int (n + n₁)).aestronglyMeasurable.restrict
          · intro n
            refine Eventually.of_forall fun x => ?_
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have h1 := ((hn₁ (n + n₁) (Nat.le_add_left n₁ n) x).2.1).trans
              (mul_le_of_le_one_right hC_dec.le (Real.rpow_le_one_of_one_le_of_nonpos
                (by linarith [sq_nonneg ‖x‖]) (by linarith [hNpos.trans hβ_gtN])))
            have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (hw₂_nn (n + n₁) x) p) h1 (div_nonneg two_pos.le (by linarith : 0 ≤ p))
            rwa [← Real.rpow_mul (hw₂_nn _ x), mul_div_cancel₀ _ (by linarith : p ≠ 0), Real.rpow_two] at h2
          · let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
            have hae : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Euc N) R)), x ≠ 0 :=
              ae_restrict_of_ae ((volume : Measure (Euc N)).ae_ne (0 : Euc N))
            filter_upwards [hae] with x hx
            have h1 := ((hw_pt x hx).2.comp (tendsto_add_atTop_nat n₁)).pow 2
            have hw₀2 : (w₀ x) ^ (2 : ℕ) = (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-(N : ℝ) / 2) := by
              dsimp only [w₀]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
              congr 1; rw [hp_eq]; field_simp [hNpos.ne', hNa_pos.ne']; ring
            rwa [hw₀2] at h1
        exact (tendsto_add_atTop_iff_nat n₁).mp hlim_shift
      filter_upwards [hball_lim.eventually (Ioi_mem_nhds (by linarith : M < ∫ x in Metric.ball (0 : Euc N) R,
        (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-(N : ℝ) / 2)))] with n hn
      have hmono := setIntegral_le_integral (s := Metric.ball (0 : Euc N) R) (hw₂_sq_int n) (Eventually.of_forall fun x => sq_nonneg _)
      exact hn.le.trans hmono
    -- Step 2b: Pointwise comparison (1 + ‖x‖^2)^(-m/2) ≤ C₃ * (w_i n x)^(q - p) on B(0, ρ_n)
    let c_lo : ℝ := (max 1 (a₀ ^ (2 : ℕ))⁻¹) ^ (-m / 2)
    have hc_lo_pos : 0 < c_lo := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
    have hv₀_lb : ∀ x : Euc N, c_lo * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) ≤ v₀ x := by
      intro x
      have hbr_le : 1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ) ≤ max 1 (a₀ ^ (2 : ℕ))⁻¹ * (1 + ‖x‖ ^ (2 : ℕ)) := by
        rw [mul_add, mul_one, div_eq_mul_inv]
        exact add_le_add (le_max_left _ _) (by rw [mul_comm (max _ _)]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
      have hp_le := Real.rpow_le_rpow_of_nonpos (by positivity) hbr_le (by linarith : -m / 2 ≤ 0)
      rwa [Real.mul_rpow (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le (by positivity)] at hp_le
    -- Uniform constants for splitting |h_n x| ≤ |h_n x - h_lim x| + |h_lim x|
    let K_b : ℝ := 1 + 2 * (r + 1 - p) / (r * (p - 2))
    have hK_b : 0 < K_b := by
      have : 0 < 2 * (r + 1 - p) / (r * (p - 2)) := div_pos (mul_pos two_pos (by linarith)) (mul_pos (by linarith) (by linarith))
      dsimp only [K_b]; linarith
    let C_split : ℝ := (2 * (p + 2) / ((r - 2) * (r - p))) * (4 * K_b / c_lo)
    have hC_split : 0 < C_split := by positivity
    let C_h0 : ℝ := 2 * |L.γ| * (max 1 (a₀ ^ (2 : ℕ))) ^ (m / 2 + 1)
    have hC_h0 : 0 ≤ C_h0 := by positivity
    let C_Φ : ℝ := max C_dec 1
    have hC_Φ : 1 ≤ C_Φ := le_max_right _ _
    let C_B : ℝ := C_split * C_h0 * (2 * C_Φ ^ (2 / (r - p)))
    have hC_B : 0 ≤ C_B := by positivity
    have hdom_B : Integrable (fun x : Euc N => (1 + ‖x‖ ^ (2 : ℕ)) ^ (-((N : ℝ) + 1) / 2)) volume := by
      have hdim : Module.finrank ℝ (Euc N) = N := by simp [Euc]
      exact integrable_rpow_neg_one_add_norm_sq (E := Euc N) (μ := volume) (r := (N : ℝ) + 1) (by rw [hdim]; linarith)
    let M_B : ℝ := C_B * ∫ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ)) ^ (-((N : ℝ) + 1) / 2)
    -- Show |2 * N / m * L.γ| ≤ 2 * C_split * ε for EVERY ε > 0!
    have hγ_le_eps : ∀ ε : ℝ, 0 < ε → |2 * (N : ℝ) / m * L.γ| ≤ 2 * C_split * ε := by
      intro ε hε
      have hlam_a : Tendsto (fun n => (lam n) ^ α) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.one_rpow] using
          (Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).tendsto.comp hlam_sub
      have hm_div_lim : Tendsto (fun n => m / (q (L.φ n) - p)) atTop (𝓝 ((N : ℝ) / 2)) := by
        have h1 := (tendsto_const_nhds (x := m)).div (hq_sub.sub tendsto_const_nhds) (sub_pos.mpr hpr).ne'
        have heq : m / (r - p) = (N : ℝ) / 2 := by
          have hrp : r - p = m * p / ((N : ℝ) + α) := by dsimp only [r, m]; field_simp [hNa_pos.ne']; ring
          rw [hrp, hp_eq]; field_simp [hNa_pos.ne', hm_pos.ne', hNpos.ne']
        rwa [heq] at h1
      have hbound_ev : ∀ᶠ n in atTop,
          |((lam n) ^ N - 1) / L.s n| ≤ C_split * ε * ((lam n) ^ N + 1) + M_B / (∫ x : Euc N, (w₂ n x) ^ (2 : ℕ)) := by
        filter_upwards [L.h_unif ε hε, hdec_sub,
          L.hφ.tendsto_atTop.eventually (D.hV₁_lim (c_lo / 2) (half_pos hc_lo_pos)),
          L.hφ.tendsto_atTop.eventually (D.hV₂_lim (c_lo / 4) (by positivity)),
          hlam_a.eventually (Ioi_mem_nhds (by norm_num : (2 : ℝ) / 3 < 1)),
          hq_sub.eventually (Iio_mem_nhds (lt_min (lt_add_one r) (by linarith : r < p + 2))),
          hm_div_lim.eventually (Ioi_mem_nhds (by linarith : ((N : ℝ) - 1) / 2 < (N : ℝ) / 2)),
          hI_w₂_top.eventually (eventually_gt_atTop (0 : ℝ))] with
          n hunif hdec hV₁_lo hV₂_lo hlam_23 hq_lt hm_gt hIw₂_pos
        have hpq : p < q (L.φ n) := hpr.trans (hqr (L.φ n))
        have hq_lt1 : q (L.φ n) < r + 1 := hq_lt.trans_le (min_le_left _ _)
        have hq_lt2 : q (L.φ n) < p + 2 := hq_lt.trans_le (min_le_right _ _)
        have hpt_bd : ∀ x : Euc N, x ≠ 0 →
            |((w₁ n x) ^ (2 : ℕ) - (w₂ n x) ^ (2 : ℕ)) / L.s n| ≤
              C_split * ε * ((w₁ n x) ^ (2 : ℕ) + (w₂ n x) ^ (2 : ℕ)) +
              C_B * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-((N : ℝ) + 1) / 2) := by
          intro x hx
          rcases lt_or_ge ‖x‖ (ρ n) with hlt | hge
          · obtain ⟨hge₁, hge₂, hb₁, hb₂⟩ := (aligned_equations hN hα0 hp D (L.φ n)).1 x (norm_pos_iff.mpr hx) hlt
            obtain ⟨ξ, hξ_mem, hW_pos, hmvt, hW_le⟩ :=
              upper_branch_cauchy_mvt hp hpq (hμ_pos n) two_pos hge₁ hge₂
            have hdiff : ((w₁ n x) ^ (2 : ℕ) - (w₂ n x) ^ (2 : ℕ)) / L.s n =
                (2 * ξ ^ (p + 2 - 2) / ((q (L.φ n) - p) * ξ ^ (q (L.φ n) - 2) - (p - 2) * μ n)) * h_n n x := by
              rw [← Real.rpow_two (w₁ n x), ← Real.rpow_two (w₂ n x), hmvt, hb₁, hb₂, mul_div_assoc]
            rw [hdiff, abs_mul, abs_of_pos hW_pos]
            -- Lower bound Φ₁ x, Φ₂ x by (c_lo / 4) * (1 + ‖x‖^2)^(-m/2)
            have hΦ₁_lb : (c_lo / 4) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) ≤ Φ₁ n x := by
              have h1 := hV₁_lo x
              have h2 := hv₀_lb x
              have h3 : |Φ₁ n x - v₀ x| < (c_lo / 2) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) := by
                rw [neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv, lt_div_iff₀ (by positivity), mul_comm]; exact h1
              linarith only [h2, (abs_lt.mp h3).1, show 0 ≤ c_lo * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) by positivity]
            have hΦ₂_lb : (c_lo / 4) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) ≤ Φ₂ n x := by
              have h1 := hV₂_lo x
              have h2 := hv₀_lb x
              have h3 : |TfcTf000.potential ⟨N, α, p, q (L.φ n)⟩ (w₂ n) x - v₀ x| <
                  (c_lo / 4) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) := by
                rw [neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv, lt_div_iff₀ (by positivity), mul_comm]; exact h1
              have hV2_ge : (3 * c_lo / 4) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) ≤
                  TfcTf000.potential ⟨N, α, p, q (L.φ n)⟩ (w₂ n) x := by linarith [(abs_lt.mp h3).1]
              dsimp only [Φ₂]
              calc (c_lo / 4) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2)
                  ≤ (2 / 3) * ((3 * c_lo / 4) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2)) := by
                    have : 0 ≤ c_lo * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) := by positivity
                    linarith
                _ ≤ (lam n) ^ α * TfcTf000.potential ⟨N, α, p, q (L.φ n)⟩ (w₂ n) x :=
                    mul_le_mul hlam_23.le hV2_ge (by positivity) (by positivity)
            -- Hence (1 + ‖x‖^2)^(-m/2) ≤ (4 * K_b / c_lo) * (max (w₁ n x) (w₂ n x))^(q - p)
            have hcoeff_b : 1 + 2 * (q (L.φ n) - p) / (q (L.φ n) * (p - 2)) ≤ K_b := by
              dsimp only [K_b]
              have : 2 * (q (L.φ n) - p) / (q (L.φ n) * (p - 2)) ≤ 2 * (r + 1 - p) / (r * (p - 2)) :=
                div_le_div₀ (by linarith) (by linarith) (mul_pos (by linarith) (by linarith))
                  (mul_le_mul_of_nonneg_right (hqr (L.φ n)).le (by linarith))
              linarith
            have hbr_le_max : (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) ≤
                (4 * K_b / c_lo) * (max (w₁ n x) (w₂ n x)) ^ (q (L.φ n) - p) := by
              have h1 := scaledBoundary_le_rpow hp hpq (hμ_pos n) hge₁
              rw [hb₁] at h1
              have h2 : (c_lo / 4) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) ≤ K_b * (w₁ n x) ^ (q (L.φ n) - p) :=
                hΦ₁_lb.trans (h1.trans (mul_le_mul_of_nonneg_right hcoeff_b (Real.rpow_nonneg (hw₁_nn n x) _)))
              have h3 : (w₁ n x) ^ (q (L.φ n) - p) ≤ (max (w₁ n x) (w₂ n x)) ^ (q (L.φ n) - p) :=
                Real.rpow_le_rpow (hw₁_nn n x) (le_max_left _ _) (sub_pos.mpr hpq).le
              have h4 : (c_lo / 4) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) ≤ K_b * (max (w₁ n x) (w₂ n x)) ^ (q (L.φ n) - p) :=
                h2.trans (mul_le_mul_of_nonneg_left h3 hK_b.le)
              rw [div_mul_eq_mul_div, le_div_iff₀ hc_lo_pos]
              linarith
            have hW_times_wt : (2 * ξ ^ (p + 2 - 2) / ((q (L.φ n) - p) * ξ ^ (q (L.φ n) - 2) - (p - 2) * μ n)) *
                (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) ≤ C_split * ((w₁ n x) ^ (2 : ℕ) + (w₂ n x) ^ (2 : ℕ)) := by
              have hξ_pos : 0 < ξ := (scaledJump_pos hp hpq (hμ_pos n)).trans_le ((le_min hge₁ hge₂).trans hξ_mem.1)
              have hcoeff_W : 2 * q (L.φ n) / ((q (L.φ n) - 2) * (q (L.φ n) - p)) ≤ 2 * (p + 2) / ((r - 2) * (r - p)) :=
                div_le_div₀ (by positivity) (by linarith) (mul_pos (by linarith) (by linarith))
                  (mul_le_mul (by linarith [hqr (L.φ n)]) (by linarith [hqr (L.φ n)]) (by linarith) (by linarith))
              have hξ_le_max : ξ ^ (p + 2 - q (L.φ n)) ≤ (max (w₁ n x) (w₂ n x)) ^ (p + 2 - q (L.φ n)) :=
                Real.rpow_le_rpow hξ_pos.le hξ_mem.2 (by linarith)
              have hmax_pos : 0 < max (w₁ n x) (w₂ n x) := hξ_pos.trans_le hξ_mem.2
              have hmax_sq : (max (w₁ n x) (w₂ n x)) ^ (p + 2 - q (L.φ n)) *
                  (max (w₁ n x) (w₂ n x)) ^ (q (L.φ n) - p) = (max (w₁ n x) (w₂ n x)) ^ (2 : ℕ) := by
                rw [← Real.rpow_add hmax_pos, show p + 2 - q (L.φ n) + (q (L.φ n) - p) = 2 by ring, Real.rpow_two]
              have hmax_le_sum : (max (w₁ n x) (w₂ n x)) ^ (2 : ℕ) ≤ (w₁ n x) ^ (2 : ℕ) + (w₂ n x) ^ (2 : ℕ) := by
                rcases le_total (w₁ n x) (w₂ n x) with h | h
                · rw [max_eq_right h]; linarith [sq_nonneg (w₁ n x)]
                · rw [max_eq_left h]; linarith [sq_nonneg (w₂ n x)]
              calc _ ≤ ((2 * (p + 2) / ((r - 2) * (r - p))) * (max (w₁ n x) (w₂ n x)) ^ (p + 2 - q (L.φ n))) *
                    ((4 * K_b / c_lo) * (max (w₁ n x) (w₂ n x)) ^ (q (L.φ n) - p)) :=
                      mul_le_mul (hW_le.trans (mul_le_mul hcoeff_W hξ_le_max (by positivity) (by positivity)))
                        hbr_le_max (by positivity) (by positivity)
                _ = C_split * ((max (w₁ n x) (w₂ n x)) ^ (p + 2 - q (L.φ n)) *
                    (max (w₁ n x) (w₂ n x)) ^ (q (L.φ n) - p)) := by dsimp only [C_split]; ring
                _ = C_split * (max (w₁ n x) (w₂ n x)) ^ (2 : ℕ) := by rw [hmax_sq]
                _ ≤ C_split * ((w₁ n x) ^ (2 : ℕ) + (w₂ n x) ^ (2 : ℕ)) := mul_le_mul_of_nonneg_left hmax_le_sum hC_split.le
            -- Split |h_n n x| ≤ ε * (1+‖x‖^2)^(-m/2) + C_h0 * (1+‖x‖^2)^(-m/2 - 1)
            have hh_err : |h_n n x - h_lim x| ≤ ε * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) := by
              rw [neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
              exact (hunif x).le
            have hh_lim_le : |h_lim x| ≤ C_h0 * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2 - 1) := by
              let C₀ : ℝ := max 1 (a₀ ^ (2 : ℕ))
              have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
              have hbr_le : 1 + ‖x‖ ^ (2 : ℕ) ≤ C₀ * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
                rw [mul_add, mul_one]
                have h3 : ‖x‖ ^ (2 : ℕ) ≤ C₀ * (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
                  rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos ha₀_pos), mul_comm C₀]
                  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
                linarith [le_max_left (1 : ℝ) (a₀ ^ (2 : ℕ))]
              have hpow_le : (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2 + 1) ≤ C₀ ^ (m / 2 + 1) * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1) := by
                calc _ ≤ (C₀ * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ))) ^ (m / 2 + 1) :=
                      Real.rpow_le_rpow (by positivity) hbr_le (by positivity)
                  _ = _ := Real.mul_rpow hC₀.le (by positivity)
              dsimp only [h_lim, C_h0]
              rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos (by positivity : 0 < (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1))]
              have hexp_eq : -m / 2 - 1 = -(m / 2 + 1) := by ring
              rw [hexp_eq, Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
              calc 2 * |L.γ| * (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2 + 1)
                  ≤ 2 * |L.γ| * (C₀ ^ (m / 2 + 1) * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1)) :=
                    mul_le_mul_of_nonneg_left hpow_le (by positivity)
                _ = 2 * |L.γ| * C₀ ^ (m / 2 + 1) * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1) := by ring
            have htri : |h_n n x| ≤ ε * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) +
                C_h0 * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-1 : ℝ) := by
              have h1 := abs_add_le (h_n n x - h_lim x) (h_lim x)
              simp only [sub_add_cancel] at h1
              have hsp : (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2 - 1) =
                  (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-1 : ℝ) := by
                rw [← Real.rpow_add (by positivity)]; congr 1
              rw [hsp] at hh_lim_le; linarith
            -- Bound ((w₁ n x)^2 + (w₂ n x)^2) * (1 + ‖x‖^2)^(-1) ≤ 2 * C_Φ^(2/(r-p)) * (1 + ‖x‖^2)^(-(N+1)/2)
            have hsum_sq_bd : ((w₁ n x) ^ (2 : ℕ) + (w₂ n x) ^ (2 : ℕ)) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-1 : ℝ) ≤
                2 * C_Φ ^ (2 / (r - p)) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-((N : ℝ) + 1) / 2) := by
              have hsq_le : ∀ w_val : ℝ, 0 ≤ w_val → w_val ^ (q (L.φ n) - p) ≤ C_Φ * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) →
                  w_val ^ (2 : ℕ) ≤ C_Φ ^ (2 / (r - p)) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-((N : ℝ) - 1) / 2) := by
                intro w_val hw_nn hw_bd
                have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hw_nn _) hw_bd (div_nonneg two_pos.le (sub_pos.mpr hpq).le)
                rw [← Real.rpow_mul hw_nn, mul_div_cancel₀ _ (sub_pos.mpr hpq).ne', Real.rpow_two,
                  Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)] at h1
                have hC_le : C_Φ ^ (2 / (q (L.φ n) - p)) ≤ C_Φ ^ (2 / (r - p)) :=
                  Real.rpow_le_rpow_of_exponent_le hC_Φ (div_le_div_of_nonneg_left two_pos.le (sub_pos.mpr hpr) (by linarith [hqr (L.φ n)]))
                have hexp_le : -m / 2 * (2 / (q (L.φ n) - p)) ≤ -((N : ℝ) - 1) / 2 := by
                  have : -m / 2 * (2 / (q (L.φ n) - p)) = -(m / (q (L.φ n) - p)) := by ring
                  linarith
                exact h1.trans (mul_le_mul hC_le (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖]) hexp_le)
                  (by positivity) (by positivity))
              have h1_le : (w₁ n x) ^ (q (L.φ n) - p) ≤ C_Φ * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) := by
                have ha : (w₁ n x) ^ (q (L.φ n) - p) ≤ Φ₁ n x := by
                  change scaledBoundary p (q (L.φ n)) (μ n) (w₁ n x) = Φ₁ n x at hb₁; rw [← hb₁]; unfold scaledBoundary
                  exact le_add_of_nonneg_left (mul_nonneg (hμ_pos n).le (Real.rpow_nonneg (hw₁_nn n x) _))
                exact ha.trans ((hdec x).2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
              have h2_le : (w₂ n x) ^ (q (L.φ n) - p) ≤ C_Φ * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) := by
                have ha : (w₂ n x) ^ (q (L.φ n) - p) ≤ Φ₂ n x := by
                  change scaledBoundary p (q (L.φ n)) (μ n) (w₂ n x) = Φ₂ n x at hb₂; rw [← hb₂]; unfold scaledBoundary
                  exact le_add_of_nonneg_left (mul_nonneg (hμ_pos n).le (Real.rpow_nonneg (hw₂_nn n x) _))
                exact ha.trans ((hdec x).2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
              have hsum := add_le_add (hsq_le _ (hw₁_nn n x) h1_le) (hsq_le _ (hw₂_nn n x) h2_le)
              calc ((w₁ n x) ^ (2 : ℕ) + (w₂ n x) ^ (2 : ℕ)) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-1 : ℝ)
                  ≤ (2 * C_Φ ^ (2 / (r - p)) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-((N : ℝ) - 1) / 2)) *
                    (1 + ‖x‖ ^ (2 : ℕ)) ^ (-1 : ℝ) := by
                      refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                _ = 2 * C_Φ ^ (2 / (r - p)) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-((N : ℝ) + 1) / 2) := by
                      rw [mul_assoc, ← Real.rpow_add (by positivity)]; congr 2; ring
            calc (2 * ξ ^ (p + 2 - 2) / ((q (L.φ n) - p) * ξ ^ (q (L.φ n) - 2) - (p - 2) * μ n)) * |h_n n x|
                ≤ (2 * ξ ^ (p + 2 - 2) / ((q (L.φ n) - p) * ξ ^ (q (L.φ n) - 2) - (p - 2) * μ n)) *
                  (ε * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) +
                    C_h0 * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-1 : ℝ)) :=
                      mul_le_mul_of_nonneg_left htri hW_pos.le
              _ = ε * ((2 * ξ ^ (p + 2 - 2) / ((q (L.φ n) - p) * ξ ^ (q (L.φ n) - 2) - (p - 2) * μ n)) *
                    (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2)) +
                  C_h0 * ((2 * ξ ^ (p + 2 - 2) / ((q (L.φ n) - p) * ξ ^ (q (L.φ n) - 2) - (p - 2) * μ n)) *
                    (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2)) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-1 : ℝ) := by ring
              _ ≤ ε * (C_split * ((w₁ n x) ^ (2 : ℕ) + (w₂ n x) ^ (2 : ℕ))) +
                  C_h0 * (C_split * ((w₁ n x) ^ (2 : ℕ) + (w₂ n x) ^ (2 : ℕ))) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-1 : ℝ) := by
                    refine add_le_add (mul_le_mul_of_nonneg_left hW_times_wt hε.le)
                      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW_times_wt hC_h0) (by positivity))
              _ = C_split * ε * ((w₁ n x) ^ (2 : ℕ) + (w₂ n x) ^ (2 : ℕ)) +
                  C_split * C_h0 * (((w₁ n x) ^ (2 : ℕ) + (w₂ n x) ^ (2 : ℕ)) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-1 : ℝ)) := by ring
              _ ≤ C_split * ε * ((w₁ n x) ^ (2 : ℕ) + (w₂ n x) ^ (2 : ℕ)) +
                  C_split * C_h0 * (2 * C_Φ ^ (2 / (r - p)) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-((N : ℝ) + 1) / 2)) := by gcongr
              _ = C_split * ε * ((w₁ n x) ^ (2 : ℕ) + (w₂ n x) ^ (2 : ℕ)) +
                  C_B * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-((N : ℝ) + 1) / 2) := by dsimp only [C_B]; ring
          · obtain ⟨hz₁, hz₂⟩ := (aligned_equations hN hα0 hp D (L.φ n)).2.1 x hge
            change w₁ n x = 0 at hz₁; change w₂ n x = 0 at hz₂; rw [hz₁, hz₂]; simp; positivity
        -- Integrate hpt_bd and divide by ∫ (w₂ n)^2 > 0!
        have hint_lhs : Integrable (fun x : Euc N => |((w₁ n x) ^ (2 : ℕ) - (w₂ n x) ^ (2 : ℕ)) / L.s n|) volume :=
          (((hw₁_sq_int n).sub (hw₂_sq_int n)).div_const (L.s n)).norm
        have hint_rhs : Integrable (fun x : Euc N => C_split * ε * ((w₁ n x) ^ (2 : ℕ) + (w₂ n x) ^ (2 : ℕ)) +
            C_B * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-((N : ℝ) + 1) / 2)) volume :=
          (((hw₁_sq_int n).add (hw₂_sq_int n)).const_mul _).add (hdom_B.const_mul _)
        have hmono : (∫ x : Euc N, |((w₁ n x) ^ (2 : ℕ) - (w₂ n x) ^ (2 : ℕ)) / L.s n|) ≤
            ∫ x : Euc N, (C_split * ε * ((w₁ n x) ^ (2 : ℕ) + (w₂ n x) ^ (2 : ℕ)) +
              C_B * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-((N : ℝ) + 1) / 2)) := by
          refine integral_mono_ae hint_lhs hint_rhs ?_
          let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
          filter_upwards [(volume : Measure (Euc N)).ae_ne (0 : Euc N)] with x hx
          exact hpt_bd x hx
        have hI1_eq : (∫ x : Euc N, (w₁ n x) ^ (2 : ℕ)) = (lam n) ^ N * (∫ x : Euc N, (w₂ n x) ^ (2 : ℕ)) := by
          have h1 := D.hmass_eq (L.φ n)
          rw [massL2_dilate_div (D.v₁ (L.φ n)) (hℓ₁_pos n) (hM₁_pos n) (hv₁_nn n),
            massL2_dilate_div (D.v₂ (L.φ n)) (mul_pos (hlam_pos n) (hℓ₁_pos n)) (hM₁_pos n) (hv₂_nn n),
            mul_pow] at h1
          have hc_pos : 0 < (ℓ₁ n) ^ N * (M₁ n) ^ (2 : ℕ) := mul_pos (pow_pos (hℓ₁_pos n) N) (sq_pos_of_pos (hM₁_pos n))
          exact mul_left_cancel₀ hc_pos.ne' (h1.trans (by dsimp only [w₂]; ring))
        rw [integral_add ((show Integrable (fun x => (w₁ n x)^2 + (w₂ n x)^2) volume from (hw₁_sq_int n).add (hw₂_sq_int n)).const_mul (C_split * ε)) (hdom_B.const_mul C_B),
          integral_const_mul, integral_const_mul, integral_add (hw₁_sq_int n) (hw₂_sq_int n), hI1_eq] at hmono
        have h1 : |((lam n) ^ N - 1) / L.s n| * (∫ x : Euc N, (w₂ n x) ^ (2 : ℕ)) ≤
            C_split * ε * ((lam n) ^ N + 1) * (∫ x : Euc N, (w₂ n x) ^ (2 : ℕ)) + M_B := by
          calc |((lam n) ^ N - 1) / L.s n| * (∫ x : Euc N, (w₂ n x) ^ (2 : ℕ))
              = |(((lam n) ^ N - 1) / L.s n) * (∫ x : Euc N, (w₂ n x) ^ (2 : ℕ))| := by
                rw [abs_mul, abs_of_pos hIw₂_pos]
            _ = |∫ x : Euc N, ((w₁ n x) ^ (2 : ℕ) - (w₂ n x) ^ (2 : ℕ)) / L.s n| := by rw [← hmass_w n]
            _ ≤ ∫ x : Euc N, |((w₁ n x) ^ (2 : ℕ) - (w₂ n x) ^ (2 : ℕ)) / L.s n| := abs_integral_le_integral_abs
            _ ≤ _ := by dsimp only [M_B]; linarith
        rw [← le_div_iff₀ hIw₂_pos, add_div, mul_div_cancel_right₀ _ hIw₂_pos.ne'] at h1
        exact h1
      have hLhs_lim : Tendsto (fun n => |((lam n) ^ N - 1) / L.s n|) atTop (𝓝 (|2 * (N : ℝ) / m * L.γ|)) :=
        L.h_lamN.abs
      have hRhs_lim : Tendsto (fun n => C_split * ε * ((lam n) ^ N + 1) + M_B / (∫ x : Euc N, (w₂ n x) ^ (2 : ℕ)))
          atTop (𝓝 (2 * C_split * ε)) := by
        have h1 : Tendsto (fun n => C_split * ε * ((lam n) ^ N + 1)) atTop (𝓝 (2 * C_split * ε)) := by
          have h := ((hlam_sub.pow N).add (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (C_split * ε)
          rw [one_pow] at h; convert h using 2; ring
        have h2 : Tendsto (fun n => M_B / (∫ x : Euc N, (w₂ n x) ^ (2 : ℕ))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hI_w₂_top
        simpa using h1.add h2
      exact le_of_tendsto_of_tendsto hLhs_lim hRhs_lim hbound_ev
    have habs0 : |2 * (N : ℝ) / m * L.γ| = 0 := by
      refine le_antisymm ?_ (abs_nonneg _)
      by_contra hpos
      push Not at hpos
      have := hγ_le_eps (|2 * (N : ℝ) / m * L.γ| / (4 * C_split)) (by positivity)
      have hsimp : 2 * C_split * (|2 * (N : ℝ) / m * L.γ| / (4 * C_split)) = |2 * (N : ℝ) / m * L.γ| / 2 := by
        field_simp [hC_split.ne']; ring
      linarith
    have hcoeff_ne : 2 * (N : ℝ) / m ≠ 0 := div_ne_zero (by positivity) hm_pos.ne'
    exact L.hγ_ne ((mul_eq_zero.mp (abs_eq_zero.mp habs0)).resolve_left hcoeff_ne)
  · -- ========================================================================
    -- REGIME 3: r > 4  (2(N + α)/N < p)
    -- ========================================================================
    have h4 := Conjectures.Tfc.Tf022Part04 N α p hN hα0 hαn hp hp_gt q u₂ hq_anti hqr hq_lim hu₂
    dsimp only at h4
    obtain ⟨z₂', v₂', R₂', hv₂', U₀, hU₀_spec, hU₀_zero, hU_strong, _, hA_pos, _, _⟩ := h4
    have huniq₂ : ∀ j, D.z₂ j = z₂' j ∧ D.R₂ j = R₂' j ∧ D.v₂ j =ᵐ[volume] v₂' j := fun j =>
      centered_ball_unique hN (D.hW₂ j).1 (D.hW₂ j).2.2.2.1 (D.hW₂ j).2.2.2.2.1 (D.hW₂ j).2.2.2.2.2.1
        (hv₂' j).1 (hv₂' j).2.2.2.1 (hv₂' j).2.2.2.2.1 (hv₂' j).2.2.2.2.2
    let U₁ : ℕ → Euc N → ℝ := fun n x => D.v₁ (L.φ n) (D.R₁ (L.φ n) • x)
    let U₂ : ℕ → Euc N → ℝ := fun n x => D.v₂ (L.φ n) (D.R₂ (L.φ n) • x)
    let A : ℝ := ∫ x : Euc N, (U₀ x) ^ (2 : ℕ)
    have hU₁_nn : ∀ n x, 0 ≤ U₁ n x := fun n x => hv₁_nn n _
    have hU₂_nn : ∀ n x, 0 ≤ U₂ n x := fun n x => hv₂_nn n _
    have hU₁_sq_int : ∀ n, Integrable (fun x : Euc N => (U₁ n x) ^ (2 : ℕ)) volume := fun n => by
      have hdil := TfcTf000.memLp_dilate (D.hW₁ (L.φ n)).2.2.2.2.2.2.1.isSolution.1.1
        (inv_pos.mpr (D.hW₁ (L.φ n)).2.2.2.1)
      have hsq := hdil.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
      refine hsq.congr (Eventually.of_forall fun x => ?_)
      simp only [Real.norm_eq_abs, TfcTf000.dilate, inv_inv, abs_of_nonneg (hv₁_nn n _), U₁]
    have hU₂_sq_int : ∀ n, Integrable (fun x : Euc N => (U₂ n x) ^ (2 : ℕ)) volume := fun n => by
      have hdil := TfcTf000.memLp_dilate (D.hW₂ (L.φ n)).2.2.2.2.2.2.1.isSolution.1.1
        (inv_pos.mpr (D.hW₂ (L.φ n)).2.2.2.1)
      have hsq := hdil.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
      refine hsq.congr (Eventually.of_forall fun x => ?_)
      simp only [Real.norm_eq_abs, TfcTf000.dilate, inv_inv, abs_of_nonneg (hv₂_nn n _), U₂]
    -- Outer mass identity: ∫ ((U₁ n)^2 - (U₂ n)^2) / s n = ((lam n^N - 1) / s n) * ∫ (U₂ n)^2
    have hmass_U : ∀ n,
        (∫ x : Euc N, ((U₁ n x) ^ (2 : ℕ) - (U₂ n x) ^ (2 : ℕ)) / L.s n) =
        (((lam n) ^ N - 1) / L.s n) * (∫ x : Euc N, (U₂ n x) ^ (2 : ℕ)) := by
      intro n
      have h1 := D.hmass_eq (L.φ n)
      have hR₁_pos : 0 < D.R₁ (L.φ n) := (D.hW₁ (L.φ n)).2.2.2.1
      have hR₂_pos : 0 < D.R₂ (L.φ n) := (D.hW₂ (L.φ n)).2.2.2.1
      rw [massL2_dilate_div (D.v₁ (L.φ n)) hR₁_pos zero_lt_one (hv₁_nn n),
        massL2_dilate_div (D.v₂ (L.φ n)) hR₂_pos zero_lt_one (hv₂_nn n)] at h1
      simp only [one_pow, mul_one, div_one] at h1
      have hR₂_eq : D.R₂ (L.φ n) = lam n * D.R₁ (L.φ n) := (div_mul_cancel₀ _ hR₁_pos.ne').symm
      rw [hR₂_eq, mul_pow] at h1
      have heq_int : (∫ x : Euc N, (U₁ n x) ^ (2 : ℕ)) = (lam n) ^ N * (∫ x : Euc N, (U₂ n x) ^ (2 : ℕ)) := by
        exact mul_left_cancel₀ (pow_pos hR₁_pos N).ne' (h1.trans (by dsimp only [U₂]; rw [hR₂_eq]; ring))
      rw [integral_div, integral_sub (hU₁_sq_int n) (hU₂_sq_int n), heq_int]; ring
    -- Limit ∫ (U₂ n)^2 → A > 0 from hU_strong
    have hI_U₂ : Tendsto (fun n => ∫ x : Euc N, (U₂ n x) ^ (2 : ℕ)) atTop (𝓝 A) := by
      have heq_U₂ : ∀ n, (fun x : Euc N => U₂ n x) =ᵐ[volume] (fun x : Euc N => v₂' (L.φ n) (R₂' (L.φ n) • x)) := by
        intro n
        have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure (Euc N)) (D.hW₂ (L.φ n)).2.2.2.1.ne'
        filter_upwards [hqmp.ae (huniq₂ (L.φ n)).2.2] with x hx
        dsimp only [U₂]; rw [(huniq₂ (L.φ n)).2.1] at hx ⊢; exact hx
      have hdiff_lp : Tendsto (fun n => (eLpNorm (fun x : Euc N => U₂ n x - U₀ x) 2 volume).toReal) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => eLpNorm (fun x : Euc N => v₂' (L.φ n) (R₂' (L.φ n) • x) - U₀ x)
            (ENNReal.ofReal 2) volume) atTop (𝓝 0) := hU_strong.comp L.hφ.tendsto_atTop
        have h2 : Tendsto (fun n => (eLpNorm (fun x : Euc N => v₂' (L.φ n) (R₂' (L.φ n) • x) - U₀ x) 2 volume).toReal)
            atTop (𝓝 0) := by
          have := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
          simpa [Function.comp_def, ENNReal.ofReal_ofNat] using this
        refine h2.congr fun n => ?_
        congr 1; refine eLpNorm_congr_ae ?_; filter_upwards [heq_U₂ n] with x hx; exact congrArg (fun t => t - U₀ x) hx.symm
      have hU₀_sq_int : Integrable (fun x : Euc N => (U₀ x) ^ (2 : ℕ)) volume :=
        Integrable.of_integral_ne_zero hA_pos.ne'
      have hU₀_nn_ae : ∀ᵐ x : Euc N ∂volume, 0 ≤ U₀ x := by
        let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
        filter_upwards [(volume : Measure (Euc N)).ae_ne (0 : Euc N)] with x hx
        rcases lt_or_ge ‖x‖ 1 with hlt1 | hge1
        · have h1 := (hU₀_spec x (norm_pos_iff.mpr hx) hlt1 (U₀ x)).mpr rfl
          have hL_pos : 0 < (r * (p - 2) / (2 * (r - p))) ^ (1 / (r - 2)) :=
            Real.rpow_pos_of_pos (div_pos (mul_pos (by linarith) (by linarith)) (mul_pos two_pos (by linarith))) _
          exact hL_pos.le.trans h1.1
        · rw [hU₀_zero x hge1]
      have hU₀_meas : AEStronglyMeasurable U₀ volume := by
        have hsqrt : AEStronglyMeasurable (fun x : Euc N => Real.sqrt ((U₀ x) ^ (2 : ℕ))) volume :=
          Real.continuous_sqrt.comp_aestronglyMeasurable hU₀_sq_int.aestronglyMeasurable
        exact hsqrt.congr (hU₀_nn_ae.mono fun x hx => Real.sqrt_sq hx)
      have hU₀_mem : MemLp U₀ 2 volume := by
        rw [memLp_two_iff_integrable_sq_norm hU₀_meas]
        simpa only [Real.norm_eq_abs, sq_abs] using hU₀_sq_int
      have hU₂_mem : ∀ n, MemLp (U₂ n) 2 volume := fun n => by
        have := TfcTf000.memLp_dilate (D.hW₂ (L.φ n)).2.2.2.2.2.2.1.isSolution.1.1 (inv_pos.mpr (D.hW₂ (L.φ n)).2.2.2.1)
        unfold TfcTf000.dilate at this; simp only [inv_inv] at this; exact this
      have hnorm_U₂ : ∀ n, (eLpNorm (U₂ n) 2 volume).toReal ^ (2 : ℕ) = ∫ x : Euc N, (U₂ n x) ^ (2 : ℕ) := fun n => by
        have h := (hU₂_mem n).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
        simp only [ENNReal.toReal_ofNat] at h
        rw [h, ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun x => by positivity) _),
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun x => by positivity)]
        norm_num


      have hnorm_U₀ : (eLpNorm U₀ 2 volume).toReal ^ (2 : ℕ) = A := by
        have h := hU₀_mem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
        simp only [ENNReal.toReal_ofNat] at h
        rw [h, ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun x => by positivity) _),
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun x => by positivity)]
        norm_num [A]


      have hnorm_tend : Tendsto (fun n => (eLpNorm (U₂ n) 2 volume).toReal) atTop (𝓝 (eLpNorm U₀ 2 volume).toReal) := by
        have htri : ∀ n, |(eLpNorm (U₂ n) 2 volume).toReal - (eLpNorm U₀ 2 volume).toReal| ≤
            (eLpNorm (fun x => U₂ n x - U₀ x) 2 volume).toReal := by
          intro n
          have hmem_d : MemLp (fun x => U₂ n x - U₀ x) 2 volume := (hU₂_mem n).sub hU₀_mem
          have h1 : eLpNorm (U₂ n) 2 volume ≤ eLpNorm (fun x => U₂ n x - U₀ x) 2 volume + eLpNorm U₀ 2 volume := by
            have heq : U₂ n = (fun x => U₂ n x - U₀ x) + U₀ := by funext x; simp
            conv_lhs => rw [heq]
            exact eLpNorm_add_le (by norm_num)
          have h2 : eLpNorm U₀ 2 volume ≤ eLpNorm (fun x => U₂ n x - U₀ x) 2 volume + eLpNorm (U₂ n) 2 volume := by
            have heq : U₀ = -(fun x => U₂ n x - U₀ x) + U₂ n := by funext x; simp
            conv_lhs => rw [heq]
            have hle := eLpNorm_add_le (f := -(fun x => U₂ n x - U₀ x)) (g := U₂ n) (μ := volume) (by norm_num : (1 : ENNReal) ≤ 2)
            simpa only [eLpNorm_neg] using hle
          have h1' := (ENNReal.toReal_le_toReal (hU₂_mem n).eLpNorm_lt_top.ne (ENNReal.add_ne_top.mpr ⟨hmem_d.eLpNorm_lt_top.ne, hU₀_mem.eLpNorm_lt_top.ne⟩)).mpr h1
          have h2' := (ENNReal.toReal_le_toReal hU₀_mem.eLpNorm_lt_top.ne (ENNReal.add_ne_top.mpr ⟨hmem_d.eLpNorm_lt_top.ne, (hU₂_mem n).eLpNorm_lt_top.ne⟩)).mpr h2
          rw [ENNReal.toReal_add hmem_d.eLpNorm_lt_top.ne hU₀_mem.eLpNorm_lt_top.ne] at h1'
          rw [ENNReal.toReal_add hmem_d.eLpNorm_lt_top.ne (hU₂_mem n).eLpNorm_lt_top.ne] at h2'
          rw [abs_le]; constructor <;> linarith
        have habs : Tendsto (fun n => |(eLpNorm (U₂ n) 2 volume).toReal - (eLpNorm U₀ 2 volume).toReal|) atTop (𝓝 0) :=
          squeeze_zero (fun _ => abs_nonneg _) htri hdiff_lp
        exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
      simpa [hnorm_U₂, hnorm_U₀] using hnorm_tend.pow 2
    -- Scaling factor K_n := (M₁ n)^(q - p) * (ρ n)^(-m) → CR^(-m)
    let K_scale : ℕ → ℝ := fun n => (M₁ n) ^ (q (L.φ n) - p) * (ρ n) ^ (-m)
    let CR := a₀ * (TF022B.edgeValue p r) ^ (-1 / m)
    have hCR_pos : 0 < CR := mul_pos ha₀_pos (Real.rpow_pos_of_pos (TF022B.edgeValue_pos hp hpr) _)
    have hK_lim : Tendsto K_scale atTop (𝓝 (CR ^ (-m))) := by
      have h1 : Tendsto (fun n => (D.R₁ (L.φ n) * (M₁ n) ^ (p / ((N : ℝ) + α))) ^ (-m)) atTop (𝓝 (CR ^ (-m))) :=
        (Real.continuousAt_rpow_const CR (-m) (Or.inl hCR_pos.ne')).tendsto.comp (D.hR₁_lim.comp L.hφ.tendsto_atTop)
      have h2 : Tendsto (fun n => (M₁ n) ^ (((N : ℝ) / α) * (q (L.φ n) - r))) atTop (𝓝 1) := by
        have hlog := (D.hlog₁.comp L.hφ.tendsto_atTop).const_mul ((N : ℝ) / α)
        rw [mul_zero] at hlog
        have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog
        rw [Real.exp_zero] at hexp
        refine hexp.congr' (Eventually.of_forall fun n => ?_)
        simp only [Function.comp_def]
        rw [Real.rpow_def_of_pos (hM₁_pos n)]; congr 1; ring
      have hprod := h1.mul h2
      rw [mul_one] at hprod
      refine hprod.congr' (Eventually.of_forall fun n => ?_)
      have hR₁_pos : 0 < D.R₁ (L.φ n) := (D.hW₁ (L.φ n)).2.2.2.1
      dsimp only [K_scale, ρ, ℓ₁]
      rw [Real.div_rpow hR₁_pos.le (Real.rpow_pos_of_pos (hM₁_pos n) _).le,
        Real.mul_rpow hR₁_pos.le (Real.rpow_pos_of_pos (hM₁_pos n) _).le,
        ← Real.rpow_mul (hM₁_pos n).le, ← Real.rpow_mul (hM₁_pos n).le,
        div_eq_mul_inv ((D.R₁ (L.φ n)) ^ (-m)), ← Real.rpow_neg (hM₁_pos n).le]
      rw [mul_assoc, ← Real.rpow_add (hM₁_pos n), mul_left_comm ((M₁ n) ^ (q (L.φ n) - p)), ← Real.rpow_add (hM₁_pos n)]
      congr 2

      dsimp only [m, r]
      field_simp [hα0.ne', hNa_pos.ne']; ring
    -- Dominated convergence on Metric.ball 0 1 for ∫ ((U₁ n)^2 - (U₂ n)^2) / L.s n → 0
    let s_out : ℝ := 2 * ((N : ℝ) + α) / p
    have hs_out_ltN : s_out < (N : ℝ) := by
      dsimp only [s_out]; rw [div_lt_iff₀ (by linarith : (0 : ℝ) < p)]
      have := (div_lt_iff₀ hNpos).mp hp_gt; linarith
    have hint_ball_m : IntegrableOn (fun x : Euc N => ‖x‖ ^ (-m)) (Metric.ball (0 : Euc N) 1) volume := by
      apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := m)
      · simpa [Euc, m] using sub_lt_self (N : ℝ) hα0
      · filter_upwards with x; rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
      · exact (continuous_norm.measurable.pow_const _).aestronglyMeasurable
      · simpa [Euc] using hN
    have hint_ball_out : IntegrableOn (fun x : Euc N => ‖x‖ ^ (-s_out)) (Metric.ball (0 : Euc N) 1) volume := by
      apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := s_out)
      · simpa [Euc] using hs_out_ltN
      · filter_upwards with x; rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
      · exact (continuous_norm.measurable.pow_const _).aestronglyMeasurable
      · simpa [Euc] using hN
    let K_max : ℝ := CR ^ (-m) + 1
    let L_val : ℝ := TfcTf000.BoundaryScalar.jumpValue p r
    have hL_pos : 0 < L_val := T24.jump_pos hp hpr
    let C_h_max : ℝ := 1 + 2 * |L.γ| * (max 1 (a₀ ^ (2 : ℕ))) ^ (m / 2)
    let C_U_base : ℝ := max (K_max * C_dec) 1
    have hC_U_base : 1 ≤ C_U_base := le_max_right _ _
    let C_η : ℝ := max ((min (L_val / 2) 1) ^ (p + 2 - (r + 1))) (C_U_base ^ (max (p + 2 - r) 0 / (r - p)))
    let C_dom : ℝ := (2 * (r + 1) / ((r - 2) * (r - p))) * C_η * K_max * C_h_max
    have hjump_lim : Tendsto (fun n => TfcTf000.BoundaryScalar.jumpValue p (q (L.φ n))) atTop (𝓝 L_val) :=
      T24.tendsto_jump hp hpr hq_sub
    have hh_n_bd : ∀ᶠ n in atTop, ∀ x : Euc N,
        (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |h_n n x| ≤ C_h_max := by
      filter_upwards [L.h_unif 1 zero_lt_one] with n hn x
      have h1 := hn x
      let C₀ : ℝ := max 1 (a₀ ^ (2 : ℕ))
      have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hbr_le : 1 + ‖x‖ ^ (2 : ℕ) ≤ C₀ * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
        rw [mul_add, mul_one]
        have h3 : ‖x‖ ^ (2 : ℕ) ≤ C₀ * (‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
          rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos ha₀_pos), mul_comm C₀]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
        linarith [le_max_left (1 : ℝ) (a₀ ^ (2 : ℕ))]
      have hh_lim_wt : (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * |h_lim x| ≤ 2 * |L.γ| * C₀ ^ (m / 2) := by
        dsimp only [h_lim]
        have hbr_pos : 0 < 1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ) := by positivity
        have hpow_ge : (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2) ≤ (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [div_nonneg (sq_nonneg ‖x‖) (sq_nonneg a₀)]) (by linarith)
        rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.rpow_pos_of_pos hbr_pos _)]
        have hdiv_le : 2 * |L.γ| / (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1) ≤
            2 * |L.γ| / (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hbr_pos _) hpow_ge
        calc (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) * (2 * |L.γ| / (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1))
            ≤ (C₀ * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ))) ^ (m / 2) *
              (2 * |L.γ| / (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2)) :=
                mul_le_mul (Real.rpow_le_rpow (by positivity) hbr_le (by positivity)) hdiv_le (by positivity) (by positivity)
          _ = 2 * |L.γ| * C₀ ^ (m / 2) := by
              rw [Real.mul_rpow hC₀.le (by positivity)]
              field_simp [(Real.rpow_pos_of_pos hbr_pos (m / 2)).ne']
      have htri : |h_n n x| ≤ |h_n n x - h_lim x| + |h_lim x| := by
        have := abs_add_le (h_n n x - h_lim x) (h_lim x); simpa using this
      have hmul := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2))
      dsimp only [C_h_max]; linarith
    let C_x : Euc N → ℝ := fun x => (2 * (r + 1) / ((r - 2) * (r - p))) * C_η * K_max * (‖x‖ ^ (-m) + ‖x‖ ^ (-s_out))
    have hKmax : 0 < K_max := by dsimp [K_max]; positivity
    have hη_nn : 0 ≤ C_η := le_trans (Real.rpow_nonneg (le_trans zero_le_one hC_U_base) _) (le_max_right _ _)
    have hsq_all : ∀ᶠ n in atTop, ∀ x : Euc N, 0 < ‖x‖ → ‖x‖ < 1 →
        |((U₁ n x) ^ (2 : ℕ) - (U₂ n x) ^ (2 : ℕ)) / L.s n| ≤
          C_x x * (‖ρ n • x‖ ^ m * |h_n n (ρ n • x)|) := by
      filter_upwards [hdec_sub,
        hK_lim.eventually (Iio_mem_nhds (lt_add_one (CR ^ (-m)))),
        hjump_lim.eventually (Ioi_mem_nhds (half_lt_self hL_pos)),
        hq_sub.eventually (Iio_mem_nhds (lt_add_one r))] with n hdec hK_lt hJ_gt hq_lt x hx0 hx1
      have hMpos := hM₁_pos n
      have hu1 := hU₁_nn n x
      have hu2 := hU₂_nn n x
      have hq_pos := hp.trans (hpr.trans (hqr (L.φ n)))
      have hpq : p < q (L.φ n) := hpr.trans (hqr (L.φ n))
      have hR₁_pos : 0 < D.R₁ (L.φ n) := (D.hW₁ (L.φ n)).2.2.2.1
      have hR₂_pos : 0 < D.R₂ (L.φ n) := (D.hW₂ (L.φ n)).2.2.2.1
      have hρ_pos : 0 < ρ n := div_pos hR₁_pos (hℓ₁_pos n)
      have h1_pos : 0 < ‖D.R₁ (L.φ n) • x‖ := by rw [norm_smul, Real.norm_of_nonneg hR₁_pos.le]; exact mul_pos hR₁_pos hx0
      have h1_lt : ‖D.R₁ (L.φ n) • x‖ < D.R₁ (L.φ n) := by
        rw [norm_smul, Real.norm_of_nonneg hR₁_pos.le]; exact mul_lt_of_lt_one_right hR₁_pos hx1
      have h2_pos : 0 < ‖D.R₂ (L.φ n) • x‖ := by rw [norm_smul, Real.norm_of_nonneg hR₂_pos.le]; exact mul_pos hR₂_pos hx0
      have h2_lt : ‖D.R₂ (L.φ n) • x‖ < D.R₂ (L.φ n) := by
        rw [norm_smul, Real.norm_of_nonneg hR₂_pos.le]; exact mul_lt_of_lt_one_right hR₂_pos hx1
      have hfl₁ : scaledJump p (q (L.φ n)) 1 ≤ U₁ n x := by
        simpa [scaledJump, TfcTf000.BoundaryScalar.jumpValue] using (D.hW₁ (L.φ n)).2.2.2.2.2.2.2.2.2 _ h1_lt
      have hfl₂ : scaledJump p (q (L.φ n)) 1 ≤ U₂ n x := by
        simpa [scaledJump, TfcTf000.BoundaryScalar.jumpValue] using (D.hW₂ (L.φ n)).2.2.2.2.2.2.2.2.2 _ h2_lt
      have hrow₁ := T24.row hp (D.hW₁ (L.φ n)) (D.R₁ (L.φ n) • x) h1_pos h1_lt
      have hrow₂ := T24.row hp (D.hW₂ (L.φ n)) (D.R₂ (L.φ n) • x) h2_pos h2_lt
      obtain ⟨η, hη_mem, hW_pos, hmvt, hW_le⟩ := upper_branch_cauchy_mvt hp hpq zero_lt_one two_pos hfl₁ hfl₂
      have hP₁_eq : TfcTf000.potential ⟨N, α, p, q (L.φ n)⟩ (D.v₁ (L.φ n)) (D.R₁ (L.φ n) • x) =
          (M₁ n) ^ (q (L.φ n) - p) * Φ₁ n (ρ n • x) := by
        have hsc := CriticalScale.peak_scale_field ⟨N, α, p, q (L.φ n)⟩ (D.v₁ (L.φ n)) (hM₁_pos n) hα0 (ρ n • x)
        have hsm : ℓ₁ n • (ρ n • x) = D.R₁ (L.φ n) • x := by rw [smul_smul]; congr 1; dsimp only [ρ]; exact mul_div_cancel₀ _ (hℓ₁_pos n).ne'
        rw [hsm] at hsc; change _ = (M₁ n) ^ (q (L.φ n) - p) * TfcTf000.potential ⟨N, α, p, q (L.φ n)⟩ (w₁ n) (ρ n • x)
        rw [hsc, ← mul_assoc, ← Real.rpow_add (hM₁_pos n), show q (L.φ n) - p + (p - q (L.φ n)) = 0 by ring, Real.rpow_zero, one_mul]
      have hP₂_eq : TfcTf000.potential ⟨N, α, p, q (L.φ n)⟩ (D.v₂ (L.φ n)) (D.R₂ (L.φ n) • x) =
          (M₁ n) ^ (q (L.φ n) - p) * Φ₂ n (ρ n • x) := by
        have hsc := CriticalScale.scaled_potential ⟨N, α, p, q (L.φ n)⟩ (D.v₂ (L.φ n)) (hM₁_pos n)
          (mul_pos (hlam_pos n) (hℓ₁_pos n)) (ρ n • x)
        have hsm : (lam n * ℓ₁ n) • (ρ n • x) = D.R₂ (L.φ n) • x := by
          rw [smul_smul]; congr 1; dsimp only [lam, ρ]; field_simp [hR₁_pos.ne', (hℓ₁_pos n).ne']
        rw [hsm] at hsc
        have hℓ_pow : (ℓ₁ n) ^ (-α) = (M₁ n) ^ (2 * p - q (L.φ n)) := by
          dsimp only [ℓ₁]; rw [← Real.rpow_mul (hM₁_pos n).le]; congr 1; field_simp [hα0.ne']; ring
        dsimp only [Φ₂]; change _ = (M₁ n) ^ (q (L.φ n) - p) * ((lam n) ^ α * _)
        rw [hsc, Real.mul_rpow (hlam_pos n).le (hℓ₁_pos n).le, hℓ_pow]
        have hlam_c : (lam n) ^ α * (lam n) ^ (-α) = 1 := by rw [← Real.rpow_add (hlam_pos n), add_neg_cancel, Real.rpow_zero]
        have hM_c : (M₁ n) ^ (q (L.φ n) - p) * ((M₁ n) ^ (-p) * (M₁ n) ^ (2 * p - q (L.φ n))) = 1 := by
          rw [← Real.rpow_add (hM₁_pos n), ← Real.rpow_add (hM₁_pos n),
            show q (L.φ n) - p + (-p + (2 * p - q (L.φ n))) = 0 by ring, Real.rpow_zero]
        calc _ = 1 * 1 * TfcTf000.potential ⟨N, α, p, q (L.φ n)⟩ (D.v₂ (L.φ n)) (D.R₂ (L.φ n) • x) := by ring
          _ = _ := by
            conv_lhs => lhs; lhs; rw [← hlam_c]
            rw [← hM_c]; ring
      have hb_eq1 : scaledBoundary p (q (L.φ n)) 1 (U₁ n x) = (M₁ n) ^ (q (L.φ n) - p) * Φ₁ n (ρ n • x) := by
        simpa [scaledBoundary, TfcTf000.BoundaryScalar.boundaryNonlinearity, U₁, hP₁_eq] using hrow₁.symm
      have hb_eq2 : scaledBoundary p (q (L.φ n)) 1 (U₂ n x) = (M₁ n) ^ (q (L.φ n) - p) * Φ₂ n (ρ n • x) := by
        simpa [scaledBoundary, TfcTf000.BoundaryScalar.boundaryNonlinearity, U₂, hP₂_eq] using hrow₂.symm
      have hdiff : ((U₁ n x) ^ (2 : ℕ) - (U₂ n x) ^ (2 : ℕ)) / L.s n =
          (2 * η ^ (p + 2 - 2) / ((q (L.φ n) - p) * η ^ (q (L.φ n) - 2) - (p - 2) * 1)) *
          ((M₁ n) ^ (q (L.φ n) - p) * h_n n (ρ n • x)) := by
        rw [← Real.rpow_two (U₁ n x), ← Real.rpow_two (U₂ n x), hmvt, hb_eq1, hb_eq2, ← mul_sub]
        dsimp only [h_n]; ring
      rw [hdiff, abs_mul, abs_of_pos hW_pos, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hM₁_pos n) _)]
      have hM_h_eq : (M₁ n) ^ (q (L.φ n) - p) * |h_n n (ρ n • x)| =
          K_scale n * ‖x‖ ^ (-m) * (‖ρ n • x‖ ^ m * |h_n n (ρ n • x)|) := by
        rw [norm_smul, Real.norm_of_nonneg hρ_pos.le, Real.mul_rpow hρ_pos.le hx0.le]
        have h1 : (ρ n) ^ (-m) * (ρ n) ^ m = 1 := by rw [← Real.rpow_add hρ_pos, neg_add_cancel, Real.rpow_zero]
        have h2 : ‖x‖ ^ (-m) * ‖x‖ ^ m = 1 := by rw [← Real.rpow_add hx0, neg_add_cancel, Real.rpow_zero]
        dsimp only [K_scale]
        calc _ = (M₁ n) ^ (q (L.φ n) - p) * (((ρ n) ^ (-m) * (ρ n) ^ m) * (‖x‖ ^ (-m) * ‖x‖ ^ m)) * |h_n n (ρ n • x)| := by
              rw [h1, h2, mul_one, mul_one]
          _ = _ := by ring
      rw [hM_h_eq]
      have hwt_inv : (1 + ‖ρ n • x‖ ^ (2 : ℕ)) ^ (-m / 2) ≤ (ρ n) ^ (-m) * ‖x‖ ^ (-m) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (by rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]; exact mul_pos hρ_pos hx0))
          (by linarith : ‖ρ n • x‖ ^ (2 : ℕ) ≤ 1 + ‖ρ n • x‖ ^ (2 : ℕ)) (by linarith : -m / 2 ≤ 0)
        refine h1.trans_eq ?_
        rw [norm_smul, Real.norm_of_nonneg hρ_pos.le, ← Real.rpow_natCast (ρ n * ‖x‖) 2,
          ← Real.rpow_mul (mul_pos hρ_pos hx0).le, Nat.cast_ofNat, show (2 : ℝ) * (-m / 2) = -m by ring,
          Real.mul_rpow hρ_pos.le hx0.le]
      have hcoeff_W : 2 * q (L.φ n) / ((q (L.φ n) - 2) * (q (L.φ n) - p)) ≤ 2 * (r + 1) / ((r - 2) * (r - p)) :=
        div_le_div₀ (by positivity) (by linarith) (mul_pos (by linarith) (by linarith))
          (mul_le_mul (by linarith [hqr (L.φ n)]) (by linarith [hqr (L.φ n)]) (by linarith) (by linarith))
      have hη_pos : 0 < η := (scaledJump_pos hp hpq zero_lt_one).trans_le ((le_min hfl₁ hfl₂).trans hη_mem.1)
      have hη_lb : L_val / 2 ≤ η := hJ_gt.le.trans (by
        have h1 : TfcTf000.BoundaryScalar.jumpValue p (q (L.φ n)) = scaledJump p (q (L.φ n)) 1 := by
          simp [scaledJump, TfcTf000.BoundaryScalar.jumpValue]
        rw [h1]; exact (le_min hfl₁ hfl₂).trans hη_mem.1)
      have hη_ub : η ^ (q (L.φ n) - p) ≤ C_U_base * ‖x‖ ^ (-m) := by
        have h1 : (U₁ n x) ^ (q (L.φ n) - p) ≤ C_U_base * ‖x‖ ^ (-m) := by
          have ha : (U₁ n x) ^ (q (L.φ n) - p) ≤ (M₁ n) ^ (q (L.φ n) - p) * Φ₁ n (ρ n • x) := by
            rw [← hb_eq1]; unfold scaledBoundary; exact le_add_of_nonneg_left (by positivity)
          calc _ ≤ (M₁ n) ^ (q (L.φ n) - p) * (C_dec * ((ρ n) ^ (-m) * ‖x‖ ^ (-m))) :=
                ha.trans (mul_le_mul_of_nonneg_left ((hdec (ρ n • x)).2.2.1.trans
                  (mul_le_mul_of_nonneg_left hwt_inv hC_dec.le)) (by positivity))
            _ = K_scale n * C_dec * ‖x‖ ^ (-m) := by dsimp only [K_scale]; ring
            _ ≤ C_U_base * ‖x‖ ^ (-m) := mul_le_mul_of_nonneg_right
                ((mul_le_mul_of_nonneg_right hK_lt.le hC_dec.le).trans (le_max_left _ _)) (by positivity)
        have h2 : (U₂ n x) ^ (q (L.φ n) - p) ≤ C_U_base * ‖x‖ ^ (-m) := by
          have ha : (U₂ n x) ^ (q (L.φ n) - p) ≤ (M₁ n) ^ (q (L.φ n) - p) * Φ₂ n (ρ n • x) := by
            rw [← hb_eq2]; unfold scaledBoundary; exact le_add_of_nonneg_left (by positivity)
          calc _ ≤ (M₁ n) ^ (q (L.φ n) - p) * (C_dec * ((ρ n) ^ (-m) * ‖x‖ ^ (-m))) :=
                ha.trans (mul_le_mul_of_nonneg_left ((hdec (ρ n • x)).2.2.2.trans
                  (mul_le_mul_of_nonneg_left hwt_inv hC_dec.le)) (by positivity))
            _ = K_scale n * C_dec * ‖x‖ ^ (-m) := by dsimp only [K_scale]; ring
            _ ≤ C_U_base * ‖x‖ ^ (-m) := mul_le_mul_of_nonneg_right
                ((mul_le_mul_of_nonneg_right hK_lt.le hC_dec.le).trans (le_max_left _ _)) (by positivity)
        have hmax : (max (U₁ n x) (U₂ n x)) ^ (q (L.φ n) - p) ≤ C_U_base * ‖x‖ ^ (-m) := by
          rcases le_total (U₁ n x) (U₂ n x) with h | h
          · rw [max_eq_right h]; exact h2
          · rw [max_eq_left h]; exact h1
        exact (Real.rpow_le_rpow hη_pos.le hη_mem.2 (sub_pos.mpr hpq).le).trans hmax
      have hη_pow_mul : η ^ (p + 2 - q (L.φ n)) * ‖x‖ ^ (-m) ≤ C_η * (‖x‖ ^ (-m) + ‖x‖ ^ (-s_out)) := by
        rcases le_or_gt (p + 2 - q (L.φ n)) 0 with hneg | hpos
        · have h1 : η ^ (p + 2 - q (L.φ n)) ≤ (min (L_val / 2) 1) ^ (p + 2 - (r + 1)) := by
            have hmin_pos : 0 < min (L_val / 2) 1 := lt_min (half_pos hL_pos) zero_lt_one
            exact (Real.rpow_le_rpow_of_nonpos hmin_pos ((min_le_left _ _).trans hη_lb) hneg).trans
              (Real.rpow_le_rpow_of_exponent_ge hmin_pos (min_le_right _ _) (by linarith))
          calc _ ≤ C_η * ‖x‖ ^ (-m) := mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) (by positivity)
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
                (le_trans (by positivity) (le_max_left _ _))
        · have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hη_pos.le _) hη_ub (div_nonneg hpos.le (sub_pos.mpr hpq).le)
          rw [← Real.rpow_mul hη_pos.le, mul_div_cancel₀ _ (sub_pos.mpr hpq).ne',
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx0.le] at h1
          have hC_le : C_U_base ^ ((p + 2 - q (L.φ n)) / (q (L.φ n) - p)) ≤ C_η := by
            refine (Real.rpow_le_rpow_of_exponent_le hC_U_base ?_).trans (le_max_right _ _)
            exact div_le_div₀ (le_max_right _ _) ((by linarith [hqr (L.φ n)] : p + 2 - q (L.φ n) ≤ p + 2 - r).trans (le_max_left _ _))
              (sub_pos.mpr hpr) (by linarith [hqr (L.φ n)])
          have hexp_eq : -m * ((p + 2 - q (L.φ n)) / (q (L.φ n) - p)) + -m = -(2 * m / (q (L.φ n) - p)) := by
            have hne : q (L.φ n) - p ≠ 0 := (sub_pos.mpr hpq).ne'
            field_simp [hne]; ring
          have hexp_ge : -s_out ≤ -(2 * m / (q (L.φ n) - p)) := by
            have hs_eq : s_out = 2 * m / (r - p) := by
              have hrp : r - p = m * p / ((N : ℝ) + α) := by dsimp only [r, m]; field_simp [hNa_pos.ne']; ring
              rw [hrp]; dsimp only [s_out]; field_simp [hNa_pos.ne', hm_pos.ne', (by linarith : p ≠ 0)]
            rw [hs_eq]
            have := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * m) (sub_pos.mpr hpr) (show r - p ≤ q (L.φ n) - p from sub_le_sub_right (hqr _).le _)
            linarith
          calc _ ≤ (C_η * ‖x‖ ^ (-m * ((p + 2 - q (L.φ n)) / (q (L.φ n) - p)))) * ‖x‖ ^ (-m) :=
                mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right hC_le (by positivity))) (by positivity)
            _ = C_η * ‖x‖ ^ (-(2 * m / (q (L.φ n) - p))) := by rw [mul_assoc, ← Real.rpow_add hx0, hexp_eq]
            _ ≤ C_η * ‖x‖ ^ (-s_out) := mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le hexp_ge) (le_trans (by positivity) (le_max_left _ _))
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
                (le_trans (by positivity) (le_max_left _ _))
      calc _ ≤ ((2 * (r + 1) / ((r - 2) * (r - p))) * η ^ (p + 2 - q (L.φ n))) *
            (K_max * ‖x‖ ^ (-m) * (‖ρ n • x‖ ^ m * |h_n n (ρ n • x)|)) :=
            mul_le_mul (hW_le.trans (mul_le_mul_of_nonneg_right hcoeff_W (by positivity)))
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_lt.le (by positivity)) (by positivity))
              (by positivity) (by positivity)
        _ = (2 * (r + 1) / ((r - 2) * (r - p))) * K_max * (η ^ (p + 2 - q (L.φ n)) * ‖x‖ ^ (-m)) *
            (‖ρ n • x‖ ^ m * |h_n n (ρ n • x)|) := by ring
        _ ≤ (2 * (r + 1) / ((r - 2) * (r - p))) * K_max * (C_η * (‖x‖ ^ (-m) + ‖x‖ ^ (-s_out))) *
            (‖ρ n • x‖ ^ m * |h_n n (ρ n • x)|) := by gcongr
        _ = C_x x * (‖ρ n • x‖ ^ m * |h_n n (ρ n • x)|) := by dsimp only [C_x]; ring
    have hdom_U_ev : ∀ᶠ n in atTop, ∀ x : Euc N, 0 < ‖x‖ → ‖x‖ < 1 →
        |((U₁ n x) ^ (2 : ℕ) - (U₂ n x) ^ (2 : ℕ)) / L.s n| ≤
          C_dom * (‖x‖ ^ (-m) + ‖x‖ ^ (-s_out)) := by
      filter_upwards [hsq_all, hh_n_bd] with n hn hb x hx0 hx1
      have hle_wt : ‖ρ n • x‖ ^ m ≤ (1 + ‖ρ n • x‖ ^ (2 : ℕ)) ^ (m / 2) := by
        have hsq : ‖ρ n • x‖ ^ m = (‖ρ n • x‖ ^ (2 : ℕ)) ^ (m / 2) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
        rw [hsq]; exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)
      have hle := (mul_le_mul_of_nonneg_right hle_wt (abs_nonneg (h_n n (ρ n • x)))).trans (hb _)
      have hx_nn : 0 ≤ C_x x := by
        dsimp only [C_x]
        have hr := sub_pos.mpr hr2
        have hrp := sub_pos.mpr hpr
        positivity
      refine (hn x hx0 hx1).trans ((mul_le_mul_of_nonneg_left hle hx_nn).trans_eq ?_)
      dsimp only [C_x, C_dom]; ring
    -- Pointwise convergence to 0 for every 0 < ‖x‖ < 1
    have hpt_U_zero : ∀ x : Euc N, 0 < ‖x‖ → ‖x‖ < 1 →
        Tendsto (fun n => ((U₁ n x) ^ (2 : ℕ) - (U₂ n x) ^ (2 : ℕ)) / L.s n) atTop (𝓝 0) := by
      intro x hx0 hx1
      have hwt_zero : Tendsto (fun n => ‖ρ n • x‖ ^ m * |h_n n (ρ n • x)|) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hh_far : Tendsto (fun t : ℝ => (1 + t ^ (2 : ℕ)) ^ (m / 2) * |2 * L.γ / (1 + t ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1)|)
            atTop (𝓝 0) := by
          let C₀ : ℝ := max 1 (a₀ ^ (2 : ℕ))
          have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          have h0 : Tendsto (fun t : ℝ => 2 * |L.γ| * C₀ ^ (m / 2 + 1) / (1 + t ^ (2 : ℕ))) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
          refine squeeze_zero (fun t => by positivity) (fun t => ?_) h0
          have hbr_le : 1 + t ^ (2 : ℕ) ≤ C₀ * (1 + t ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
            rw [mul_add, mul_one]
            have h3 : t ^ (2 : ℕ) ≤ C₀ * (t ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) := by
              rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos ha₀_pos), mul_comm C₀]
              exact mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
            linarith [le_max_left (1 : ℝ) (a₀ ^ (2 : ℕ))]
          have hbr_pos : 0 < 1 + t ^ (2 : ℕ) / a₀ ^ (2 : ℕ) := by positivity
          rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.rpow_pos_of_pos hbr_pos _)]
          have hpow_le : (1 + t ^ (2 : ℕ)) ^ (m / 2 + 1) ≤ C₀ ^ (m / 2 + 1) * (1 + t ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1) := by
            calc _ ≤ (C₀ * (1 + t ^ (2 : ℕ) / a₀ ^ (2 : ℕ))) ^ (m / 2 + 1) :=
                  Real.rpow_le_rpow (by positivity) hbr_le (by positivity)
              _ = _ := Real.mul_rpow hC₀.le (by positivity)
          have hpow_add : (1 + t ^ (2 : ℕ)) ^ (m / 2 + 1) = (1 + t ^ (2 : ℕ)) ^ (m / 2) * (1 + t ^ (2 : ℕ)) := by
            rw [Real.rpow_add (by positivity), Real.rpow_one]
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          calc (1 + t ^ (2 : ℕ)) ^ (m / 2) * (2 * |L.γ|) * (1 + t ^ (2 : ℕ))
              = 2 * |L.γ| * (1 + t ^ (2 : ℕ)) ^ (m / 2 + 1) := by rw [hpow_add]; ring
            _ ≤ 2 * |L.γ| * (C₀ ^ (m / 2 + 1) * (1 + t ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1)) :=
                mul_le_mul_of_nonneg_left hpow_le (by positivity)
            _ = 2 * |L.γ| * C₀ ^ (m / 2 + 1) * (1 + t ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1) := by ring
        have hcomp := hh_far.comp (hρ_sub.atTop_mul_const hx0)
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (L.h_unif (ε / 2) (half_pos hε))
        obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hcomp.eventually (Iio_mem_nhds (half_pos hε)))
        refine ⟨max N₁ N₂, fun n hn => ?_⟩
        have h1 := hN₁ n ((le_max_left _ _).trans hn) (ρ n • x)
        have h2 := hN₂ n ((le_max_right _ _).trans hn)
        have hρ_pos : 0 < ρ n := div_pos (D.hW₁ (L.φ n)).2.2.2.1 (hℓ₁_pos n)
        have hnorm_eq : ‖ρ n • x‖ = ρ n * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
        have hle_wt : ‖ρ n • x‖ ^ m ≤ (1 + ‖ρ n • x‖ ^ (2 : ℕ)) ^ (m / 2) := by
          have hsq : ‖ρ n • x‖ ^ m = (‖ρ n • x‖ ^ (2 : ℕ)) ^ (m / 2) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
          rw [hsq]; exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)
        have htri : |h_n n (ρ n • x)| ≤ |h_n n (ρ n • x) - h_lim (ρ n • x)| + |h_lim (ρ n • x)| := by
          have := abs_add_le (h_n n (ρ n • x) - h_lim (ρ n • x)) (h_lim (ρ n • x)); simpa using this
        have h2' : (1 + ‖ρ n • x‖ ^ (2 : ℕ)) ^ (m / 2) * |h_lim (ρ n • x)| < ε / 2 := by
          simpa [Function.comp_def, hnorm_eq, h_lim] using h2
        calc ‖ρ n • x‖ ^ m * |h_n n (ρ n • x)|
            ≤ (1 + ‖ρ n • x‖ ^ (2 : ℕ)) ^ (m / 2) * |h_n n (ρ n • x)| := mul_le_mul_of_nonneg_right hle_wt (abs_nonneg _)
          _ ≤ (1 + ‖ρ n • x‖ ^ (2 : ℕ)) ^ (m / 2) * (|h_n n (ρ n • x) - h_lim (ρ n • x)| + |h_lim (ρ n • x)|) :=
              mul_le_mul_of_nonneg_left htri (by positivity)
          _ < ε / 2 + ε / 2 := by rw [mul_add]; exact add_lt_add h1 h2'
          _ = ε := add_halves ε
      have hsq_ev := hsq_all.mono fun _ hn => hn x hx0 hx1
      have habs_zero : Tendsto (fun n => |((U₁ n x) ^ (2 : ℕ) - (U₂ n x) ^ (2 : ℕ)) / L.s n|) atTop (𝓝 0) :=
        squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hsq_ev
          (by simpa using hwt_zero.const_mul (C_x x))
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs_zero)
    -- Dominated convergence on Metric.ball 0 1 (outside, U₁ = U₂ = 0!)
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hdom_U_ev
    have hLhs_zero : Tendsto (fun n => ∫ x : Euc N, ((U₁ (n + n₀) x) ^ (2 : ℕ) - (U₂ (n + n₀) x) ^ (2 : ℕ)) / L.s (n + n₀))
        atTop (𝓝 0) := by
      have hset_eq : ∀ n, (∫ x : Euc N, ((U₁ (n + n₀) x) ^ (2 : ℕ) - (U₂ (n + n₀) x) ^ (2 : ℕ)) / L.s (n + n₀)) =
          ∫ x in Metric.ball (0 : Euc N) 1, ((U₁ (n + n₀) x) ^ (2 : ℕ) - (U₂ (n + n₀) x) ^ (2 : ℕ)) / L.s (n + n₀) := by
        intro n
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
        have hge1 : 1 ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx
        have h1 : D.R₁ (L.φ (n + n₀)) ≤ ‖D.R₁ (L.φ (n + n₀)) • x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (D.hW₁ (L.φ (n + n₀))).2.2.2.1.le]
          exact le_mul_of_one_le_right (D.hW₁ (L.φ (n + n₀))).2.2.2.1.le hge1
        have h2 : D.R₂ (L.φ (n + n₀)) ≤ ‖D.R₂ (L.φ (n + n₀)) • x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (D.hW₂ (L.φ (n + n₀))).2.2.2.1.le]
          exact le_mul_of_one_le_right (D.hW₂ (L.φ (n + n₀))).2.2.2.1.le hge1
        dsimp only [U₁, U₂]
        rw [(D.hW₁ _).2.2.2.2.2.1 _ h1, (D.hW₂ _).2.2.2.2.2.1 _ h2]; simp
      simp_rw [hset_eq]
      have h0_eq : (0 : ℝ) = ∫ _ in Metric.ball (0 : Euc N) 1, (0 : ℝ) := by simp
      rw [h0_eq]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun x => C_dom * (‖x‖ ^ (-m) + ‖x‖ ^ (-s_out))) ?_
        ((hint_ball_m.add hint_ball_out).const_mul C_dom) ?_ ?_
      · intro n; exact (((hU₁_sq_int _).sub (hU₂_sq_int _)).div_const _).aestronglyMeasurable.restrict
      · intro n
        let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
          ae_restrict_of_ae ((volume : Measure (Euc N)).ae_ne (0 : Euc N))] with x hx_ball hx0
        have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx_ball
        rw [Real.norm_eq_abs]
        exact hn₀ (n + n₀) (Nat.le_add_left n₀ n) x (norm_pos_iff.mpr hx0) hx1
      · let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
          ae_restrict_of_ae ((volume : Measure (Euc N)).ae_ne (0 : Euc N))] with x hx_ball hx0
        have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx_ball
        exact (hpt_U_zero x (norm_pos_iff.mpr hx0) hx1).comp (tendsto_add_atTop_nat n₀)
    have hRhs := (L.h_lamN.comp (tendsto_add_atTop_nat n₀)).mul (hI_U₂.comp (tendsto_add_atTop_nat n₀))
    have heq0 := tendsto_nhds_unique hLhs_zero (hRhs.congr fun n => (hmass_U (n + n₀)).symm)
    have hfac := (mul_eq_zero.mp heq0.symm).resolve_right hA_pos.ne'
    have hcoeff_ne : 2 * (N : ℝ) / m ≠ 0 := div_ne_zero (by positivity) hm_pos.ne'
    exact L.hγ_ne ((mul_eq_zero.mp hfac).resolve_left hcoeff_ne)

end TfcTf023
