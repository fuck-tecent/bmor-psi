import Conjectures.Tfc.Tf034.Case2Defs
import Conjectures.Tfc.Tf023.MomentHelpers

open MeasureTheory Set Filter TF022Prior
open scoped Topology

noncomputable section

namespace Tf034Case2

set_option maxHeartbeats 2500000 in
theorem joint_moment_contradiction
    {N : ℕ} {α : ℝ} (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < min 2 (N : ℝ))
    {p q : ℕ → ℝ} {u₁ u₂ : ℕ → Euc N → ℝ}
    (hp : ∀ j, 2 < p j) (hp_lim : Tendsto p atTop (𝓝 2))
    (hq : ∀ j, 2 * (N : ℝ) * p j / ((N : ℝ) + α) < q j)
    (hq_lim : Tendsto q atTop (𝓝 (4 * (N : ℝ) / ((N : ℝ) + α))))
    (D : JointAlignedData N α p q u₁ u₂)
    (L : JointWeightedLimit N α p q u₁ u₂ D) : False := by
  classical
  let r₀ : ℝ := 4 * (N : ℝ) / ((N : ℝ) + α)
  let m : ℝ := (N : ℝ) - α
  let a₀ : ℝ := bubbleScale N α
  let s_exp : ℝ := ((N : ℝ) + α) / 2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hαN : α < (N : ℝ) := hαn.trans_le (min_le_right _ _)
  have hm_pos : 0 < m := sub_pos.mpr hαN
  have hNa_pos : 0 < (N : ℝ) + α := by linarith
  have hr₀_gt2 : 2 < r₀ := by
    dsimp only [r₀]; rw [lt_div_iff₀ hNa_pos]; linarith
  have hr₀_lt4 : r₀ < 4 := by
    dsimp only [r₀]; rw [div_lt_iff₀ hNa_pos]; linarith
  have hs_gt : (N : ℝ) / 2 < s_exp := by
    dsimp only [s_exp]; linarith
  have hs_ltN : s_exp < (N : ℝ) := by
    dsimp only [s_exp]; linarith
  have hCgam_pos : 0 < Real.Gamma (m / 2) / ((2 : ℝ) ^ α * Real.Gamma (((N : ℝ) + α) / 2)) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by linarith)))
  have ha₀_pos : 0 < a₀ := by
    dsimp only [a₀, bubbleScale]
    exact Real.rpow_pos_of_pos hCgam_pos _
  have hpq : ∀ k, p k < q k := by
    intro k
    have h1 : p k < 2 * (N : ℝ) * p k / ((N : ℝ) + α) := by
      rw [lt_div_iff₀ hNa_pos]; nlinarith [hp k, hαN]
    exact h1.trans (hq k)
  have hr₀_lt_q : ∀ k, r₀ < q k := by
    intro k
    have h1 : r₀ < 2 * (N : ℝ) * p k / ((N : ℝ) + α) := by
      dsimp only [r₀]
      exact div_lt_div_of_pos_right (by nlinarith [hp k, hNpos]) hNa_pos
    exact h1.trans (hq k)
  have hqp_gt : ∀ k, r₀ - 2 < q k - p k := by
    intro k
    have h1 : 2 * (N : ℝ) * p k / ((N : ℝ) + α) - p k = m * p k / ((N : ℝ) + α) := by
      dsimp only [m]; field_simp [hNa_pos.ne']; ring
    have h2 : r₀ - 2 = 2 * m / ((N : ℝ) + α) := by
      dsimp only [r₀, m]; field_simp [hNa_pos.ne']; ring
    have h3 : 2 * m / ((N : ℝ) + α) < m * p k / ((N : ℝ) + α) :=
      div_lt_div_of_pos_right (by nlinarith [hp k, hm_pos]) hNa_pos
    linarith [hq k]
  -- Subsequence shorthands
  let j : ℕ → ℕ := fun n => L.φ n
  let M₁ : ℕ → ℝ := fun n => essSup (u₁ (j n)) volume
  let ℓ₁ : ℕ → ℝ := fun n => (M₁ n) ^ ((q (j n) - 2 * p (j n)) / α)
  let lam : ℕ → ℝ := fun n => D.R₂ (j n) / D.R₁ (j n)
  let ρ : ℕ → ℝ := fun n => D.R₁ (j n) / ℓ₁ n
  let μ : ℕ → ℝ := fun n => (M₁ n) ^ (2 - q (j n))
  let w₁ : ℕ → Euc N → ℝ := fun n y => D.v₁ (j n) (ℓ₁ n • y) / M₁ n
  let w₂ : ℕ → Euc N → ℝ := fun n y => D.v₂ (j n) ((lam n * ℓ₁ n) • y) / M₁ n
  let Φ₁ : ℕ → Euc N → ℝ := fun n y => TfcTf000.potential ⟨N, α, p (j n), q (j n)⟩ (w₁ n) y
  let Φ₂ : ℕ → Euc N → ℝ := fun n y =>
    (lam n) ^ α * TfcTf000.potential ⟨N, α, p (j n), q (j n)⟩ (w₂ n) y
  let h_n : ℕ → Euc N → ℝ := fun n y => (Φ₁ n y - Φ₂ n y) / L.s n
  let h_lim : Euc N → ℝ := fun y =>
    2 * L.γ / (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1)
  have hM₁_pos : ∀ n, 0 < M₁ n := fun n => D.hM₁_pos (j n)
  have hℓ₁_pos : ∀ n, 0 < ℓ₁ n := fun n => Real.rpow_pos_of_pos (hM₁_pos n) _
  have hlam_pos : ∀ n, 0 < lam n := fun n =>
    div_pos (D.hW₂ (j n)).2.2.2.1 (D.hW₁ (j n)).2.2.2.1
  have hμ_pos : ∀ n, 0 < μ n := fun n => Real.rpow_pos_of_pos (hM₁_pos n) _
  have hp_sub : Tendsto (fun n => p (j n)) atTop (𝓝 2) := hp_lim.comp L.hφ.tendsto_atTop
  have hq_sub : Tendsto (fun n => q (j n)) atTop (𝓝 r₀) := hq_lim.comp L.hφ.tendsto_atTop
  have hlam_sub : Tendsto lam atTop (𝓝 1) := D.hlam_lim.comp L.hφ.tendsto_atTop
  have hρ_sub : Tendsto ρ atTop atTop := D.hrho_top.comp L.hφ.tendsto_atTop
  have hM₁_sub : Tendsto M₁ atTop atTop := D.hM₁_top.comp L.hφ.tendsto_atTop
  have hμ_sub : Tendsto μ atTop (𝓝 0) := by
    have h1 : ∀ᶠ n in atTop, μ n ≤ (M₁ n) ^ (2 - r₀) := by
      filter_upwards [hM₁_sub.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
      exact Real.rpow_le_rpow_of_exponent_le hn (by linarith [hr₀_lt_q (j n)])
    have h2 : Tendsto (fun n => (M₁ n) ^ (2 - r₀)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show 0 < r₀ - 2 by linarith)).comp hM₁_sub |>.congr fun n => by
        dsimp only [Function.comp_def]; congr 1; ring
    exact squeeze_zero' (Eventually.of_forall fun n => (hμ_pos n).le) h1 h2
  have hv₁_nn : ∀ n x, 0 ≤ D.v₁ (j n) x := fun n x => by
    rcases lt_or_ge ‖x‖ (D.R₁ (j n)) with h | h
    · exact ((D.hW₁ (j n)).2.2.2.2.1 _ h).le
    · rw [(D.hW₁ (j n)).2.2.2.2.2.1 _ h]
  have hv₂_nn : ∀ n x, 0 ≤ D.v₂ (j n) x := fun n x => by
    rcases lt_or_ge ‖x‖ (D.R₂ (j n)) with h | h
    · exact ((D.hW₂ (j n)).2.2.2.2.1 _ h).le
    · rw [(D.hW₂ (j n)).2.2.2.2.2.1 _ h]
  have hw₁_nn : ∀ n x, 0 ≤ w₁ n x := fun n x => div_nonneg (hv₁_nn n _) (hM₁_pos n).le
  have hw₂_nn : ∀ n x, 0 ≤ w₂ n x := fun n x => div_nonneg (hv₂_nn n _) (hM₁_pos n).le
  have hw₁_sq_int : ∀ n, Integrable (fun x : Euc N => (w₁ n x) ^ (2 : ℕ)) volume := fun n => by
    have hdil := TfcTf000.memLp_dilate (D.hW₁ (j n)).2.2.2.2.2.2.1.isSolution.1.1
      (inv_pos.mpr (hℓ₁_pos n))
    have hdiv := hdil.const_mul (M₁ n)⁻¹
    have hsq := hdiv.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    refine hsq.congr (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, TfcTf000.dilate, inv_inv, inv_mul_eq_div, w₁, sq_abs]
  have hw₂_sq_int : ∀ n, Integrable (fun x : Euc N => (w₂ n x) ^ (2 : ℕ)) volume := fun n => by
    have hdil := TfcTf000.memLp_dilate (D.hW₂ (j n)).2.2.2.2.2.2.1.isSolution.1.1
      (inv_pos.mpr (mul_pos (hlam_pos n) (hℓ₁_pos n)))
    have hdiv := hdil.const_mul (M₁ n)⁻¹
    have hsq := hdiv.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    refine hsq.congr (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, TfcTf000.dilate, inv_inv, inv_mul_eq_div, w₂, sq_abs]
  -- Core L2 difference identity for w₁ and w₂
  have hmass_w : ∀ n,
      (∫ x : Euc N, ((w₁ n x) ^ (2 : ℕ) - (w₂ n x) ^ (2 : ℕ)) / L.s n) =
      (((lam n) ^ N - 1) / L.s n) * (∫ x : Euc N, (w₂ n x) ^ (2 : ℕ)) := by
    intro n
    have h1 := D.hmass_eq (j n)
    rw [TfcTf023.massL2_dilate_div (D.v₁ (j n)) (hℓ₁_pos n) (hM₁_pos n) (hv₁_nn n),
      TfcTf023.massL2_dilate_div (D.v₂ (j n)) (mul_pos (hlam_pos n) (hℓ₁_pos n)) (hM₁_pos n)
        (hv₂_nn n),
      mul_pow] at h1
    have hcancel_pos : 0 < (ℓ₁ n) ^ N * (M₁ n) ^ (2 : ℕ) :=
      mul_pos (pow_pos (hℓ₁_pos n) N) (sq_pos_of_pos (hM₁_pos n))
    have heq_int : (∫ x : Euc N, (w₁ n x) ^ (2 : ℕ)) =
        (lam n) ^ N * (∫ x : Euc N, (w₂ n x) ^ (2 : ℕ)) := by
      have h2 : (ℓ₁ n) ^ N * (M₁ n) ^ (2 : ℕ) * (∫ x : Euc N, (w₁ n x) ^ (2 : ℕ)) =
          (ℓ₁ n) ^ N * (M₁ n) ^ (2 : ℕ) * ((lam n) ^ N * (∫ x : Euc N, (w₂ n x) ^ (2 : ℕ))) := by
        calc _ = _ := h1
          _ = _ := by ring
      exact mul_left_cancel₀ hcancel_pos.ne' h2
    rw [integral_div, integral_sub (hw₁_sq_int n) (hw₂_sq_int n), heq_int]
    ring
  -- Pointwise convergence of w₁ and w₂ to bubbleW
  have hw_pt : ∀ x : Euc N, x ≠ 0 →
      Tendsto (fun n => w₁ n x) atTop (𝓝 (bubbleW N α x)) ∧
      Tendsto (fun n => w₂ n x) atTop (𝓝 (bubbleW N α x)) := by
    intro x hx
    obtain ⟨h1, h2⟩ := D.h_w_lim x hx
    exact ⟨h1.comp L.hφ.tendsto_atTop, h2.comp L.hφ.tendsto_atTop⟩
  -- Decay envelope from D.hdecay
  obtain ⟨β, C_dec, _hβ_gtN, hC_dec, hdec_ev⟩ := D.hdecay
  have hdec_sub := L.hφ.tendsto_atTop.eventually hdec_ev
  -- Dominated convergence envelope for Regime 1 (r₀ < 4, s_exp > N / 2)
  let σ₀ : ℝ := ((N : ℝ) / 2 + s_exp) / 2
  have hσ₀_gt : (N : ℝ) / 2 < σ₀ := by dsimp only [σ₀]; linarith
  have hσ₀_lt : σ₀ < s_exp := by dsimp only [σ₀]; linarith
  have hm_div_lim : Tendsto (fun n => m / (q (j n) - p (j n))) atTop (𝓝 s_exp) := by
    have h1 := (tendsto_const_nhds (x := m)).div (hq_sub.sub hp_sub) (sub_pos.mpr hr₀_gt2).ne'
    have heq : m / (r₀ - 2) = s_exp := by
      have hr2 : r₀ - 2 = 2 * m / ((N : ℝ) + α) := by
        dsimp only [r₀, m]; field_simp [hNa_pos.ne']; ring
      rw [hr2]; dsimp only [s_exp]; field_simp [hNa_pos.ne', hm_pos.ne']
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
  -- Uniform weighted bound on h_n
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
      have hge1 : 1 ≤ 1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ) := by
        linarith [div_nonneg (sq_nonneg ‖x‖) (sq_nonneg a₀)]
      have hpow_ge : (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2) ≤
          (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1) :=
        Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
      rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.rpow_pos_of_pos hbr_pos _)]
      have hdiv_le : 2 * |L.γ| / (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1) ≤
          2 * |L.γ| / (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hbr_pos _) hpow_ge
      calc (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) *
            (2 * |L.γ| / (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1))
          ≤ (C₀ * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ))) ^ (m / 2) *
            (2 * |L.γ| / (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2)) :=
              mul_le_mul (Real.rpow_le_rpow (by positivity) hbr_le (by positivity)) hdiv_le
                (by positivity) (by positivity)
        _ = 2 * |L.γ| * C₀ ^ (m / 2) := by
            rw [Real.mul_rpow hC₀.le (by positivity)]
            field_simp [(Real.rpow_pos_of_pos hbr_pos (m / 2)).ne']
    have htri : |h_n n x| ≤ |h_n n x - h_lim x| + |h_lim x| := by
      have := abs_add_le (h_n n x - h_lim x) (h_lim x); simpa using this
    have hmul := mul_le_mul_of_nonneg_left htri
      (by positivity : (0 : ℝ) ≤ (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2))
    dsimp only [C_h_max]; linarith
  -- Uniform integrable domination of w₂^2 and the difference quotient
  let K_dom1 : ℝ := C_Φ ^ (2 / (r₀ - 2))
  let K_dom2 : ℝ :=
    (8 / ((r₀ - 2) * (r₀ - 2))) * C_Φ ^ ((5 - r₀) / (r₀ - 2)) * C_h_max
  have hdom_ev : ∀ᶠ n in atTop,
      (∀ x : Euc N, x ≠ 0 → (w₂ n x) ^ (2 : ℕ) ≤ K_dom1 * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-σ₀)) ∧
      (∀ x : Euc N, x ≠ 0 → |((w₁ n x) ^ (2 : ℕ) - (w₂ n x) ^ (2 : ℕ)) / L.s n| ≤
        K_dom2 * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-σ₀)) := by
    filter_upwards [hdec_sub, hh_n_bd,
      hm_div_lim.eventually (Ioi_mem_nhds hσ₀_lt),
      hp_sub.eventually (Iio_mem_nhds (by norm_num : (2 : ℝ) < 3)),
      hq_sub.eventually (Iio_mem_nhds hr₀_lt4)] with n hdec hh_bd hσ_n hp_lt3 hq_lt4
    have hpq_n : p (j n) < q (j n) := hpq (j n)
    have hqp_n : r₀ - 2 < q (j n) - p (j n) := hqp_gt (j n)
    have hq_gt_r₀ : r₀ < q (j n) := hr₀_lt_q (j n)
    have hw_rpow_le : ∀ x : Euc N, x ≠ 0 →
        (w₁ n x) ^ (q (j n) - p (j n)) ≤ C_Φ * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) ∧
        (w₂ n x) ^ (q (j n) - p (j n)) ≤ C_Φ * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) := by
      intro x hx
      rcases lt_or_ge ‖x‖ (ρ n) with hlt | hge
      · obtain ⟨_hge₁, _hge₂, hb₁, hb₂⟩ := (D.h_eq (j n)).1 x (norm_pos_iff.mpr hx) hlt
        have h1 : (w₁ n x) ^ (q (j n) - p (j n)) ≤ Φ₁ n x := by
          change TfcTf023.scaledBoundary (p (j n)) (q (j n)) (μ n) (w₁ n x) = Φ₁ n x at hb₁
          rw [← hb₁]; unfold TfcTf023.scaledBoundary
          exact le_add_of_nonneg_left (mul_nonneg (hμ_pos n).le (Real.rpow_nonneg (hw₁_nn n x) _))
        have h2 : (w₂ n x) ^ (q (j n) - p (j n)) ≤ Φ₂ n x := by
          change TfcTf023.scaledBoundary (p (j n)) (q (j n)) (μ n) (w₂ n x) = Φ₂ n x at hb₂
          rw [← hb₂]; unfold TfcTf023.scaledBoundary
          exact le_add_of_nonneg_left (mul_nonneg (hμ_pos n).le (Real.rpow_nonneg (hw₂_nn n x) _))
        exact ⟨h1.trans ((hdec x).2.2.1.trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))),
          h2.trans ((hdec x).2.2.2.trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))⟩
      · obtain ⟨hz₁, hz₂⟩ := (D.h_eq (j n)).2.1 x hge
        change w₁ n x = 0 at hz₁; change w₂ n x = 0 at hz₂
        rw [hz₁, hz₂, Real.zero_rpow (sub_pos.mpr hpq_n).ne']
        exact ⟨by positivity, by positivity⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (hw₂_nn n x) _) (hw_rpow_le x hx).2
        (div_nonneg two_pos.le (sub_pos.mpr hpq_n).le)
      rw [← Real.rpow_mul (hw₂_nn n x), mul_div_cancel₀ _ (sub_pos.mpr hpq_n).ne',
        Real.rpow_two, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity)] at h1
      have hC_le : C_Φ ^ (2 / (q (j n) - p (j n))) ≤ K_dom1 :=
        Real.rpow_le_rpow_of_exponent_le hC_Φ
          (div_le_div_of_nonneg_left two_pos.le (sub_pos.mpr hr₀_gt2) hqp_n.le)
      have hexp_le : -m / 2 * (2 / (q (j n) - p (j n))) ≤ -σ₀ := by
        have : -m / 2 * (2 / (q (j n) - p (j n))) = -(m / (q (j n) - p (j n))) := by ring
        linarith
      exact h1.trans (mul_le_mul hC_le
        (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖]) hexp_le)
        (by positivity) (by positivity))
    · rcases lt_or_ge ‖x‖ (ρ n) with hlt | hge
      · obtain ⟨hge₁, hge₂, hb₁, hb₂⟩ := (D.h_eq (j n)).1 x (norm_pos_iff.mpr hx) hlt
        obtain ⟨ξ, hξ_mem, hW_pos, hmvt, hW_le⟩ :=
          TfcTf023.upper_branch_cauchy_mvt (hp (j n)) hpq_n (hμ_pos n) two_pos hge₁ hge₂
        have hdiff : ((w₁ n x) ^ (2 : ℕ) - (w₂ n x) ^ (2 : ℕ)) / L.s n =
            (2 * ξ ^ (p (j n) + 2 - 2) /
              ((q (j n) - p (j n)) * ξ ^ (q (j n) - 2) - (p (j n) - 2) * μ n)) * h_n n x := by
          rw [← Real.rpow_two (w₁ n x), ← Real.rpow_two (w₂ n x), hmvt, hb₁, hb₂, mul_div_assoc]
        rw [hdiff, abs_mul, abs_of_pos hW_pos]
        have hξ_pos : 0 < ξ :=
          (TfcTf023.scaledJump_pos (hp (j n)) hpq_n (hμ_pos n)).trans_le
            ((le_min hge₁ hge₂).trans hξ_mem.1)
        have hξ_qp : ξ ^ (q (j n) - p (j n)) ≤ C_Φ * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) := by
          have hmax : (max (w₁ n x) (w₂ n x)) ^ (q (j n) - p (j n)) ≤
              C_Φ * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) := by
            rcases le_total (w₁ n x) (w₂ n x) with h | h
            · rw [max_eq_right h]; exact (hw_rpow_le x hx).2
            · rw [max_eq_left h]; exact (hw_rpow_le x hx).1
          exact (Real.rpow_le_rpow hξ_pos.le hξ_mem.2 (sub_pos.mpr hpq_n).le).trans hmax
        have hp2q_nn : 0 ≤ p (j n) + 2 - q (j n) := by linarith [hp (j n)]
        have hξ_pow : ξ ^ (p (j n) + 2 - q (j n)) ≤
            C_Φ ^ ((5 - r₀) / (r₀ - 2)) *
              (1 + ‖x‖ ^ (2 : ℕ)) ^ (-(m / 2) * ((p (j n) + 2 - q (j n)) / (q (j n) - p (j n)))) := by
          have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hξ_pos.le _) hξ_qp
            (div_nonneg hp2q_nn (sub_pos.mpr hpq_n).le)
          rw [← Real.rpow_mul hξ_pos.le, mul_div_cancel₀ _ (sub_pos.mpr hpq_n).ne',
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)] at h1
          have hC_le : C_Φ ^ ((p (j n) + 2 - q (j n)) / (q (j n) - p (j n))) ≤
              C_Φ ^ ((5 - r₀) / (r₀ - 2)) := by
            refine Real.rpow_le_rpow_of_exponent_le hC_Φ ?_
            exact div_le_div₀ (by linarith) (by linarith) (sub_pos.mpr hr₀_gt2) hqp_n.le
          have hexp : -m / 2 * ((p (j n) + 2 - q (j n)) / (q (j n) - p (j n))) =
              -(m / 2) * ((p (j n) + 2 - q (j n)) / (q (j n) - p (j n))) := by ring
          rw [hexp] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right hC_le (by positivity))
        have hcoeff_le : 2 * q (j n) / ((q (j n) - 2) * (q (j n) - p (j n))) ≤
            8 / ((r₀ - 2) * (r₀ - 2)) :=
          div_le_div₀ (by norm_num) (by linarith)
            (mul_pos (sub_pos.mpr hr₀_gt2) (sub_pos.mpr hr₀_gt2))
            (mul_le_mul (by linarith) hqp_n.le (sub_pos.mpr hr₀_gt2).le (by linarith))
        have hh_x : |h_n n x| ≤ C_h_max * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2) := by
          rw [neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
            le_div_iff₀ (by positivity), mul_comm]
          exact hh_bd x
        have hcomb_exp : -(m / 2) * ((p (j n) + 2 - q (j n)) / (q (j n) - p (j n))) + -m / 2 =
            -(m / (q (j n) - p (j n))) := by
          have hne : q (j n) - p (j n) ≠ 0 := (sub_pos.mpr hpq_n).ne'
          field_simp [hne]; ring
        calc (2 * ξ ^ (p (j n) + 2 - 2) /
                ((q (j n) - p (j n)) * ξ ^ (q (j n) - 2) - (p (j n) - 2) * μ n)) * |h_n n x|
            ≤ ((8 / ((r₀ - 2) * (r₀ - 2))) * (C_Φ ^ ((5 - r₀) / (r₀ - 2)) *
                (1 + ‖x‖ ^ (2 : ℕ)) ^
                  (-(m / 2) * ((p (j n) + 2 - q (j n)) / (q (j n) - p (j n)))))) *
                (C_h_max * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2)) :=
              mul_le_mul (hW_le.trans (mul_le_mul hcoeff_le hξ_pow (by positivity) (by positivity)))
                hh_x (abs_nonneg _) (by positivity)
          _ = K_dom2 *
                ((1 + ‖x‖ ^ (2 : ℕ)) ^
                  (-(m / 2) * ((p (j n) + 2 - q (j n)) / (q (j n) - p (j n)))) *
                (1 + ‖x‖ ^ (2 : ℕ)) ^ (-m / 2)) := by dsimp only [K_dom2]; ring
          _ = K_dom2 * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-(m / (q (j n) - p (j n)))) := by
                rw [← Real.rpow_add (by positivity), hcomb_exp]
          _ ≤ K_dom2 * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-σ₀) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖]) (by linarith))
                  (by positivity)
      · obtain ⟨hz₁, hz₂⟩ := (D.h_eq (j n)).2.1 x hge
        change w₁ n x = 0 at hz₁; change w₂ n x = 0 at hz₂
        rw [hz₁, hz₂]; simp; positivity
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hdom_ev
  -- Limit of ∫ (w₂ (n + n₀))^2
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
      have hw₀2 : (bubbleW N α x) ^ (2 : ℕ) =
          (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s_exp) := by
        dsimp only [bubbleW, a₀, s_exp]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rwa [hw₀2] at h1
  -- Limit of ∫ ((w₁ (n + n₀))^2 - (w₂ (n + n₀))^2) / L.s (n + n₀)
  have hI_diff : Tendsto
      (fun n => ∫ x : Euc N,
        ((w₁ (n + n₀) x) ^ (2 : ℕ) - (w₂ (n + n₀) x) ^ (2 : ℕ)) / L.s (n + n₀))
      atTop
      (𝓝 (((4 * s_exp / m) * L.γ) *
        ∫ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s_exp - 1))) := by
    rw [← integral_const_mul]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x => K_dom2 * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-σ₀)) ?_ (hdom_int.const_mul K_dom2) ?_ ?_
    · intro n
      exact (((hw₁_sq_int _).sub (hw₂_sq_int _)).div_const _).aestronglyMeasurable
    · intro n
      let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      filter_upwards [(volume : Measure (Euc N)).ae_ne (0 : Euc N)] with x hx
      rw [Real.norm_eq_abs]
      exact (hn₀ (n + n₀) (Nat.le_add_left n₀ n)).2 x hx
    · let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      filter_upwards [(volume : Measure (Euc N)).ae_ne (0 : Euc N)] with x hx
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hw₀x : 0 < bubbleW N α x := by
        dsimp only [bubbleW]; exact Real.rpow_pos_of_pos (by positivity) _
      have hw₁_x := (hw_pt x hx).1.comp (tendsto_add_atTop_nat n₀)
      have hw₂_x := (hw_pt x hx).2.comp (tendsto_add_atTop_nat n₀)
      have hh_x : Tendsto (fun n => h_n (n + n₀) x) atTop (𝓝 (h_lim x)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
          ((tendsto_add_atTop_nat n₀).eventually (L.h_unif ε hε))
        refine ⟨N₁, fun n hn => ?_⟩
        have h := hN₁ n hn x
        have hge1 : 1 ≤ (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) :=
          Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) (by positivity)
        rw [Real.dist_eq]; nlinarith [abs_nonneg (h_n (n + n₀) x - h_lim x)]
      have hex_ξ : ∀ᶠ n in atTop, ∃ ξ ∈ Set.Icc (min (w₁ (n + n₀) x) (w₂ (n + n₀) x))
          (max (w₁ (n + n₀) x) (w₂ (n + n₀) x)),
          ((w₁ (n + n₀) x) ^ (2 : ℕ) - (w₂ (n + n₀) x) ^ (2 : ℕ)) / L.s (n + n₀) =
          (2 * ξ ^ (p (j (n + n₀))) /
            ((q (j (n + n₀)) - p (j (n + n₀))) * ξ ^ (q (j (n + n₀)) - 2) -
              (p (j (n + n₀)) - 2) * μ (n + n₀))) *
            h_n (n + n₀) x := by
        filter_upwards [(hρ_sub.comp (tendsto_add_atTop_nat n₀)).eventually
          (eventually_gt_atTop ‖x‖)] with n hn
        obtain ⟨hge₁, hge₂, hb₁, hb₂⟩ := (D.h_eq (j (n + n₀))).1 x hx_pos hn
        obtain ⟨ξ, hξ_mem, _, hmvt, _⟩ :=
          TfcTf023.upper_branch_cauchy_mvt (hp (j (n + n₀))) (hpq (j (n + n₀)))
            (hμ_pos (n + n₀)) two_pos hge₁ hge₂
        refine ⟨ξ, hξ_mem, ?_⟩
        rw [← Real.rpow_two (w₁ _ x), ← Real.rpow_two (w₂ _ x), hmvt, hb₁, hb₂, mul_div_assoc]
        simp only [add_sub_cancel_right]; rfl
      let ξ_seq : ℕ → ℝ := fun n =>
        if h : ∃ ξ ∈ Set.Icc (min (w₁ (n + n₀) x) (w₂ (n + n₀) x))
            (max (w₁ (n + n₀) x) (w₂ (n + n₀) x)),
            ((w₁ (n + n₀) x) ^ (2 : ℕ) - (w₂ (n + n₀) x) ^ (2 : ℕ)) / L.s (n + n₀) =
            (2 * ξ ^ (p (j (n + n₀))) /
              ((q (j (n + n₀)) - p (j (n + n₀))) * ξ ^ (q (j (n + n₀)) - 2) -
                (p (j (n + n₀)) - 2) * μ (n + n₀))) *
              h_n (n + n₀) x
        then Classical.choose h else bubbleW N α x
      have hξ_lim : Tendsto ξ_seq atTop (𝓝 (bubbleW N α x)) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (hw₁_x.min hw₂_x |>.trans_eq (by rw [min_self]))
          (hw₁_x.max hw₂_x |>.trans_eq (by rw [max_self])) ?_ ?_
        · filter_upwards [hex_ξ] with n hn
          dsimp only [ξ_seq]; simp only [hn, ↓reduceDIte]; exact (Classical.choose_spec hn).1.1
        · filter_upwards [hex_ξ] with n hn
          dsimp only [ξ_seq]; simp only [hn, ↓reduceDIte]; exact (Classical.choose_spec hn).1.2
      have hp_n := hp_sub.comp (tendsto_add_atTop_nat n₀)
      have hq_n := hq_sub.comp (tendsto_add_atTop_nat n₀)
      have hμ_n := hμ_sub.comp (tendsto_add_atTop_nat n₀)
      have hnum : Tendsto (fun n => 2 * (ξ_seq n) ^ (p (j (n + n₀)))) atTop
          (𝓝 (2 * (bubbleW N α x) ^ (2 : ℝ))) :=
        (Filter.Tendsto.rpow hξ_lim hp_n (Or.inl hw₀x.ne')).const_mul 2
      have hden : Tendsto
          (fun n => (q (j (n + n₀)) - p (j (n + n₀))) * (ξ_seq n) ^ (q (j (n + n₀)) - 2) -
            (p (j (n + n₀)) - 2) * μ (n + n₀))
          atTop (𝓝 ((r₀ - 2) * (bubbleW N α x) ^ (r₀ - 2))) := by
        have h1 := (hq_n.sub hp_n).mul
          (Filter.Tendsto.rpow hξ_lim (hq_n.sub (tendsto_const_nhds (x := (2 : ℝ))))
            (Or.inl hw₀x.ne'))
        have h2 := (hp_n.sub (tendsto_const_nhds (x := (2 : ℝ)))).mul hμ_n
        simpa using h1.sub h2
      have hden_ne : (r₀ - 2) * (bubbleW N α x) ^ (r₀ - 2) ≠ 0 :=
        mul_ne_zero (sub_pos.mpr hr₀_gt2).ne' (Real.rpow_pos_of_pos hw₀x _).ne'
      have hprod := (hnum.div hden hden_ne).mul hh_x
      have hlim_eq :
          2 * (bubbleW N α x) ^ (2 : ℝ) / ((r₀ - 2) * (bubbleW N α x) ^ (r₀ - 2)) * h_lim x =
          4 * s_exp / m * L.γ * (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s_exp - 1) := by
        have hbr_pos : 0 < 1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ) := by positivity
        have hpow1 : (bubbleW N α x) ^ (2 : ℝ) / (bubbleW N α x) ^ (r₀ - 2) =
            (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s_exp + m / 2) := by
          rw [← Real.rpow_sub hw₀x]
          dsimp only [bubbleW, a₀]
          rw [← Real.rpow_mul hbr_pos.le]
          congr 1
          dsimp only [r₀, m, s_exp]; field_simp [hNa_pos.ne']; ring
        have hpow2 : (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s_exp + m / 2) /
            (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1) =
            (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s_exp - 1) := by
          rw [← Real.rpow_sub hbr_pos]; congr 1; ring
        have hcoeff : 2 / (r₀ - 2) * (2 * L.γ) = 4 * s_exp / m * L.γ := by
          have hr2 : r₀ - 2 = 2 * m / ((N : ℝ) + α) := by
            dsimp only [r₀, m]; field_simp [hNa_pos.ne']; ring
          rw [hr2]; dsimp only [s_exp]; field_simp [hNa_pos.ne', hm_pos.ne']; ring
        dsimp only [h_lim]
        calc 2 * (bubbleW N α x) ^ (2 : ℝ) / ((r₀ - 2) * (bubbleW N α x) ^ (r₀ - 2)) *
              (2 * L.γ / (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1))
            = (2 / (r₀ - 2) * (2 * L.γ)) *
              (((bubbleW N α x) ^ (2 : ℝ) / (bubbleW N α x) ^ (r₀ - 2)) /
              (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (m / 2 + 1)) := by
                rw [← div_mul_div_comm]; ring
          _ = _ := by rw [hcoeff, hpow1, hpow2]
      rw [hlim_eq] at hprod
      refine hprod.congr' ?_
      filter_upwards [hex_ξ] with n hn
      change 2 * (ξ_seq n) ^ (p (j (n + n₀))) /
          ((q (j (n + n₀)) - p (j (n + n₀))) * (ξ_seq n) ^ (q (j (n + n₀)) - 2) -
            (p (j (n + n₀)) - 2) * μ (n + n₀)) * h_n (n + n₀) x = _
      dsimp only [ξ_seq]; simp only [hn, ↓reduceDIte]; exact (Classical.choose_spec hn).2.symm
  -- Equate LHS and RHS limits and apply bubble_moment_ratio
  have hRhs := (L.h_lamN.comp (tendsto_add_atTop_nat n₀)).mul hI_w₂
  have hLhs_eq_Rhs := tendsto_nhds_unique hI_diff (hRhs.congr fun n => (hmass_w (n + n₀)).symm)
  obtain ⟨hI_pos, hratio⟩ := TfcTf023.bubble_moment_ratio hN ha₀_pos hs_gt
  have hLhs_simp :
      4 * s_exp / m * L.γ * (∫ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s_exp - 1)) =
      (4 * (s_exp - (N : ℝ) / 2) / m * L.γ) *
        (∫ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s_exp)) := by
    have h1 :
        4 * s_exp / m * L.γ * (∫ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s_exp - 1)) =
        4 / m * L.γ *
          (s_exp * (∫ x : Euc N, (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-s_exp - 1))) := by ring
    rw [h1, hratio]; ring
  rw [hLhs_simp] at hLhs_eq_Rhs
  have hcancel_I := mul_right_cancel₀ hI_pos.ne' hLhs_eq_Rhs
  have hdiff_zero : 4 * (s_exp - (N : ℝ)) / m * L.γ = 0 := by
    dsimp only [m] at hcancel_I ⊢; linear_combination hcancel_I
  have hcoeff_ne : 4 * (s_exp - (N : ℝ)) / m ≠ 0 := div_ne_zero (by linarith) hm_pos.ne'
  exact L.hγ_ne ((mul_eq_zero.mp hdiff_zero).resolve_left hcoeff_ne)

end Tf034Case2
