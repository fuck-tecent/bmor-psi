import Mathlib
import Conjectures.Tfc.Tf023.RieszEstimates

open MeasureTheory Set Filter TF022Prior
open scoped Topology

namespace TfcTf023

set_option maxHeartbeats 600000 in
lemma aligned_pointwise_and_pde {N : ℕ} {α p : ℝ}
    (hN : 1 ≤ N) (hα0 : 0 < α) (hαn : α < min 2 (N : ℝ)) (hp : 2 < p)
    {q : ℕ → ℝ} {u₁ u₂ : ℕ → Euc N → ℝ}
    (hqr : ∀ j, 2 * (N : ℝ) * p / ((N : ℝ) + α) < q j)
    (hq_lim : Tendsto q atTop (𝓝 (2 * (N : ℝ) * p / ((N : ℝ) + α))))
    (D : AlignedData N α p q u₁ u₂) :
    (∀ x : Euc N, x ≠ 0 →
      Tendsto (fun j => D.v₁ j ((essSup (u₁ j) volume ^ ((q j - 2 * p) / α)) • x) / essSup (u₁ j) volume)
        atTop (𝓝 ((1 + ‖x‖ ^ (2 : ℕ) / (CriticalScale.bubbleScale N α) ^ (2 : ℕ)) ^ (-((N : ℝ) + α) / (2 * p)))) ∧
      Tendsto (fun j => D.v₂ j (((D.R₂ j / D.R₁ j) * (essSup (u₁ j) volume ^ ((q j - 2 * p) / α))) • x) / essSup (u₁ j) volume)
        atTop (𝓝 ((1 + ‖x‖ ^ (2 : ℕ) / (CriticalScale.bubbleScale N α) ^ (2 : ℕ)) ^ (-((N : ℝ) + α) / (2 * p))))) ∧
    (∀ x : Euc N,
      (1 + ‖x‖ ^ (2 : ℕ) / (CriticalScale.bubbleScale N α) ^ (2 : ℕ)) ^ (-((N : ℝ) - α) / 2) =
      ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) *
        (1 + ‖y‖ ^ (2 : ℕ) / (CriticalScale.bubbleScale N α) ^ (2 : ℕ)) ^ (-((N : ℝ) + α) / 2)) := by
  let r := 2 * (N : ℝ) * p / ((N : ℝ) + α)
  let m := (N : ℝ) - α
  let a₀ := CriticalScale.bubbleScale N α
  let c := TfcTf000.rieszConstant N α
  let v₀ : Euc N → ℝ := fun x => (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-m / 2)
  let w₀ : Euc N → ℝ := fun x => (1 + ‖x‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-((N : ℝ) + α) / (2 * p))
  let e₁ : Euc N := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hαN : α < (N : ℝ) := hαn.trans_le (min_le_right _ _)
  have hm_pos : 0 < m := sub_pos.mpr hαN
  have hNa_pos : 0 < (N : ℝ) + α := by linarith
  have hpr : p < r := by dsimp only [r]; rw [lt_div_iff₀ hNa_pos]; nlinarith
  have hr2 : 2 < r := hp.trans hpr
  have h2pr : 0 < 2 * p - r := by
    have : 2 * p - r = 2 * α * p / ((N : ℝ) + α) := by dsimp only [r]; field_simp [hNa_pos.ne']; ring
    rw [this]; positivity
  have hCgam_pos : 0 < Real.Gamma (m / 2) / ((2 : ℝ) ^ α * Real.Gamma (((N : ℝ) + α) / 2)) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by linarith)))
  have ha₀_pos : 0 < a₀ := Real.rpow_pos_of_pos hCgam_pos _
  have hc_pos : 0 < c := by
    unfold c TfcTf000.rieszConstant
    exact div_pos (Real.Gamma_pos_of_pos (by linarith))
      (mul_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.rpow_pos_of_pos two_pos _))
        (Real.Gamma_pos_of_pos (by linarith)))
  -- Shorthands for the aligned sequences
  let M₁ : ℕ → ℝ := fun j => essSup (u₁ j) volume
  let ℓ₁ : ℕ → ℝ := fun j => (M₁ j) ^ ((q j - 2 * p) / α)
  let lam : ℕ → ℝ := fun j => D.R₂ j / D.R₁ j
  let ρ : ℕ → ℝ := fun j => D.R₁ j / ℓ₁ j
  let μ : ℕ → ℝ := fun j => (M₁ j) ^ (2 - q j)
  let w₁ : ℕ → Euc N → ℝ := fun j y => D.v₁ j (ℓ₁ j • y) / M₁ j
  let w₂ : ℕ → Euc N → ℝ := fun j y => D.v₂ j ((lam j * ℓ₁ j) • y) / M₁ j
  let V₁ : ℕ → Euc N → ℝ := fun j y => TfcTf000.potential ⟨N, α, p, q j⟩ (w₁ j) y
  let V₂ : ℕ → Euc N → ℝ := fun j y => TfcTf000.potential ⟨N, α, p, q j⟩ (w₂ j) y
  let Φ₁ : ℕ → Euc N → ℝ := V₁
  let Φ₂ : ℕ → Euc N → ℝ := fun j y => (lam j) ^ α * V₂ j y
  let ΔΦ : ℕ → Euc N → ℝ := fun j y => Φ₁ j y - Φ₂ j y
  have hlam_pos : ∀ j, 0 < lam j := fun j => div_pos (D.hW₂ j).2.2.2.1 (D.hW₁ j).2.2.2.1
  have hℓ₁_pos : ∀ j, 0 < ℓ₁ j := fun j => Real.rpow_pos_of_pos (D.hM₁_pos j) _
  have hρ_pos : ∀ j, 0 < ρ j := fun j => div_pos (D.hW₁ j).2.2.2.1 (hℓ₁_pos j)
  have hμ_pos : ∀ j, 0 < μ j := fun j => Real.rpow_pos_of_pos (D.hM₁_pos j) _
  have hμ_lim : Tendsto μ atTop (𝓝 0) := by
    have h1 : ∀ᶠ j in atTop, μ j ≤ (M₁ j) ^ (2 - r) := by
      filter_upwards [D.hM₁_top.eventually (eventually_ge_atTop (1 : ℝ))] with j hj
      exact Real.rpow_le_rpow_of_exponent_le hj (by linarith [hqr j])
    have h2 : Tendsto (fun j => (M₁ j) ^ (2 - r)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show 0 < r - 2 by linarith)).comp D.hM₁_top |>.congr fun j => by
        dsimp only [Function.comp_def]; congr 1; ring
    exact squeeze_zero' (Eventually.of_forall fun j => (hμ_pos j).le) h1 h2
  have hw₁_nn : ∀ j x, 0 ≤ w₁ j x := fun j x => by
    refine div_nonneg ?_ (D.hM₁_pos j).le
    rcases lt_or_ge ‖ℓ₁ j • x‖ (D.R₁ j) with h | h
    · exact ((D.hW₁ j).2.2.2.2.1 _ h).le
    · rw [(D.hW₁ j).2.2.2.2.2.1 _ h]
  have hw₂_nn : ∀ j x, 0 ≤ w₂ j x := fun j x => by
    refine div_nonneg ?_ (D.hM₁_pos j).le
    rcases lt_or_ge ‖(lam j * ℓ₁ j) • x‖ (D.R₂ j) with h | h
    · exact ((D.hW₂ j).2.2.2.2.1 _ h).le
    · rw [(D.hW₂ j).2.2.2.2.2.1 _ h]
  have hw₁_meas : ∀ j, AEStronglyMeasurable (w₁ j) volume := fun j =>
    ((((D.hW₁ j).2.2.2.2.2.2.1.isSolution.1.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume (hℓ₁_pos j).ne')).aemeasurable.div_const (M₁ j)).aestronglyMeasurable)
  have hw₂_meas : ∀ j, AEStronglyMeasurable (w₂ j) volume := fun j =>
    ((((D.hW₂ j).2.2.2.2.2.2.1.isSolution.1.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume (mul_pos (hlam_pos j) (hℓ₁_pos j)).ne')).aemeasurable.div_const (M₁ j)).aestronglyMeasurable)
  -- Unpack uniform decay envelope from D.hdecay
  obtain ⟨β, C_dec, hβ_gtN, hC_dec, hdec_ev⟩ := D.hdecay
  have hβ_pos : 0 < β := hNpos.trans hβ_gtN
  -- Choose decay exponent γ₀ > N for W_j * h_j
  let γ₀ : ℝ := (N : ℝ) + α * m / (2 * ((N : ℝ) + α))
  have hγ₀_gtN : (N : ℝ) < γ₀ := by dsimp only [γ₀]; linarith [div_pos (mul_pos hα0 hm_pos) (mul_pos two_pos hNa_pos)]
  have hγ_lim_gt : γ₀ < β * (2 * p - r) / p + m := by
    have h1 : (2 * p - r) / p = 2 * α / ((N : ℝ) + α) := by dsimp only [r]; field_simp [hNa_pos.ne', (by linarith : p ≠ 0)]; ring
    have h2 : (N : ℝ) * (2 * α / ((N : ℝ) + α)) + m = (N : ℝ) + α * m / ((N : ℝ) + α) := by
      dsimp only [m]; field_simp [hNa_pos.ne']; ring
    have h3 : (N : ℝ) * (2 * α / ((N : ℝ) + α)) < β * (2 * α / ((N : ℝ) + α)) :=
      mul_lt_mul_of_pos_right hβ_gtN (by positivity)
    rw [mul_div_assoc, h1]
    dsimp only [γ₀]
    have h4 : 0 < α * m / ((N : ℝ) + α) := div_pos (mul_pos hα0 hm_pos) hNa_pos
    have hhalf : α * m / (2 * ((N : ℝ) + α)) = (α * m / ((N : ℝ) + α)) / 2 := by field_simp [hNa_pos.ne']
    linarith
  have hγ_seq_lim : Tendsto (fun j => β * (2 * p - q j) / p + m) atTop (𝓝 (β * (2 * p - r) / p + m)) :=
    (((tendsto_const_nhds.sub hq_lim).const_mul β).div_const p).add tendsto_const_nhds
  -- Pointwise convergence w₁ j x → w₀ x and w₂ j x → w₀ x for all x ≠ 0
  have hw_pt : ∀ x : Euc N, x ≠ 0 →
      Tendsto (fun j => w₁ j x) atTop (𝓝 (w₀ x)) ∧ Tendsto (fun j => w₂ j x) atTop (𝓝 (w₀ x)) := by
    intro x hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hv₀x : 0 < v₀ x := Real.rpow_pos_of_pos (by positivity) _
    have hΦ₁_pt : Tendsto (fun j => Φ₁ j x) atTop (𝓝 (v₀ x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (D.hV₁_lim ε hε)
      refine ⟨N₀, fun j hj => ?_⟩
      have h := hN₀ j hj x
      have hge1 : 1 ≤ (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) := Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) (by positivity)
      rw [Real.dist_eq]
      nlinarith [abs_nonneg (Φ₁ j x - v₀ x)]
    have hΦ₂_pt : Tendsto (fun j => Φ₂ j x) atTop (𝓝 (v₀ x)) := by
      have hlam_a : Tendsto (fun j => (lam j) ^ α) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.one_rpow] using
          (Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).tendsto.comp D.hlam_lim
      have hV₂_pt : Tendsto (fun j => V₂ j x) atTop (𝓝 (v₀ x)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (D.hV₂_lim ε hε)
        refine ⟨N₀, fun j hj => ?_⟩
        have h := hN₀ j hj x
        have hge1 : 1 ≤ (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) := Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) (by positivity)
        rw [Real.dist_eq]
        nlinarith [abs_nonneg (V₂ j x - v₀ x)]
      simpa using hlam_a.mul hV₂_pt
    have hsolve_pt : ∀ (w_seq : ℕ → ℝ) (Φ_seq : ℕ → ℝ),
        (∀ᶠ j in atTop, scaledJump p (q j) (μ j) ≤ w_seq j ∧ scaledBoundary p (q j) (μ j) (w_seq j) = Φ_seq j) →
        Tendsto Φ_seq atTop (𝓝 (v₀ x)) → Tendsto w_seq atTop (𝓝 (w₀ x)) := by
      intro w_seq Φ_seq heq_ev hΦ_lim
      -- First lower bound w_seq j away from 0
      let K_b : ℝ := 1 + 2 * (r + 1 - p) / (r * (p - 2))
      have hK_b : 0 < K_b := by
        have : 0 < 2 * (r + 1 - p) / (r * (p - 2)) :=
          div_pos (mul_pos two_pos (by linarith)) (mul_pos (by linarith) (by linarith))
        dsimp only [K_b]; linarith
      have hqp_lim : Tendsto (fun j => (w_seq j) ^ (q j - p)) atTop (𝓝 (v₀ x)) := by
        have hμ_term : Tendsto (fun j => μ j * (w_seq j) ^ (2 - p)) atTop (𝓝 0) := by
          have hbd_ev : ∀ᶠ j in atTop, 0 ≤ μ j * (w_seq j) ^ (2 - p) ∧
              μ j * (w_seq j) ^ (2 - p) ≤ μ j * (min (v₀ x / (2 * K_b)) 1) ^ ((2 - p) / (r - p)) := by
            filter_upwards [heq_ev, hΦ_lim.eventually (Ioi_mem_nhds (half_lt_self hv₀x)),
              hq_lim.eventually (Iio_mem_nhds (lt_add_one r))] with j ⟨hge, hbeq⟩ hΦ_half hq_lt
            have hpq : p < q j := hpr.trans (hqr j)
            have hw_pos : 0 < w_seq j := (scaledJump_pos hp hpq (hμ_pos j)).trans_le hge
            have hle_b := scaledBoundary_le_rpow hp hpq (hμ_pos j) hge
            rw [hbeq] at hle_b
            have hcoeff_le : 1 + 2 * (q j - p) / (q j * (p - 2)) ≤ K_b := by
              dsimp only [K_b]
              have : 2 * (q j - p) / (q j * (p - 2)) ≤ 2 * (r + 1 - p) / (r * (p - 2)) := by
                refine div_le_div₀ (by linarith) (by linarith) (mul_pos (by linarith) (by linarith)) ?_
                exact mul_le_mul_of_nonneg_right (hqr j).le (by linarith)
              linarith
            have hwp_ge : v₀ x / (2 * K_b) ≤ (w_seq j) ^ (q j - p) := by
              rw [div_le_iff₀ (mul_pos two_pos hK_b)]
              have : v₀ x / 2 ≤ K_b * (w_seq j) ^ (q j - p) :=
                hΦ_half.le.trans (hle_b.trans (mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_nonneg hw_pos.le _)))
              linarith
            have hmin_pos : 0 < min (v₀ x / (2 * K_b)) 1 := lt_min (by positivity) zero_lt_one
            have hmin_le1 : min (v₀ x / (2 * K_b)) 1 ≤ 1 := min_le_right _ _
            have hw_ge_min : (min (v₀ x / (2 * K_b)) 1) ^ (1 / (r - p)) ≤ w_seq j := by
              have h1 : (min (v₀ x / (2 * K_b)) 1) ≤ (w_seq j) ^ (q j - p) := (min_le_left _ _).trans hwp_ge
              have h2 := Real.rpow_le_rpow hmin_pos.le h1 (inv_nonneg.mpr (sub_pos.mpr hpq).le)
              rw [← Real.rpow_mul hw_pos.le, mul_inv_cancel₀ (sub_pos.mpr hpq).ne', Real.rpow_one] at h2
              have h3 : (min (v₀ x / (2 * K_b)) 1) ^ (1 / (r - p)) ≤ (min (v₀ x / (2 * K_b)) 1) ^ (q j - p)⁻¹ := by
                rw [one_div]
                exact Real.rpow_le_rpow_of_exponent_ge hmin_pos hmin_le1
                  (inv_anti₀ (sub_pos.mpr hpr) (by linarith [hqr j]))
              exact h3.trans h2
            refine ⟨mul_nonneg (hμ_pos j).le (Real.rpow_nonneg hw_pos.le _), ?_⟩
            refine mul_le_mul_of_nonneg_left ?_ (hμ_pos j).le
            have h4 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hmin_pos _) hw_ge_min (by linarith : 2 - p ≤ 0)
            rw [← Real.rpow_mul hmin_pos.le, one_div_mul_eq_div] at h4
            exact h4
          exact squeeze_zero' (hbd_ev.mono fun _ h => h.1) (hbd_ev.mono fun _ h => h.2)
            (by simpa using hμ_lim.mul_const ((min (v₀ x / (2 * K_b)) 1) ^ ((2 - p) / (r - p))))
        have hdiff := hΦ_lim.sub hμ_term
        rw [sub_zero] at hdiff
        refine hdiff.congr' ?_
        filter_upwards [heq_ev] with j ⟨_, hbeq⟩
        unfold scaledBoundary at hbeq; linarith
      have hinv_exp : Tendsto (fun j => (q j - p)⁻¹) atTop (𝓝 ((r - p)⁻¹)) :=
        (hq_lim.sub tendsto_const_nhds).inv₀ (sub_pos.mpr hpr).ne'
      have hpow := Filter.Tendsto.rpow hqp_lim hinv_exp (Or.inl hv₀x.ne')
      have hw₀_eq : (v₀ x) ^ (r - p)⁻¹ = w₀ x := by
        dsimp only [v₀, w₀]
        rw [← Real.rpow_mul (by positivity)]
        congr 1
        have hrp : r - p = m * p / ((N : ℝ) + α) := by dsimp only [r, m]; field_simp [hNa_pos.ne']; ring
        rw [hrp]
        field_simp [hNa_pos.ne', hm_pos.ne', (by linarith : p ≠ 0)]
      rw [hw₀_eq] at hpow
      refine hpow.congr' ?_
      filter_upwards [heq_ev] with j ⟨hge, _⟩
      have hpq : p < q j := hpr.trans (hqr j)
      have hw_pos : 0 < w_seq j := (scaledJump_pos hp hpq (hμ_pos j)).trans_le hge
      rw [← Real.rpow_mul hw_pos.le, mul_inv_cancel₀ (sub_pos.mpr hpq).ne', Real.rpow_one]
    have hev_in : ∀ᶠ j in atTop, ‖x‖ < ρ j := D.hrho_top.eventually (eventually_gt_atTop ‖x‖)
    refine ⟨hsolve_pt (fun j => w₁ j x) (fun j => Φ₁ j x) ?_ hΦ₁_pt,
      hsolve_pt (fun j => w₂ j x) (fun j => Φ₂ j x) ?_ hΦ₂_pt⟩
    · filter_upwards [hev_in] with j hj
      have h := (aligned_equations hN hα0 hp D j).1 x hx_pos hj
      exact ⟨h.1, h.2.2.1⟩
    · filter_upwards [hev_in] with j hj
      have h := (aligned_equations hN hα0 hp D j).1 x hx_pos hj
      exact ⟨h.2.1, h.2.2.2⟩
  -- Deduce the critical bubble PDE: v₀ x = ∫ y, rieszKernel(x - y) * (w₀ y)^p
  have hbubble_pde : ∀ x : Euc N,
      v₀ x = ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) *
        (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-((N : ℝ) + α) / 2) := by
    intro x
    have hV₁_x : Tendsto (fun j => V₁ j x) atTop (𝓝 (v₀ x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (D.hV₁_lim ε hε)
      refine ⟨N₀, fun j hj => ?_⟩
      have h := hN₀ j hj x
      have hge1 : 1 ≤ (1 + ‖x‖ ^ (2 : ℕ)) ^ (m / 2) := Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) (by positivity)
      rw [Real.dist_eq]; nlinarith [abs_nonneg (V₁ j x - v₀ x)]
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hdec_ev
    have hdom_bd : ∀ j ≥ j₀, ∀ y : Euc N,
        |(w₁ j y) ^ p| ≤ (C_dec * (2 : ℝ) ^ (β / 2)) * (1 + ‖y‖) ^ (-β) := by
      intro j hj y
      rw [abs_of_nonneg (Real.rpow_nonneg (hw₁_nn j y) p)]
      have h1 := (hj₀ j hj y).1
      have h2y : ((1 : ℝ) / 2) * (1 + ‖y‖) ^ (2 : ℕ) ≤ 1 + ‖y‖ ^ (2 : ℕ) := by
        nlinarith [sq_nonneg (1 - ‖y‖)]
      have hpow : (1 + ‖y‖ ^ (2 : ℕ)) ^ (-β / 2) ≤ (2 : ℝ) ^ (β / 2) * (1 + ‖y‖) ^ (-β) := by
        have hs := Real.rpow_le_rpow_of_nonpos (by positivity) h2y (by linarith : -β / 2 ≤ 0)
        rw [Real.mul_rpow (by norm_num) (by positivity)] at hs
        have h2p : ((1 : ℝ) / 2) ^ (-β / 2) = (2 : ℝ) ^ (β / 2) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
        have h1y : ((1 + ‖y‖) ^ (2 : ℕ)) ^ (-β / 2) = (1 + ‖y‖) ^ (-β) := by
          rw [← Real.rpow_natCast (1 + ‖y‖) 2, ← Real.rpow_mul (by positivity)]; congr 1; ring
        rwa [h2p, h1y] at hs
      calc (w₁ j y) ^ p ≤ C_dec * (1 + ‖y‖ ^ (2 : ℕ)) ^ (-β / 2) := h1
        _ ≤ C_dec * ((2 : ℝ) ^ (β / 2) * (1 + ‖y‖) ^ (-β)) := mul_le_mul_of_nonneg_left hpow hC_dec.le
        _ = (C_dec * (2 : ℝ) ^ (β / 2)) * (1 + ‖y‖) ^ (-β) := by ring
    have hV₁_dom : Tendsto (fun n => V₁ (n + j₀) x) atTop
        (𝓝 (∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) *
          (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-((N : ℝ) + α) / 2))) := by
      have hV₁_rew : ∀ n, V₁ (n + j₀) x = ∫ y : Euc N, TfcTf000.rieszKernel N α (x - y) * (w₁ (n + j₀) y) ^ p := by
        intro n; unfold V₁ TfcTf000.potential TfcTf000.lebesgue TfcTf000.absPow
        refine integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [abs_of_nonneg (hw₁_nn _ y)])
      simp_rw [hV₁_rew]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun y => TfcTf000.rieszKernel N α (x - y) * ((C_dec * (2 : ℝ) ^ (β / 2)) * (1 + ‖y‖) ^ (-β))) ?_ ?_ ?_ ?_
      · intro n
        have hk : Measurable (fun z : Euc N => TfcTf000.rieszKernel N α z) := by
          unfold TfcTf000.rieszKernel TfcTf000.rieszKernelWithOrigin
          exact Measurable.ite isClosed_singleton.measurableSet measurable_const
            (measurable_const.mul (continuous_norm.measurable.pow_const (α - (N : ℝ))))
        exact (hk.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
          ((hw₁_meas (n + j₀)).aemeasurable.pow_const p).aestronglyMeasurable
      · exact integrable_riesz_mul_signed (C := C_dec * (2 : ℝ) ^ (β / 2)) hN hα0 hαN hβ_gtN (by positivity)
          (fun y => (C_dec * (2 : ℝ) ^ (β / 2)) * (1 + ‖y‖) ^ (-β))
          ((continuous_const.mul ((continuous_const.add continuous_norm).rpow_const
            fun y => Or.inl (by dsimp; linarith [norm_nonneg y]))).aestronglyMeasurable)
          (fun y => by rw [abs_of_nonneg (by positivity)]) x
      · intro n
        refine Eventually.of_forall fun y => ?_
        rw [Real.norm_eq_abs, abs_mul]
        have hkn : 0 ≤ TfcTf000.rieszKernel N α (x - y) := by
          unfold TfcTf000.rieszKernel TfcTf000.rieszKernelWithOrigin
          split_ifs
          · exact le_rfl
          · exact mul_nonneg hc_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
        rw [abs_of_nonneg hkn]
        exact mul_le_mul_of_nonneg_left (hdom_bd (n + j₀) (Nat.le_add_left j₀ n) y) hkn
      · let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
        filter_upwards [(volume : Measure (Euc N)).ae_ne (0 : Euc N)] with y hy
        have hwp : Tendsto (fun n => (w₁ (n + j₀) y) ^ p) atTop (𝓝 ((w₀ y) ^ p)) :=
          ((hw_pt y hy).1.comp (tendsto_add_atTop_nat j₀)).rpow_const (Or.inr (by linarith))
        have hw₀p : (w₀ y) ^ p = (1 + ‖y‖ ^ (2 : ℕ) / a₀ ^ (2 : ℕ)) ^ (-((N : ℝ) + α) / 2) := by
          dsimp only [w₀]; rw [← Real.rpow_mul (by positivity)]; congr 1; field_simp [(by linarith : p ≠ 0)]
        rw [← hw₀p]
        exact hwp.const_mul _
    exact tendsto_nhds_unique (hV₁_x.comp (tendsto_add_atTop_nat j₀)) hV₁_dom
  exact ⟨hw_pt, hbubble_pde⟩

end TfcTf023
