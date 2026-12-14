import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7BombieriVinogradov3
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7BilinearBV

/-!
# Bombieri-Vinogradov on `boxW w` in `𝓞 K7`, Part 4a: Grid-Cell Vaughan & Bilinear Decomposition

This helper module proves `bv_boxW_cells_decomposition`, reducing the Bombieri-Vinogradov prime-count
discrepancy over `boxWPrimes w` across the `M0^3` grid cells `gridSubBox (boxWLo w) (boxWHi w) M0 r`
via log-weight removal, `shanks_vaughan_identity`, `typeI_embBox_bv_error`, `shanks_bilinear_bv`
(with Siegel-Walfisz discharged by `embBox_sw_pwt_nonprincipal`), and cell-boundary/prime-power bounds.
-/

open NumberField Finset CMGold
open scoped BigOperators Classical

noncomputable section

namespace Shanks7

private lemma qModMk_eq_iff_dvd_sub_rev {d x w : 𝓞 K7} :
    CMGold.qModMk d x = CMGold.qModMk d w ↔ d ∣ w - x := by
  rw [eq_comm, CMGold.qModMk_eq_iff]

private lemma one_le_kTau_of_ne_zero {z : 𝓞 K7} (hz : z ≠ 0) : (1 : ℝ) ≤ (kTau z : ℝ) := by
  have h1 : (1 : 𝓞 K7) ∈ kDivisors z := mem_kDivisors.2 ⟨hz, isPrimary_one, one_dvd z⟩
  have hpos : 1 ≤ kTau z := Finset.card_pos.2 ⟨1, h1⟩
  exact_mod_cast hpos

set_option maxHeartbeats 8000000 in
lemma bv_boxW_cells_decomposition (m_exp : ℕ) (hm1 : 1 ≤ m_exp) (A_bilin : ℝ) (hA_bilin : 0 < A_bilin) :
    ∃ (B_bilin C_rem C_bilin C_tI C_op C_tp C_sd C_τ40 : ℝ),
      0 < B_bilin ∧ 0 < C_rem ∧ 0 < C_bilin ∧ 0 < C_tI ∧
      0 < C_op ∧ 0 < C_tp ∧ 0 < C_sd ∧ 0 < C_τ40 ∧
      ∀ (w : 𝓞 K7), IsBalancedTP w → 2 ≤ CMGold.nrm w →
        (1024 : ℝ) ≤ (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)) →
        Real.exp (8 * max 8 ((8 : ℝ) ^ B_bilin)) ≤ (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)) →
        ∀ Q : ℕ, 1 ≤ Q →
          (Q : ℝ) ≤ ((CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ))) ^ (3 / (2 : ℝ)) /
            (Real.log ((CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)))) ^ B_bilin →
          let Xw : ℝ := (CMGold.nrm w : ℝ)
          let S : ℝ := Xw ^ (1 / (3 : ℝ))
          let M0 : ℕ := ⌈(Real.log S) ^ m_exp⌉₊
          let U_cut : ℕ := ⌊S ^ (1 / (2 : ℝ))⌋₊
          let V_cut : ℕ := ⌊S ^ (1 / (2 : ℝ))⌋₊
          let V_hi : ℕ := ⌊(1 + 7 / (M0 : ℝ)) * (V_cut : ℝ)⌋₊
          ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
              |(((boxWPrimes w).filter (fun p => d ∣ w - p)).card : ℝ) -
                ((boxWPrimes w).card : ℝ) / (kPhi d : ℝ)| ≤
            (2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 4 +
            2 * ((5 / ((M0 : ℝ) * Real.log S)) *
              (C_rem * Xw * (Real.log Xw + 1) ^ 2 *
                ((Real.log Xw + 1) ^ 2 + (Real.log (Q : ℝ) + 1) ^ 2))) +
            (M0 : ℝ) ^ 3 * (C_bilin * Xw / (Real.log S) ^ A_bilin) +
            (M0 : ℝ) ^ 3 *
              (8 * C_tI * c_hi_boxW ^ 2 * Real.log S *
                ((Q : ℝ) * S + S ^ 2 * (Q : ℝ) ^ (1 / (3 : ℝ)) * S ^ (1 / (3 : ℝ)) +
                  (S + S ^ 2 * S ^ (1 / (3 : ℝ))) * (Real.log (Q : ℝ) + 1) ^ 4)) +
            (M0 : ℝ) ^ 3 *
              (C_op * Xw ^ (1 / (2 : ℝ)) * (Real.log Xw + 1) ^ 2 *
                (Xw ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2)) +
            (M0 : ℝ) ^ 3 *
              (C_tp * (Xw ^ (81 / (80 : ℝ)) / Real.sqrt (V_cut : ℝ)) *
                (Real.log Xw + 1) ^ 2 *
                (Xw ^ (1 / (80 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2)) +
            (M0 : ℝ) ^ 3 *
              (16 * C_sd * (1 + 7 * C_τ40 + C_τ40 ^ 2) * Real.log S *
                Xw ^ (2 / (3 : ℝ)) * Xw ^ (1 / (20 : ℝ)) *
                (Xw ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2)) +
            (1 / Real.log S) *
              ∑ d ∈ (kPrimaryBall Q).filter (fun d => IsCoprime w d),
                ((∑ z ∈ (boxW w).filter (fun z => d ∣ w - z), kStraddleTerm U_cut V_cut V_hi z) +
                  ((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ boxW w, kStraddleTerm U_cut V_cut V_hi z) := by
  have hcmin := cmin7_pos
  have hcmax : 0 < cmax7 := zero_lt_one.trans_le one_le_cmax7
  have hlo := c_lo_boxW_pos
  have hhi := one_le_c_hi_boxW
  let K_cap : ℝ := 2 * c_hi_boxW / cmin7 + 1
  have hK_cap_ge1 : 1 ≤ K_cap := by
    dsimp [K_cap]
    have : 0 ≤ 2 * c_hi_boxW / cmin7 := by positivity
    linarith
  let C_β : ℝ := 3 * Real.log K_cap + 3
  have hC_β_ge1 : 1 ≤ C_β := by
    dsimp [C_β]
    have := Real.log_nonneg hK_cap_ge1
    linarith
  obtain ⟨B_bilin, E_bilin, hB_pos, hE_pos, h_bilin_gen⟩ :=
    shanks_bilinear_bv A_bilin (1 / (8 : ℝ)) c_lo_boxW c_hi_boxW 1 C_β
      hA_bilin (by norm_num) (by norm_num) hlo hhi le_rfl hC_β_ge1
  let c_lo_sw : ℝ := c_lo_boxW / (2 * cmax7)
  let c_hi_sw : ℝ := max 1 (2 * c_hi_boxW / cmin7)
  have hlo_sw : 0 < c_lo_sw := by dsimp [c_lo_sw]; positivity
  have hhi_sw : 1 ≤ c_hi_sw := le_max_left 1 _
  obtain ⟨C_sw0, hC_sw0, hsw_pwt⟩ :=
    embBox_sw_pwt_nonprincipal hlo_sw hhi_sw E_bilin (B_bilin + 1) hE_pos (by linarith)
  let C_sw : ℝ := max 1 (C_sw0 * (8 : ℝ) ^ E_bilin)
  have hC_sw_ge1 : 1 ≤ C_sw := le_max_left 1 _
  obtain ⟨C_bilin, hC_bilin, h_bilin⟩ := h_bilin_gen C_sw hC_sw_ge1
  obtain ⟨C_tI, hC_tI, htypeI⟩ := typeI_embBox_bv_error
  obtain ⟨C_sd, hC_sd, hsdiff⟩ := cell_sdiff_bv_bound
  obtain ⟨C_op, hC_op, houter_pwt⟩ := embBox_pwt_sub_wt_bv_bound
  obtain ⟨C_tp, hC_tp, htypeII_pwt⟩ := typeII_pwt_sub_wt_bv_bound
  obtain ⟨C_rem, hC_rem, hkTau_rem⟩ := boxW_kTau_rem_bv_bound
  obtain ⟨C_τ40, hC_τ40_1, htau40⟩ := kTau_le_rpow (1 / (40 : ℝ)) (by norm_num)
  have hC_τ40 : 0 < C_τ40 := zero_lt_one.trans_le hC_τ40_1
  refine ⟨B_bilin, C_rem, C_bilin, C_tI, C_op, C_tp, C_sd, C_τ40,
    hB_pos, hC_rem, hC_bilin, hC_tI, hC_op, hC_tp, hC_sd, hC_τ40, ?_⟩
  intro w hw hnw2 hS_ge1024 hS_sw_le Q hQ hQ_le_S
  let Xw : ℝ := (CMGold.nrm w : ℝ)
  have hXw_ge2 : 2 ≤ Xw := by dsimp [Xw]; exact_mod_cast hnw2
  have hXw_pos : 0 < Xw := by linarith
  let S : ℝ := Xw ^ (1 / (3 : ℝ))
  have hS3 : S ^ 3 = Xw := cube_rpow_one_third hXw_pos.le
  have hS_ge2 : (2 : ℝ) ≤ S := by change (2 : ℝ) ≤ (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)); linarith
  have hS_pos : 0 < S := by linarith
  have hlogS_ge64 : (64 : ℝ) ≤ Real.log S := by
    have h1 : (8 * max 8 ((8 : ℝ) ^ B_bilin)) ≤ Real.log S := by
      have h := Real.log_le_log (Real.exp_pos _) hS_sw_le
      rwa [Real.log_exp] at h
    have h2 : (8 : ℝ) ≤ max 8 ((8 : ℝ) ^ B_bilin) := le_max_left _ _
    linarith
  have hlogS_ge1 : 1 ≤ Real.log S := by linarith
  have hlogS_pos : 0 < Real.log S := by linarith
  have hlogX_eq : Real.log Xw = 3 * Real.log S := by
    rw [← hS3, Real.log_pow]; push_cast; rfl
  have hQ_le_S32 : (Q : ℝ) ≤ S ^ (3 / (2 : ℝ)) := by
    have h1 : (Q : ℝ) ≤ S ^ (3 / (2 : ℝ)) / (Real.log S) ^ B_bilin := hQ_le_S
    exact h1.trans (div_le_self (by positivity) (Real.one_le_rpow hlogS_ge1 hB_pos.le))
  have hlogQ_le : Real.log (Q : ℝ) + 1 ≤ 3 * Real.log S := by
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    have h1 := Real.log_le_log hQ_pos hQ_le_S32
    rw [Real.log_rpow hS_pos] at h1
    linarith
  have hlogXw1_le : Real.log Xw + 1 ≤ 4 * Real.log S := by linarith
  let M0 : ℕ := ⌈(Real.log S) ^ m_exp⌉₊
  have hM0_ge_pow : (Real.log S) ^ m_exp ≤ (M0 : ℝ) := Nat.le_ceil _
  have hM0_ge64 : (64 : ℝ) ≤ (M0 : ℝ) := by
    have hp : (Real.log S) ^ 1 ≤ (Real.log S) ^ m_exp := pow_le_pow_right₀ hlogS_ge1 hm1
    rw [pow_one] at hp
    exact (hlogS_ge64.trans hp).trans hM0_ge_pow
  have hM0_1 : 1 ≤ M0 := by
    have : (1 : ℝ) ≤ (M0 : ℝ) := by linarith
    exact_mod_cast this
  have hM0_pos : (0 : ℝ) < (M0 : ℝ) := by exact_mod_cast hM0_1
  let U_cut : ℕ := ⌊S ^ (1 / (2 : ℝ))⌋₊
  let V_cut : ℕ := ⌊S ^ (1 / (2 : ℝ))⌋₊
  have hS12_ge32 : (32 : ℝ) ≤ S ^ (1 / (2 : ℝ)) := by
    have h32 : (32 : ℝ) = (1024 : ℝ) ^ (1 / (2 : ℝ)) := by
      rw [← Real.sqrt_eq_rpow, show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h32]
    exact Real.rpow_le_rpow (by norm_num) hS_ge1024 (by norm_num)
  have hU_le_S12 : (U_cut : ℝ) ≤ S ^ (1 / (2 : ℝ)) := Nat.floor_le (by positivity)
  have hS12_lt_U1 : S ^ (1 / (2 : ℝ)) < (U_cut : ℝ) + 1 := Nat.lt_floor_add_one _
  have hU_ge31 : (31 : ℝ) ≤ (U_cut : ℝ) := by linarith
  have hU_ge2 : 2 ≤ U_cut := by
    have : (2 : ℝ) ≤ (U_cut : ℝ) := by linarith
    exact_mod_cast this
  have hU_ge1 : 1 ≤ U_cut := by omega
  have hV_ge2 : 2 ≤ V_cut := hU_ge2
  have hV_ge1 : 1 ≤ V_cut := hU_ge1
  have hV_ge_half : (1 / 2 : ℝ) * S ^ (1 / (2 : ℝ)) ≤ (V_cut : ℝ) := by
    change (1 / 2 : ℝ) * S ^ (1 / (2 : ℝ)) ≤ (U_cut : ℝ)
    linarith
  let V_hi : ℕ := ⌊(1 + 7 / (M0 : ℝ)) * (V_cut : ℝ)⌋₊
  -- Truncated `β_pwt` and SW discharge for `shanks_bilinear_bv`
  let β_S : 𝓞 K7 → ℂ := fun k =>
    if (CMGold.nrm k : ℝ) ≤ (K_cap * S) ^ 3 then (CMGold.pwt k : ℂ) else 0
  have hβ_bd : ∀ k, ‖β_S k‖ ≤ C_β * (Real.log S + 1) := by
    intro k
    dsimp [β_S]
    by_cases hcap : (CMGold.nrm k : ℝ) ≤ (K_cap * S) ^ 3
    · rw [ite_eq_left hcap, Complex.norm_real, Real.norm_eq_abs]
      by_cases hpk : Prime k
      · have hnk_pos : (0 : ℝ) < (CMGold.nrm k : ℝ) :=
          by exact_mod_cast (nrm_pos_iff k).2 hpk.ne_zero
        have hpwt_nn : 0 ≤ CMGold.pwt k := by
          unfold CMGold.pwt; rw [ite_eq_left hpk]; exact Real.log_natCast_nonneg _
        rw [abs_of_nonneg hpwt_nn]
        unfold CMGold.pwt; rw [ite_eq_left hpk]
        have h1 := Real.log_le_log hnk_pos hcap
        rw [Real.log_pow, Real.log_mul (by linarith) hS_pos.ne'] at h1
        push_cast at h1
        dsimp [C_β]
        have hlogK_nn := Real.log_nonneg hK_cap_ge1
        nlinarith only [h1, hlogK_nn, hlogS_pos]
      · unfold CMGold.pwt; rw [ite_eq_right hpk, abs_zero]
        have : 0 ≤ C_β := by linarith
        positivity
    · rw [ite_eq_right hcap, norm_zero]
      have : 0 ≤ C_β := by linarith
      positivity
  have hβ_prime : ∀ k, β_S k ≠ 0 → Prime k := by
    intro k hk
    dsimp [β_S] at hk
    by_contra hnp
    apply hk
    by_cases hcap : (CMGold.nrm k : ℝ) ≤ (K_cap * S) ^ 3
    · rw [ite_eq_left hcap]; unfold CMGold.pwt; rw [ite_eq_right hnp, Complex.ofReal_zero]
    · rw [ite_eq_right hcap]
  have hβ_sw :
      ∀ S' : ℝ, S ^ (1 / (8 : ℝ)) ≤ S' → S' ≤ S → ∀ L' U' : InfinitePlace K7 → ℝ,
        (∀ v, c_lo_boxW / (2 * cmax7) * S' ≤ L' v ∧ L' v ≤ U' v ∧ U' v < 2 * L' v ∧
          U' v ≤ (2 * c_hi_boxW / cmin7) * S') →
        ∀ c : 𝓞 K7, c ≠ 0 → (CMGold.nrm c : ℝ) ≤ (Real.log S) ^ B_bilin →
        ∀ χ : CMGold.QChar c, χ ≠ 1 →
          ‖∑ k ∈ embBox L' U', β_S k * CMGold.qCharEval χ k‖ ≤
            C_sw * S' ^ 3 / (Real.log S) ^ E_bilin := by
    intro S' hS'_lo hS'_hi L' U' hLU' c hc0 hc_le χ hχ
    have hlog_S18 : max 8 ((8 : ℝ) ^ B_bilin) ≤ Real.log (S ^ (1 / (8 : ℝ))) := by
      rw [Real.log_rpow hS_pos]
      have h1 : 8 * max 8 ((8 : ℝ) ^ B_bilin) ≤ Real.log S := by
        have h := Real.log_le_log (Real.exp_pos _) hS_sw_le
        rwa [Real.log_exp] at h
      linarith
    have hS18_pos : 0 < S ^ (1 / (8 : ℝ)) := Real.rpow_pos_of_pos hS_pos _
    have hlogS'_ge : max 8 ((8 : ℝ) ^ B_bilin) ≤ Real.log S' :=
      hlog_S18.trans (Real.log_le_log hS18_pos hS'_lo)
    have hS'_ge2 : 2 ≤ S' := by
      have h8 : (8 : ℝ) ≤ Real.log S' := (le_max_left _ _).trans hlogS'_ge
      have hexp2 : (2 : ℝ) ≤ Real.exp 8 := by
        have := Real.add_one_le_exp (8 : ℝ); linarith
      have hS'_pos : 0 < S' := hS18_pos.trans_le hS'_lo
      have hexp_le : Real.exp 8 ≤ S' := by
        rw [← Real.exp_log hS'_pos]
        exact Real.exp_le_exp.2 h8
      exact hexp2.trans hexp_le
    have hlogS'_pos : 0 < Real.log S' :=
      (by norm_num : (0 : ℝ) < 8).trans_le ((le_max_left _ _).trans hlogS'_ge)
    have hlogS'_ge_8 : (1 / 8 : ℝ) * Real.log S ≤ Real.log S' := by
      have h := Real.log_le_log hS18_pos hS'_lo
      rwa [Real.log_rpow hS_pos] at h
    have hc_le_S' : (CMGold.nrm c : ℝ) ≤ (Real.log S') ^ (B_bilin + 1) := by
      have h1 : (Real.log S) ^ B_bilin ≤ (8 * Real.log S') ^ B_bilin :=
        Real.rpow_le_rpow hlogS_pos.le (by linarith only [hlogS'_ge_8]) hB_pos.le
      rw [Real.mul_rpow (by norm_num) hlogS'_pos.le] at h1
      have h2 : (8 : ℝ) ^ B_bilin ≤ Real.log S' := (le_max_right _ _).trans hlogS'_ge
      calc (CMGold.nrm c : ℝ)
          ≤ (Real.log S) ^ B_bilin := hc_le
        _ ≤ (8 : ℝ) ^ B_bilin * (Real.log S') ^ B_bilin := h1
        _ ≤ Real.log S' * (Real.log S') ^ B_bilin :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (Real.log S') ^ (B_bilin + 1) := by
            have h1r : Real.log S' * (Real.log S') ^ B_bilin =
                (Real.log S') ^ (1 : ℝ) * (Real.log S') ^ B_bilin := by
              rw [Real.rpow_one]
            rw [h1r, ← Real.rpow_add hlogS'_pos]
            congr 1; ring
    have hLU'_sw : ∀ v, c_lo_sw * S' ≤ L' v ∧ L' v ≤ U' v ∧ U' v ≤ c_hi_sw * S' := fun v =>
      ⟨(hLU' v).1, (hLU' v).2.1,
        (hLU' v).2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by linarith))⟩
    have hcongr : ∑ k ∈ embBox L' U', β_S k * CMGold.qCharEval χ k =
        ∑ k ∈ embBox L' U', (CMGold.pwt k : ℂ) * CMGold.qCharEval χ k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hL'_pos : ∀ v, 0 < L' v := fun v =>
        (mul_pos hlo_sw (by linarith)).trans_le (hLU' v).1
      have hnk_hi := (embBox_nrm_bounds hL'_pos hk).2
      have hprod_le : ∏ v : InfinitePlace K7, U' v ≤ (K_cap * S) ^ 3 := by
        rw [← prod_const_infinitePlace]
        refine Finset.prod_le_prod₀ (fun v _ => (hL'_pos v).le.trans (hLU' v).2.1) (fun v _ => ?_)
        calc U' v ≤ (2 * c_hi_boxW / cmin7) * S' := (hLU' v).2.2.2
          _ ≤ (2 * c_hi_boxW / cmin7) * S :=
              mul_le_mul_of_nonneg_left hS'_hi (by positivity)
          _ ≤ K_cap * S := by dsimp [K_cap]; linarith
      dsimp [β_S]
      rw [ite_eq_left (hnk_hi.trans hprod_le)]
    rw [hcongr]
    have hsw_val := hsw_pwt hS'_ge2 hLU'_sw hc0 hc_le_S' χ hχ
    have hlog_pow_E : (Real.log S / 8) ^ E_bilin ≤ (Real.log S') ^ E_bilin :=
      Real.rpow_le_rpow (by positivity) (by linarith only [hlogS'_ge_8]) hE_pos.le
    calc ‖∑ k ∈ embBox L' U', (CMGold.pwt k : ℂ) * CMGold.qCharEval χ k‖
        ≤ C_sw0 * S' ^ 3 / (Real.log S') ^ E_bilin := hsw_val
      _ ≤ C_sw0 * S' ^ 3 / (Real.log S / 8) ^ E_bilin :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_pow_E
      _ = (C_sw0 * (8 : ℝ) ^ E_bilin) * S' ^ 3 / (Real.log S) ^ E_bilin := by
          rw [Real.div_rpow hlogS_pos.le (by norm_num), div_div_eq_mul_div]
          ring
      _ ≤ C_sw * S' ^ 3 / (Real.log S) ^ E_bilin :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)) (by positivity)
  -- Step 1: Reduce prime count on `boxWPrimes w` to `(1 / Real.log N_r) * pwt` over `gridSubBox` cells
  let D_Q := (kPrimaryBall Q).filter (fun d => IsCoprime w d)
  let B_cell (r : InfinitePlace K7 → ℕ) := gridSubBox (boxWLo w) (boxWHi w) M0 r
  let L_cell (r : InfinitePlace K7 → ℕ) := gridLo (boxWLo w) (boxWHi w) M0 r
  let U_cell (r : InfinitePlace K7 → ℕ) := gridHi (boxWLo w) (boxWHi w) M0 r
  let N_cell (r : InfinitePlace K7 → ℕ) : ℝ := ∏ v : InfinitePlace K7, L_cell r v
  have hLU_boxW : ∀ v, boxWLo w v ≤ boxWHi w v := fun v => (boxW_coord_bounds hw v).2.1
  have hbiU : (gridIdx M0).biUnion B_cell = boxW w := biUnion_gridSubBox hLU_boxW hM0_1
  have hdisj : Set.PairwiseDisjoint (↑(gridIdx M0) : Set (InfinitePlace K7 → ℕ)) B_cell :=
    pairwiseDisjoint_gridSubBox hLU_boxW hM0_1
  have hlogNr_ge : ∀ r ∈ gridIdx M0, (3 / 2 : ℝ) * Real.log S ≤ Real.log (N_cell r) := by
    intro r hr
    have hNr_lo := (grid_boxW_nrm_bounds hw hM0_1 hr).1
    have h1 : S ^ (3 / (2 : ℝ)) ≤ N_cell r := by
      have hS32 : S ^ (3 : ℝ) = S ^ (3 / (2 : ℝ)) * S ^ (3 / (2 : ℝ)) := by
        rw [← Real.rpow_add hS_pos]; norm_num
      have hS3_eq : S ^ (3 : ℝ) = Xw := by rw [← hS3, ← Real.rpow_natCast]; push_cast; rfl
      have hbig : (10 : ℝ) ≤ S ^ (3 / (2 : ℝ)) := by
        have : (32 : ℝ) ≤ S ^ (1 / (2 : ℝ)) := hS12_ge32
        have : (32 : ℝ) ≤ S ^ (3 / (2 : ℝ)) :=
          this.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
        linarith
      have hfrac : (1 / 10 : ℝ) ≤ (4999 / 10000 : ℝ) ^ 3 := by norm_num
      have h2 : S ^ (3 / (2 : ℝ)) ≤ (4999 / 10000 : ℝ) ^ 3 * Xw := by
        rw [← hS3_eq, hS32]
        have hpos32 : 0 ≤ S ^ (3 / (2 : ℝ)) := by positivity
        nlinarith only [hbig, hfrac, hpos32]
      exact h2.trans hNr_lo
    have h := Real.log_le_log (Real.rpow_pos_of_pos hS_pos _) h1
    rwa [Real.log_rpow hS_pos] at h
  have hlogNr_pos : ∀ r ∈ gridIdx M0, 1 < Real.log (N_cell r) := fun r hr => by
    have := hlogNr_ge r hr
    linarith
  -- Non-coprime prime peel-off + log-weight removal across `B_cell r` (`r ∈ gridIdx M0`)
  have hstep_log_remove :
      ∑ d ∈ D_Q,
          |(((boxWPrimes w).filter (fun p => d ∣ w - p)).card : ℝ) -
            ((boxWPrimes w).card : ℝ) / (kPhi d : ℝ)| ≤
        (2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 4 +
          (5 / ((M0 : ℝ) * Real.log S)) *
            (C_rem * Xw * (Real.log Xw + 1) ^ 2 *
              ((Real.log Xw + 1) ^ 2 + (Real.log (Q : ℝ) + 1) ^ 2)) +
          ∑ r ∈ gridIdx M0, (1 / Real.log (N_cell r)) *
            ∑ d ∈ D_Q,
              |(∑ z ∈ (B_cell r).filter (fun z => d ∣ w - z), CMGold.pwt z) -
                ((1 : ℝ) / (kPhi d : ℝ)) *
                  ∑ z ∈ (B_cell r).filter (fun z => IsCoprime z d), CMGold.pwt z| := by
    have hper_d_split : ∀ d ∈ D_Q,
        |(((boxWPrimes w).filter (fun p => d ∣ w - p)).card : ℝ) -
            ((boxWPrimes w).card : ℝ) / (kPhi d : ℝ)| ≤
          (((boxWPrimes w).filter (fun p => ¬ IsCoprime p d)).card : ℝ) / (kPhi d : ℝ) +
            (5 / ((M0 : ℝ) * Real.log S)) *
              ((∑ z ∈ (boxW w).filter (fun z => d ∣ w - z), (kTau z : ℝ)) +
                ((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ boxW w, (kTau z : ℝ)) +
            ∑ r ∈ gridIdx M0, (1 / Real.log (N_cell r)) *
              |(∑ z ∈ (B_cell r).filter (fun z => d ∣ w - z), CMGold.pwt z) -
                ((1 : ℝ) / (kPhi d : ℝ)) *
                  ∑ z ∈ (B_cell r).filter (fun z => IsCoprime z d), CMGold.pwt z| := by
      intro d hd
      have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_kPrimaryBall.1 (Finset.mem_filter.1 hd).1).1
      have hphi_pos : (0 : ℝ) < (kPhi d : ℝ) := by exact_mod_cast kPhi_pos hd0
      -- Split `boxWPrimes w` into `IsCoprime p d` and `¬ IsCoprime p d`
      have hcard_primes : ((boxWPrimes w).card : ℝ) =
          (((boxWPrimes w).filter (fun p => IsCoprime p d)).card : ℝ) +
            (((boxWPrimes w).filter (fun p => ¬ IsCoprime p d)).card : ℝ) := by
        exact_mod_cast (Finset.card_filter_add_card_filter_not
          (s := boxWPrimes w) (fun p => IsCoprime p d)).symm
      -- Partition across `r ∈ gridIdx M0`
      have hpart_P : ∀ P : 𝓞 K7 → Prop, [DecidablePred P] →
          (((boxWPrimes w).filter P).card : ℝ) =
            ∑ r ∈ gridIdx M0, (((B_cell r).filter (fun z => Prime z ∧ P z)).card : ℝ) := by
        intro P _
        have hset : (boxWPrimes w).filter P =
            (gridIdx M0).biUnion (fun r => (B_cell r).filter (fun z => Prime z ∧ P z)) := by
          ext z
          simp only [boxWPrimes, Finset.mem_filter, Finset.mem_biUnion, ← hbiU]
          exact ⟨fun ⟨⟨⟨r, hr, hzr⟩, hp⟩, hP⟩ => ⟨r, hr, hzr, hp, hP⟩,
            fun ⟨r, hr, hzr, hp, hP⟩ => ⟨⟨⟨r, hr, hzr⟩, hp⟩, hP⟩⟩
        have hdisj_P : Set.PairwiseDisjoint (↑(gridIdx M0) : Set (InfinitePlace K7 → ℕ))
            (fun r => (B_cell r).filter (fun z => Prime z ∧ P z)) := fun r1 hr1 r2 hr2 hne =>
          (hdisj hr1 hr2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        rw [hset, Finset.card_biUnion hdisj_P, Nat.cast_sum]
      have hpart_kTau : ∀ P : 𝓞 K7 → Prop, [DecidablePred P] →
          ∑ r ∈ gridIdx M0, ∑ z ∈ (B_cell r).filter P, (kTau z : ℝ) =
            ∑ z ∈ (boxW w).filter P, (kTau z : ℝ) := by
        intro P _
        have hset : (boxW w).filter P = (gridIdx M0).biUnion (fun r => (B_cell r).filter P) := by
          ext z; simp only [Finset.mem_filter, Finset.mem_biUnion, ← hbiU]
          exact ⟨fun ⟨⟨r, hr, hzr⟩, hP⟩ => ⟨r, hr, hzr, hP⟩,
            fun ⟨r, hr, hzr, hP⟩ => ⟨⟨r, hr, hzr⟩, hP⟩⟩
        have hdisj_P : Set.PairwiseDisjoint (↑(gridIdx M0) : Set (InfinitePlace K7 → ℕ))
            (fun r => (B_cell r).filter P) := fun r1 hr1 r2 hr2 hne =>
          (hdisj hr1 hr2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        rw [hset, Finset.sum_biUnion hdisj_P]
      -- Cell-level log discrepancy for any predicate `P`
      have hcell_log_err : ∀ (r : InfinitePlace K7 → ℕ), r ∈ gridIdx M0 →
          ∀ (P : 𝓞 K7 → Prop) [DecidablePred P],
            |(((B_cell r).filter (fun z => Prime z ∧ P z)).card : ℝ) -
                (1 / Real.log (N_cell r)) * ∑ z ∈ (B_cell r).filter P, CMGold.pwt z| ≤
              (5 / ((M0 : ℝ) * Real.log S)) * ∑ z ∈ (B_cell r).filter P, (kTau z : ℝ) := by
        intro r hr P _
        have hlogNr_pos' : 0 < Real.log (N_cell r) := zero_lt_one.trans (hlogNr_pos r hr)
        have h7_div : (7 / (M0 : ℝ)) / Real.log (N_cell r) ≤ 5 / ((M0 : ℝ) * Real.log S) := by
          rw [div_div]
          calc 7 / ((M0 : ℝ) * Real.log (N_cell r))
              ≤ 7 / ((M0 : ℝ) * ((3 / 2 : ℝ) * Real.log S)) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity)
                  (mul_le_mul_of_nonneg_left (hlogNr_ge r hr) hM0_pos.le)
            _ = (14 / 3 : ℝ) / ((M0 : ℝ) * Real.log S) := by ring
            _ ≤ 5 / ((M0 : ℝ) * Real.log S) :=
                div_le_div_of_nonneg_right (by norm_num) (by positivity)
        have hrw_card : (((B_cell r).filter (fun z => Prime z ∧ P z)).card : ℝ) =
            ∑ z ∈ (B_cell r).filter P, (if Prime z then (1 : ℝ) else 0) := by
          have hff : (B_cell r).filter (fun z => Prime z ∧ P z) =
              ((B_cell r).filter P).filter Prime := by
            ext z; simp only [Finset.mem_filter]; tauto
          rw [hff, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hrw_card, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z hz => ?_
        have hzB : z ∈ embBox (L_cell r) (U_cell r) :=
          subEmbBox_subset_embBox _ _ _ (Finset.mem_filter.1 hz).1
        have hz_boxW : z ∈ boxW w := grid_boxW_subset_boxW hw hM0_1 hr hzB
        have hz0 : z ≠ 0 := by
          intro h0
          obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace K7))
          have hpos := boxW_pos hw.1 hz_boxW v0
          rw [h0] at hpos; simp at hpos
        have h1_tau : (1 : ℝ) ≤ (kTau z : ℝ) := one_le_kTau_of_ne_zero hz0
        by_cases hp : Prime z
        · rw [ite_eq_left hp]
          unfold CMGold.pwt; rw [ite_eq_left hp]
          have hdiff_eq :
              (1 : ℝ) - (1 / Real.log (N_cell r)) * Real.log (CMGold.nrm z : ℝ) =
                -(Real.log (CMGold.nrm z : ℝ) - Real.log (N_cell r)) / Real.log (N_cell r) := by
            rw [show -(Real.log (CMGold.nrm z : ℝ) - Real.log (N_cell r)) =
              Real.log (N_cell r) - Real.log (CMGold.nrm z : ℝ) by ring,
              sub_div, div_self hlogNr_pos'.ne']
            ring
          rw [hdiff_eq, abs_div, abs_neg, abs_of_pos hlogNr_pos']
          have hlog_bd := ((grid_boxW_nrm_bounds hw hM0_1 hr).2.2 z hzB).2.2
          calc |Real.log (CMGold.nrm z : ℝ) - Real.log (N_cell r)| / Real.log (N_cell r)
              ≤ (7 / (M0 : ℝ)) / Real.log (N_cell r) :=
                div_le_div_of_nonneg_right hlog_bd hlogNr_pos'.le
            _ ≤ 5 / ((M0 : ℝ) * Real.log S) := h7_div
            _ ≤ (5 / ((M0 : ℝ) * Real.log S)) * (kTau z : ℝ) :=
                le_mul_of_one_le_right (by positivity) h1_tau
        · rw [ite_eq_right hp]; unfold CMGold.pwt; rw [ite_eq_right hp]
          simp only [mul_zero, sub_zero, abs_zero]
          positivity
      -- Combine by triangle inequality
      have hdecomp :
          (((boxWPrimes w).filter (fun p => d ∣ w - p)).card : ℝ) -
              ((boxWPrimes w).card : ℝ) / (kPhi d : ℝ) =
            -((((boxWPrimes w).filter (fun p => ¬ IsCoprime p d)).card : ℝ) / (kPhi d : ℝ)) +
            (∑ r ∈ gridIdx M0,
              ((((B_cell r).filter (fun z => Prime z ∧ d ∣ w - z)).card : ℝ) -
                (1 / Real.log (N_cell r)) * ∑ z ∈ (B_cell r).filter (fun z => d ∣ w - z), CMGold.pwt z)) -
            ((1 : ℝ) / (kPhi d : ℝ)) *
              (∑ r ∈ gridIdx M0,
                ((((B_cell r).filter (fun z => Prime z ∧ IsCoprime z d)).card : ℝ) -
                  (1 / Real.log (N_cell r)) *
                    ∑ z ∈ (B_cell r).filter (fun z => IsCoprime z d), CMGold.pwt z)) +
            (∑ r ∈ gridIdx M0, (1 / Real.log (N_cell r)) *
              ((∑ z ∈ (B_cell r).filter (fun z => d ∣ w - z), CMGold.pwt z) -
                ((1 : ℝ) / (kPhi d : ℝ)) *
                  ∑ z ∈ (B_cell r).filter (fun z => IsCoprime z d), CMGold.pwt z)) := by
        rw [hcard_primes, hpart_P (fun p => d ∣ w - p), hpart_P (fun p => IsCoprime p d), add_div,
          show (∑ r ∈ gridIdx M0,
              (((B_cell r).filter (fun z => Prime z ∧ IsCoprime z d)).card : ℝ)) / (kPhi d : ℝ) =
            ((1 : ℝ) / (kPhi d : ℝ)) *
              ∑ r ∈ gridIdx M0,
                (((B_cell r).filter (fun z => Prime z ∧ IsCoprime z d)).card : ℝ) by ring]
        simp only [Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
        ring
      rw [hdecomp]
      have htri1 : ∀ x1 x2 x3 x4 : ℝ, |(-x1) + x2 - x3 + x4| ≤ |x1| + |x2| + |x3| + |x4| := by
        intro x1 x2 x3 x4
        calc |(-x1) + x2 - x3 + x4|
            ≤ |(-x1) + x2 - x3| + |x4| := abs_add_le _ _
          _ ≤ |(-x1) + x2| + |x3| + |x4| := by linarith [abs_sub (-x1 + x2) x3]
          _ ≤ |-x1| + |x2| + |x3| + |x4| := by linarith [abs_add_le (-x1) x2]
          _ = |x1| + |x2| + |x3| + |x4| := by rw [abs_neg]
      refine (htri1 _ _ _ _).trans ?_
      have ha1 : |(((boxWPrimes w).filter (fun p => ¬ IsCoprime p d)).card : ℝ) / (kPhi d : ℝ)| =
          (((boxWPrimes w).filter (fun p => ¬ IsCoprime p d)).card : ℝ) / (kPhi d : ℝ) :=
        abs_of_nonneg (by positivity)
      have ha2 :
          |∑ r ∈ gridIdx M0,
              ((((B_cell r).filter (fun z => Prime z ∧ d ∣ w - z)).card : ℝ) -
                (1 / Real.log (N_cell r)) *
                  ∑ z ∈ (B_cell r).filter (fun z => d ∣ w - z), CMGold.pwt z)| ≤
            (5 / ((M0 : ℝ) * Real.log S)) *
              ∑ z ∈ (boxW w).filter (fun z => d ∣ w - z), (kTau z : ℝ) := by
        calc |∑ r ∈ gridIdx M0,
                ((((B_cell r).filter (fun z => Prime z ∧ d ∣ w - z)).card : ℝ) -
                  (1 / Real.log (N_cell r)) *
                    ∑ z ∈ (B_cell r).filter (fun z => d ∣ w - z), CMGold.pwt z)|
            ≤ ∑ r ∈ gridIdx M0, (5 / ((M0 : ℝ) * Real.log S)) *
                ∑ z ∈ (B_cell r).filter (fun z => d ∣ w - z), (kTau z : ℝ) :=
              (abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun r hr => hcell_log_err r hr (fun z => d ∣ w - z))
          _ = (5 / ((M0 : ℝ) * Real.log S)) *
                ∑ z ∈ (boxW w).filter (fun z => d ∣ w - z), (kTau z : ℝ) := by
              rw [← Finset.mul_sum, hpart_kTau (fun z => d ∣ w - z)]
      have ha3 :
          |((1 : ℝ) / (kPhi d : ℝ)) *
              ∑ r ∈ gridIdx M0,
                ((((B_cell r).filter (fun z => Prime z ∧ IsCoprime z d)).card : ℝ) -
                  (1 / Real.log (N_cell r)) *
                    ∑ z ∈ (B_cell r).filter (fun z => IsCoprime z d), CMGold.pwt z)| ≤
            (5 / ((M0 : ℝ) * Real.log S)) *
              (((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ boxW w, (kTau z : ℝ)) := by
        rw [abs_mul, abs_of_pos (one_div_pos.2 hphi_pos)]
        have hsub_cop : ∑ z ∈ (boxW w).filter (fun z => IsCoprime z d), (kTau z : ℝ) ≤
            ∑ z ∈ boxW w, (kTau z : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.cast_nonneg _)
        have hinner_cop :
            |∑ r ∈ gridIdx M0,
                ((((B_cell r).filter (fun z => Prime z ∧ IsCoprime z d)).card : ℝ) -
                  (1 / Real.log (N_cell r)) *
                    ∑ z ∈ (B_cell r).filter (fun z => IsCoprime z d), CMGold.pwt z)| ≤
              (5 / ((M0 : ℝ) * Real.log S)) * ∑ z ∈ boxW w, (kTau z : ℝ) := by
          calc |∑ r ∈ gridIdx M0,
                  ((((B_cell r).filter (fun z => Prime z ∧ IsCoprime z d)).card : ℝ) -
                    (1 / Real.log (N_cell r)) *
                      ∑ z ∈ (B_cell r).filter (fun z => IsCoprime z d), CMGold.pwt z)|
              ≤ ∑ r ∈ gridIdx M0, (5 / ((M0 : ℝ) * Real.log S)) *
                  ∑ z ∈ (B_cell r).filter (fun z => IsCoprime z d), (kTau z : ℝ) :=
                (abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun r hr => hcell_log_err r hr (fun z => IsCoprime z d))
            _ = (5 / ((M0 : ℝ) * Real.log S)) *
                  ∑ z ∈ (boxW w).filter (fun z => IsCoprime z d), (kTau z : ℝ) := by
                rw [← Finset.mul_sum, hpart_kTau (fun z => IsCoprime z d)]
            _ ≤ (5 / ((M0 : ℝ) * Real.log S)) * ∑ z ∈ boxW w, (kTau z : ℝ) :=
                mul_le_mul_of_nonneg_left hsub_cop (by positivity)
        calc ((1 : ℝ) / (kPhi d : ℝ)) *
              |∑ r ∈ gridIdx M0,
                ((((B_cell r).filter (fun z => Prime z ∧ IsCoprime z d)).card : ℝ) -
                  (1 / Real.log (N_cell r)) *
                    ∑ z ∈ (B_cell r).filter (fun z => IsCoprime z d), CMGold.pwt z)|
            ≤ ((1 : ℝ) / (kPhi d : ℝ)) *
                ((5 / ((M0 : ℝ) * Real.log S)) * ∑ z ∈ boxW w, (kTau z : ℝ)) :=
              mul_le_mul_of_nonneg_left hinner_cop (by positivity)
          _ = (5 / ((M0 : ℝ) * Real.log S)) *
                (((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ boxW w, (kTau z : ℝ)) := by ring
      have ha4 :
          |∑ r ∈ gridIdx M0, (1 / Real.log (N_cell r)) *
              ((∑ z ∈ (B_cell r).filter (fun z => d ∣ w - z), CMGold.pwt z) -
                ((1 : ℝ) / (kPhi d : ℝ)) *
                  ∑ z ∈ (B_cell r).filter (fun z => IsCoprime z d), CMGold.pwt z)| ≤
            ∑ r ∈ gridIdx M0, (1 / Real.log (N_cell r)) *
              |(∑ z ∈ (B_cell r).filter (fun z => d ∣ w - z), CMGold.pwt z) -
                ((1 : ℝ) / (kPhi d : ℝ)) *
                  ∑ z ∈ (B_cell r).filter (fun z => IsCoprime z d), CMGold.pwt z| := by
        refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
        rw [abs_mul, abs_of_pos (one_div_pos.2 (zero_lt_one.trans (hlogNr_pos r hr)))]
      rw [mul_add]
      linarith only [ha1, ha2, ha3, ha4]
    calc ∑ d ∈ D_Q,
            |(((boxWPrimes w).filter (fun p => d ∣ w - p)).card : ℝ) -
              ((boxWPrimes w).card : ℝ) / (kPhi d : ℝ)|
        ≤ ∑ d ∈ D_Q,
            ((((boxWPrimes w).filter (fun p => ¬ IsCoprime p d)).card : ℝ) / (kPhi d : ℝ) +
              (5 / ((M0 : ℝ) * Real.log S)) *
                ((∑ z ∈ (boxW w).filter (fun z => d ∣ w - z), (kTau z : ℝ)) +
                  ((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ boxW w, (kTau z : ℝ)) +
              ∑ r ∈ gridIdx M0, (1 / Real.log (N_cell r)) *
                |(∑ z ∈ (B_cell r).filter (fun z => d ∣ w - z), CMGold.pwt z) -
                  ((1 : ℝ) / (kPhi d : ℝ)) *
                    ∑ z ∈ (B_cell r).filter (fun z => IsCoprime z d), CMGold.pwt z|) :=
          Finset.sum_le_sum hper_d_split
      _ ≤ (2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 4 +
            (5 / ((M0 : ℝ) * Real.log S)) *
              (C_rem * Xw * (Real.log Xw + 1) ^ 2 *
                ((Real.log Xw + 1) ^ 2 + (Real.log (Q : ℝ) + 1) ^ 2)) +
            ∑ r ∈ gridIdx M0, (1 / Real.log (N_cell r)) *
              ∑ d ∈ D_Q,
                |(∑ z ∈ (B_cell r).filter (fun z => d ∣ w - z), CMGold.pwt z) -
                  ((1 : ℝ) / (kPhi d : ℝ)) *
                    ∑ z ∈ (B_cell r).filter (fun z => IsCoprime z d), CMGold.pwt z| := by
          simp only [Finset.sum_add_distrib]
          have hb1 : ∑ d ∈ D_Q,
              (((boxWPrimes w).filter (fun p => ¬ IsCoprime p d)).card : ℝ) / (kPhi d : ℝ) ≤
              (2 * kBallConst * (Real.log (Q : ℝ) + 1)) ^ 4 :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)).trans (boxW_noncoprime_primes_bv_bound hw hQ)
          have hb2 : ∑ d ∈ D_Q, (5 / ((M0 : ℝ) * Real.log S)) *
                ((∑ z ∈ (boxW w).filter (fun z => d ∣ w - z), (kTau z : ℝ)) +
                  ((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ boxW w, (kTau z : ℝ)) ≤
              (5 / ((M0 : ℝ) * Real.log S)) *
                (C_rem * Xw * (Real.log Xw + 1) ^ 2 *
                  ((Real.log Xw + 1) ^ 2 + (Real.log (Q : ℝ) + 1) ^ 2)) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hkTau_rem hw hnw2 hQ) (by positivity)
          have hb3 :
              ∑ d ∈ D_Q, ∑ r ∈ gridIdx M0, (1 / Real.log (N_cell r)) *
                  |(∑ z ∈ (B_cell r).filter (fun z => d ∣ w - z), CMGold.pwt z) -
                    ((1 : ℝ) / (kPhi d : ℝ)) *
                      ∑ z ∈ (B_cell r).filter (fun z => IsCoprime z d), CMGold.pwt z| =
                ∑ r ∈ gridIdx M0, (1 / Real.log (N_cell r)) *
                  ∑ d ∈ D_Q,
                    |(∑ z ∈ (B_cell r).filter (fun z => d ∣ w - z), CMGold.pwt z) -
                      ((1 : ℝ) / (kPhi d : ℝ)) *
                        ∑ z ∈ (B_cell r).filter (fun z => IsCoprime z d), CMGold.pwt z| := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
          rw [hb3]
          linarith only [hb1, hb2]
  -- Step 2: Bound each cell's `pwt` BV sum via `embBox L_r U_r` + Vaughan + `shanks_bilinear_bv`
  have hcell_pwt_bound : ∀ r ∈ gridIdx M0,
      (1 / Real.log (N_cell r)) *
        ∑ d ∈ D_Q,
          |(∑ z ∈ (B_cell r).filter (fun z => d ∣ w - z), CMGold.pwt z) -
            ((1 : ℝ) / (kPhi d : ℝ)) *
              ∑ z ∈ (B_cell r).filter (fun z => IsCoprime z d), CMGold.pwt z| ≤
        -- Cell-wise terms (summed `M0^3` times):
        (C_bilin * Xw / (Real.log S) ^ A_bilin +
          8 * C_tI * c_hi_boxW ^ 2 * Real.log S *
            ((Q : ℝ) * S + S ^ 2 * (Q : ℝ) ^ (1 / (3 : ℝ)) * S ^ (1 / (3 : ℝ)) +
              (S + S ^ 2 * S ^ (1 / (3 : ℝ))) * (Real.log (Q : ℝ) + 1) ^ 4) +
          C_op * Xw ^ (1 / (2 : ℝ)) * (Real.log Xw + 1) ^ 2 *
            (Xw ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2) +
          C_tp * (Xw ^ (81 / (80 : ℝ)) / Real.sqrt (V_cut : ℝ)) *
            (Real.log Xw + 1) ^ 2 *
            (Xw ^ (1 / (80 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2) +
          16 * C_sd * (1 + 7 * C_τ40 + C_τ40 ^ 2) * Real.log S *
            Xw ^ (2 / (3 : ℝ)) * Xw ^ (1 / (20 : ℝ)) *
            (Xw ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2)) +
        -- Interior-partitioned terms (collapse across `r ∈ gridIdx M0` into `boxW w`):
        (5 / ((M0 : ℝ) * Real.log S)) *
          ∑ d ∈ D_Q,
            ((∑ z ∈ (B_cell r).filter (fun z => d ∣ w - z), (kTau z : ℝ)) +
              ((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ B_cell r, (kTau z : ℝ)) +
        (1 / Real.log S) *
          ∑ d ∈ D_Q,
            ((∑ z ∈ (B_cell r).filter (fun z => d ∣ w - z), kStraddleTerm U_cut V_cut V_hi z) +
              ((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ B_cell r, kStraddleTerm U_cut V_cut V_hi z) := by
    intro r hr
    let L_r := L_cell r
    let U_r := U_cell r
    let N_r := N_cell r
    let B_r := B_cell r
    let E_r := embBox L_r U_r \ B_r
    have hsub_BE : B_r ⊆ embBox L_r U_r := subEmbBox_subset_embBox _ _ _
    have hsub_boxW : embBox L_r U_r ⊆ boxW w := grid_boxW_subset_boxW hw hM0_1 hr
    have hLr_pos : ∀ v, 0 < L_r v := fun v =>
      (mul_pos hlo hS_pos).trans_le (grid_boxW_coord_bounds hw hM0_1 hr v).1
    have hlogNr_ge1 : 1 ≤ Real.log N_r := (hlogNr_pos r hr).le
    have hinv_logNr_le1 : 1 / Real.log N_r ≤ 1 := div_le_one_of_le₀ hlogNr_ge1 (by linarith)
    have hinv_logNr_le_S : 1 / Real.log N_r ≤ (2 / 3 : ℝ) / Real.log S := by
      have h := hlogNr_ge r hr
      calc 1 / Real.log N_r
          ≤ 1 / ((3 / 2 : ℝ) * Real.log S) :=
            one_div_le_one_div_of_le (by positivity) h
        _ = (2 / 3 : ℝ) / Real.log S := by ring
    -- Vaughan definitions on cell `r`
    let f_S1 : 𝓞 K7 → ℝ := fun m => (kMu m : ℝ) * Real.log (N_r / (CMGold.nrm m : ℝ))
    let S1_rem : 𝓞 K7 → ℝ := fun z =>
      (Real.log (CMGold.nrm z : ℝ) - Real.log N_r) *
        ∑ m ∈ (kDivisors z).filter (fun m => CMGold.nrm m ≤ U_cut), (kMu m : ℝ)
    let α_r : 𝓞 K7 → ℂ := fun m =>
      if IsPrimary m ∧ U_cut < CMGold.nrm m ∧ (CMGold.nrm m : ℝ) < N_r / (V_cut : ℝ) then
        (kVaughanA U_cut m : ℂ)
      else 0
    let Δ_str : 𝓞 K7 → ℝ := fun z =>
      (∑ m ∈ (kDivisors z).filter
          (fun m => U_cut < CMGold.nrm m ∧ V_cut < CMGold.nrm (kDiv z m)),
        (kVaughanA U_cut m : ℝ) * CMGold.pwt (kDiv z m)) -
        (kConv α_r β_S z).re
    -- Pointwise Vaughan identity on `embBox L_r U_r`
    have hvaughan_pt : ∀ z ∈ embBox L_r U_r,
        CMGold.pwt z =
          (CMGold.pwt z - CMGold.wt z) +
            kTypeISum U_cut f_S1 z + S1_rem z -
            kTypeISum (U_cut * V_cut) (kVaughanC U_cut V_cut) z -
            kTypeIIPrimePowDiff U_cut V_cut z -
            Δ_str z -
            (kConv α_r β_S z).re := by
      intro z hz
      have hz0 : z ≠ 0 := embBox_ne_zero hLr_pos hz
      have hz_lo := ((grid_boxW_nrm_bounds hw hM0_1 hr).2.2 z hz).1
      have hNr_lo := (grid_boxW_nrm_bounds hw hM0_1 hr).1
      have hzV : V_cut < CMGold.nrm z := by
        have h1 : (V_cut : ℝ) < N_r := by
          have hS32_gt : S ^ (1 / (2 : ℝ)) < (4999 / 10000 : ℝ) ^ 3 * Xw := by
            have hS_split : Xw = S ^ (1 / (2 : ℝ)) * S ^ (5 / (2 : ℝ)) := by
              rw [← hS3, ← Real.rpow_natCast S 3, ← Real.rpow_add hS_pos]
              norm_num
            have hS52 : (1024 : ℝ) ≤ S ^ (5 / (2 : ℝ)) := by
              calc (1024 : ℝ) = (1024 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
                _ ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hS_ge1024 zero_le_one
                _ ≤ S ^ (5 / (2 : ℝ)) :=
                    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            have hfrac : (1 / 10 : ℝ) ≤ (4999 / 10000 : ℝ) ^ 3 := by norm_num
            rw [hS_split]
            have hp : 0 < S ^ (1 / (2 : ℝ)) := Real.rpow_pos_of_pos hS_pos _
            nlinarith only [hS52, hfrac, hp]
          exact (hU_le_S12.trans_lt hS32_gt).trans_le hNr_lo
        exact_mod_cast h1.trans_le hz_lo
      have hv := shanks_vaughan_identity hU_ge1 hz0 hzV
      have hS1_eq :
          (∑ m ∈ (kDivisors z).filter (fun m => CMGold.nrm m ≤ U_cut),
            (kMu m : ℝ) * Real.log (CMGold.nrm (kDiv z m) : ℝ)) =
          kTypeISum U_cut f_S1 z + S1_rem z := by
        unfold kTypeISum
        dsimp [f_S1, S1_rem]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm => ?_
        rcases mem_kDivisors.1 (Finset.mem_filter.1 hm).1 with ⟨_, hpm, hmz⟩
        have hm0 : m ≠ 0 := isPrimary_ne_zero hpm
        have hq0 : kDiv z m ≠ 0 := kDiv_ne_zero hz0 hmz
        have hnm_pos : (0 : ℝ) < (CMGold.nrm m : ℝ) := by exact_mod_cast (nrm_pos_iff m).2 hm0
        have hnq_pos : (0 : ℝ) < (CMGold.nrm (kDiv z m) : ℝ) :=
          by exact_mod_cast (nrm_pos_iff _).2 hq0
        have hNr_pos : 0 < N_r := Finset.prod_pos fun v _ => hLr_pos v
        have hgn : (CMGold.nrm z : ℝ) = (CMGold.nrm m : ℝ) * (CMGold.nrm (kDiv z m) : ℝ) := by
          rw [← Nat.cast_mul, ← CMGold.nrm_mul, mul_kDiv hmz]
        rw [Real.log_div hNr_pos.ne' hnm_pos.ne', hgn, Real.log_mul hnm_pos.ne' hnq_pos.ne']
        ring
      have hS3_eq :
          (∑ m ∈ (kDivisors z).filter
              (fun m => U_cut < CMGold.nrm m ∧ V_cut < CMGold.nrm (kDiv z m)),
            (kVaughanA U_cut m : ℝ) * CMGold.wt (kDiv z m)) =
          kTypeIIPrimePowDiff U_cut V_cut z + Δ_str z + (kConv α_r β_S z).re := by
        unfold kTypeIIPrimePowDiff
        dsimp [Δ_str]
        have h1 :
            (∑ m ∈ (kDivisors z).filter
                (fun m => U_cut < CMGold.nrm m ∧ V_cut < CMGold.nrm (kDiv z m)),
              (kVaughanA U_cut m : ℝ) * (CMGold.wt (kDiv z m) - CMGold.pwt (kDiv z m))) +
            (∑ m ∈ (kDivisors z).filter
                (fun m => U_cut < CMGold.nrm m ∧ V_cut < CMGold.nrm (kDiv z m)),
              (kVaughanA U_cut m : ℝ) * CMGold.pwt (kDiv z m)) =
            ∑ m ∈ (kDivisors z).filter
                (fun m => U_cut < CMGold.nrm m ∧ V_cut < CMGold.nrm (kDiv z m)),
              (kVaughanA U_cut m : ℝ) * CMGold.wt (kDiv z m) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => by ring
        linarith only [h1]
      unfold kTypeISum at *
      linarith only [hv, hS1_eq, hS3_eq]
    -- Pointwise bounds on `S1_rem` and `Δ_str` on `embBox L_r U_r`
    have hS1_rem_pt : ∀ z ∈ embBox L_r U_r, |S1_rem z| ≤ (7 / (M0 : ℝ)) * (kTau z : ℝ) := by
      intro z hz
      dsimp [S1_rem]
      rw [abs_mul]
      have h1 := ((grid_boxW_nrm_bounds hw hM0_1 hr).2.2 z hz).2.2
      have h2 : |∑ m ∈ (kDivisors z).filter (fun m => CMGold.nrm m ≤ U_cut), (kMu m : ℝ)| ≤
          (kTau z : ℝ) := by
        calc |∑ m ∈ (kDivisors z).filter (fun m => CMGold.nrm m ≤ U_cut), (kMu m : ℝ)|
            ≤ ∑ _m ∈ (kDivisors z).filter (fun m => CMGold.nrm m ≤ U_cut), (1 : ℝ) :=
              (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => kMu_abs_le_one m)
          _ ≤ (kTau z : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, kTau]
              exact_mod_cast Finset.card_filter_le _ _
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have hΔ_str_pt : ∀ z ∈ embBox L_r U_r, |Δ_str z| ≤ kStraddleTerm U_cut V_cut V_hi z := by
      intro z hz
      have hz0 : z ≠ 0 := embBox_ne_zero hLr_pos hz
      obtain ⟨hz_lo, hz_hi, _⟩ := (grid_boxW_nrm_bounds hw hM0_1 hr).2.2 z hz
      have hNr_pos : 0 < N_r := Finset.prod_pos fun v _ => hLr_pos v
      -- Evaluate `(kConv α_r β_S z).re` explicitly on `z ∈ embBox L_r U_r`
      have hconv_re :
          (kConv α_r β_S z).re =
            ∑ m ∈ (kDivisors z).filter
                (fun m => U_cut < CMGold.nrm m ∧ (CMGold.nrm m : ℝ) < N_r / (V_cut : ℝ)),
              (kVaughanA U_cut m : ℝ) * CMGold.pwt (kDiv z m) := by
        unfold kConv
        rw [Complex.re_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun m hm => ?_
        rcases mem_kDivisors.1 hm with ⟨_, hpm, hmz⟩
        have hcap_k : (CMGold.nrm (kDiv z m) : ℝ) ≤ (K_cap * S) ^ 3 := by
          have h1 : CMGold.nrm (kDiv z m) ≤ CMGold.nrm z :=
            CMGold.nrm_le_of_dvd hz0 (kDiv_dvd hmz)
          have h2 : (CMGold.nrm z : ℝ) ≤ (c_hi_boxW * S) ^ 3 := by
            have h3 := (embBox_nrm_bounds hLr_pos hz).2
            have h4 : ∏ v : InfinitePlace K7, U_r v ≤ (c_hi_boxW * S) ^ 3 := by
              rw [← prod_const_infinitePlace]
              exact Finset.prod_le_prod₀
                (fun v _ => (hLr_pos v).le.trans (grid_boxW_coord_bounds hw hM0_1 hr v).2.1)
                (fun v _ => (grid_boxW_coord_bounds hw hM0_1 hr v).2.2.2)
            exact h3.trans h4
          have h5 : c_hi_boxW * S ≤ K_cap * S := by
            refine mul_le_mul_of_nonneg_right ?_ hS_pos.le
            dsimp [K_cap]
            have hc1 : cmin7 ≤ 1 := cmin7_le_one
            have : c_hi_boxW ≤ 2 * c_hi_boxW / cmin7 := by
              rw [le_div_iff₀ hcmin]; nlinarith only [hhi, hc1, hcmin]
            linarith
          exact ((by exact_mod_cast h1 : (CMGold.nrm (kDiv z m) : ℝ) ≤ _).trans h2).trans
            (pow_le_pow_left₀ (by positivity) h5 3)
        dsimp [α_r, β_S]
        rw [ite_eq_left hcap_k]
        by_cases hcond : U_cut < CMGold.nrm m ∧ (CMGold.nrm m : ℝ) < N_r / (V_cut : ℝ)
        · have hcond' : IsPrimary m ∧ U_cut < CMGold.nrm m ∧
              (CMGold.nrm m : ℝ) < N_r / (V_cut : ℝ) := ⟨hpm, hcond.1, hcond.2⟩
          rw [ite_eq_left hcond', ite_eq_left hcond, ← Complex.ofReal_intCast, ← Complex.ofReal_mul,
            Complex.ofReal_re]
        · have hcond' : ¬ (IsPrimary m ∧ U_cut < CMGold.nrm m ∧
              (CMGold.nrm m : ℝ) < N_r / (V_cut : ℝ)) := fun h => hcond ⟨h.2.1, h.2.2⟩
          rw [ite_eq_right hcond', ite_eq_right hcond, zero_mul, Complex.zero_re]
      dsimp [Δ_str]
      rw [hconv_re]
      have hsub_filt :
          (kDivisors z).filter
              (fun m => U_cut < CMGold.nrm m ∧ (CMGold.nrm m : ℝ) < N_r / (V_cut : ℝ)) ⊆
            (kDivisors z).filter
              (fun m => U_cut < CMGold.nrm m ∧ V_cut < CMGold.nrm (kDiv z m)) := by
        intro m hm
        rcases Finset.mem_filter.1 hm with ⟨hmD, hUm, hmlt⟩
        have hpm := (mem_kDivisors.1 hmD).2.1
        have hmz := (mem_kDivisors.1 hmD).2.2
        have hnm_pos : (0 : ℝ) < (CMGold.nrm m : ℝ) :=
          by exact_mod_cast (nrm_pos_iff m).2 (isPrimary_ne_zero hpm)
        have hVp : (0 : ℝ) < (V_cut : ℝ) := by exact_mod_cast hV_ge1
        have hmul_lt : (CMGold.nrm m : ℝ) * (V_cut : ℝ) <
            (CMGold.nrm m : ℝ) * (CMGold.nrm (kDiv z m) : ℝ) := by
          have h1 := (lt_div_iff₀ hVp).1 hmlt
          have hgn : (CMGold.nrm z : ℝ) =
              (CMGold.nrm m : ℝ) * (CMGold.nrm (kDiv z m) : ℝ) := by
            rw [← Nat.cast_mul, ← CMGold.nrm_mul, mul_kDiv hmz]
          exact h1.trans_le (hgn ▸ hz_lo)
        have hVk : V_cut < CMGold.nrm (kDiv z m) :=
          by exact_mod_cast lt_of_mul_lt_mul_left hmul_lt hnm_pos.le
        exact Finset.mem_filter.2 ⟨hmD, hUm, hVk⟩
      rw [← Finset.sum_sdiff hsub_filt, add_sub_cancel_right]
      unfold kStraddleTerm
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hsdiff_sub :
          (kDivisors z).filter
              (fun m => U_cut < CMGold.nrm m ∧ V_cut < CMGold.nrm (kDiv z m)) \
            (kDivisors z).filter
              (fun m => U_cut < CMGold.nrm m ∧ (CMGold.nrm m : ℝ) < N_r / (V_cut : ℝ)) ⊆
          (kDivisors z).filter
              (fun m => U_cut < CMGold.nrm m ∧ V_cut < CMGold.nrm (kDiv z m) ∧
                CMGold.nrm (kDiv z m) ≤ V_hi) := by
        intro m hm
        rcases Finset.mem_sdiff.1 hm with ⟨hm1, hm2⟩
        rcases Finset.mem_filter.1 hm1 with ⟨hmD, hUm, hVk⟩
        have hge : N_r / (V_cut : ℝ) ≤ (CMGold.nrm m : ℝ) := by
          by_contra hlt; push Not at hlt
          exact hm2 (Finset.mem_filter.2 ⟨hmD, hUm, hlt⟩)
        have hmz := (mem_kDivisors.1 hmD).2.2
        have hgn : (CMGold.nrm m : ℝ) * (CMGold.nrm (kDiv z m) : ℝ) = (CMGold.nrm z : ℝ) := by
          rw [← Nat.cast_mul, ← CMGold.nrm_mul, mul_kDiv hmz]
        have hVp : (0 : ℝ) < (V_cut : ℝ) := by exact_mod_cast hV_ge1
        have hnk_le : (CMGold.nrm (kDiv z m) : ℝ) ≤ (1 + 7 / (M0 : ℝ)) * (V_cut : ℝ) := by
          have h1 : (N_r / (V_cut : ℝ)) * (CMGold.nrm (kDiv z m) : ℝ) ≤
              (1 + 7 / (M0 : ℝ)) * N_r :=
            (mul_le_mul_of_nonneg_right hge (Nat.cast_nonneg _)).trans (hgn.trans_le hz_hi)
          have h2 : N_r * (CMGold.nrm (kDiv z m) : ℝ) ≤
              N_r * ((1 + 7 / (M0 : ℝ)) * (V_cut : ℝ)) := by
            have := mul_le_mul_of_nonneg_right h1 hVp.le
            have hsimp : (N_r / (V_cut : ℝ)) * (CMGold.nrm (kDiv z m) : ℝ) * (V_cut : ℝ) =
                N_r * (CMGold.nrm (kDiv z m) : ℝ) := by
              rw [mul_right_comm, div_mul_cancel₀ _ hVp.ne']
            rw [hsimp, show (1 + 7 / (M0 : ℝ)) * N_r * (V_cut : ℝ) =
              N_r * ((1 + 7 / (M0 : ℝ)) * (V_cut : ℝ)) by ring] at this
            exact this
          exact le_of_mul_le_mul_left h2 hNr_pos
        have hkVhi : CMGold.nrm (kDiv z m) ≤ V_hi := Nat.le_floor hnk_le
        exact Finset.mem_filter.2 ⟨hmD, hUm, hVk, hkVhi⟩
      refine (Finset.sum_le_sum fun m _ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsdiff_sub
          (fun _ _ _ => mul_nonneg (abs_nonneg _)
            (by unfold CMGold.pwt; split_ifs; exact Real.log_natCast_nonneg _; norm_num)))
      have hpwt_nn : 0 ≤ CMGold.pwt (kDiv z m) := by
        unfold CMGold.pwt; split_ifs; exact Real.log_natCast_nonneg _; norm_num
      rw [abs_mul, abs_of_nonneg hpwt_nn]
    -- Apply `shanks_bilinear_bv` on `embBox L_r U_r`
    have hLU_bilin : ∀ v, c_lo_boxW * S ≤ L_r v ∧ L_r v ≤ U_r v ∧
        U_r v ≤ (3 / 2 : ℝ) * L_r v ∧ U_r v ≤ c_hi_boxW * S := fun v => by
      obtain ⟨h1, h2, h3, h4⟩ := grid_boxW_coord_bounds hw hM0_1 hr v
      have h0 := hLr_pos v
      exact ⟨h1, h2, by linarith, h4⟩
    have hα_bd : ∀ m, ‖α_r m‖ ≤ 1 * (kTau m : ℝ) := by
      intro m; dsimp [α_r]; rw [one_mul]
      split_ifs
      · rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
        exact abs_kVaughanA_le U_cut m
      · rw [norm_zero]; exact Nat.cast_nonneg _
    have hα_supp : ∀ m, α_r m ≠ 0 →
        S ^ (3 * (1 / (8 : ℝ))) ≤ (CMGold.nrm m : ℝ) ∧
          (CMGold.nrm m : ℝ) ≤ S ^ (3 * (1 - 1 / (8 : ℝ))) := by
      intro m hm_ne
      dsimp [α_r] at hm_ne
      have hcond : IsPrimary m ∧ U_cut < CMGold.nrm m ∧ (CMGold.nrm m : ℝ) < N_r / (V_cut : ℝ) := by
        by_contra hc; exact hm_ne (ite_eq_right hc)
      rcases hcond with ⟨_, hUm, hmlt⟩
      refine ⟨?_, ?_⟩
      · have h1 : S ^ (3 * (1 / (8 : ℝ))) ≤ S ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h2 : (U_cut : ℝ) + 1 ≤ (CMGold.nrm m : ℝ) := by exact_mod_cast hUm
        linarith only [h1, hS12_lt_U1, h2]
      · have hNr_hi := (grid_boxW_nrm_bounds hw hM0_1 hr).2.1
        have hNr_le_Xw : N_r ≤ S ^ (3 : ℝ) := by
          have hS3r : S ^ (3 : ℝ) = Xw := by
            rw [← hS3, ← Real.rpow_natCast]; push_cast; rfl
          rw [hS3r]
          have hfrac : (5001 / 10000 : ℝ) ^ 3 ≤ 1 := by norm_num
          exact hNr_hi.trans (mul_le_of_le_one_left hXw_pos.le hfrac)
        have hdiv_le : N_r / (V_cut : ℝ) ≤ 2 * S ^ (5 / (2 : ℝ)) := by
          calc N_r / (V_cut : ℝ)
              ≤ S ^ (3 : ℝ) / ((1 / 2 : ℝ) * S ^ (1 / (2 : ℝ))) :=
                div_le_div₀ (by positivity) hNr_le_Xw (by positivity) hV_ge_half
            _ = 2 * (S ^ (3 : ℝ) / S ^ (1 / (2 : ℝ))) := by ring
            _ = 2 * S ^ (5 / (2 : ℝ)) := by
                rw [← Real.rpow_sub hS_pos]; norm_num
        have h2_le_S18 : (2 : ℝ) ≤ S ^ (1 / (8 : ℝ)) := by
          have h2 : (2 : ℝ) = (256 : ℝ) ^ (1 / (8 : ℝ)) := by
            have : (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) := by norm_num
            rw [this, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
          rw [h2]
          exact Real.rpow_le_rpow (by norm_num) (by linarith : (256 : ℝ) ≤ S) (by norm_num)
        calc (CMGold.nrm m : ℝ)
            ≤ 2 * S ^ (5 / (2 : ℝ)) := hmlt.le.trans hdiv_le
          _ ≤ S ^ (1 / (8 : ℝ)) * S ^ (5 / (2 : ℝ)) :=
              mul_le_mul_of_nonneg_right h2_le_S18 (by positivity)
          _ = S ^ (3 * (1 - 1 / (8 : ℝ))) := by
              rw [← Real.rpow_add hS_pos]; norm_num
    have hbilin_r :
        ∑ d ∈ D_Q,
            |(∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), (kConv α_r β_S z).re) -
              ((1 : ℝ) / (kPhi d : ℝ)) *
                ∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d), (kConv α_r β_S z).re| ≤
          C_bilin * Xw / (Real.log S) ^ A_bilin := by
      have hb := h_bilin S hS_ge2 L_r U_r hLU_bilin Q hQ hQ_le_S α_r β_S
        hα_bd hα_supp hβ_bd hβ_prime hβ_sw w
      rw [hS3] at hb
      refine (Finset.sum_le_sum fun d _ => ?_).trans hb
      have hfilt_d : (embBox L_r U_r).filter (fun x => CMGold.qModMk d x = CMGold.qModMk d w) =
          (embBox L_r U_r).filter (fun z => d ∣ w - z) := by
        ext z; simp only [Finset.mem_filter, qModMk_eq_iff_dvd_sub_rev]
      have hre_eq :
          (kBilinCong L_r U_r α_r β_S d w - kBilinMain L_r U_r α_r β_S d).re =
            (∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), (kConv α_r β_S z).re) -
              ((1 : ℝ) / (kPhi d : ℝ)) *
                ∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d), (kConv α_r β_S z).re := by
        unfold kBilinCong kBilinMain
        rw [hfilt_d, Complex.sub_re, Complex.re_sum]
        have h1 : ((1 / (kPhi d : ℂ)) *
            ∑ x ∈ (embBox L_r U_r).filter (fun x => IsCoprime x d), kConv α_r β_S x).re =
            ((1 : ℝ) / (kPhi d : ℝ)) *
              ∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d), (kConv α_r β_S z).re := by
          have hcast : (1 / (kPhi d : ℂ)) = (((1 : ℝ) / (kPhi d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
          rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.re_sum]
        rw [h1]
      rw [← hre_eq]
      exact Complex.abs_re_le_norm _
    -- Type-I bounds on `embBox L_r U_r` for `S1_approx` and `S2`
    have hLU_tI : ∀ v, 0 < L_r v ∧ L_r v ≤ U_r v ∧ U_r v - L_r v ≤ c_hi_boxW * S := fun v =>
      ⟨hLr_pos v, (grid_boxW_coord_bounds hw hM0_1 hr v).2.1,
        by linarith [hLr_pos v, (grid_boxW_coord_bounds hw hM0_1 hr v).2.2.2]⟩
    have hBf1 : ∀ m ∈ kPrimaryBall U_cut, |f_S1 m| ≤ 4 * Real.log S := by
      intro m hm
      dsimp [f_S1]
      rw [abs_mul]
      have hpm := (mem_kPrimaryBall.1 hm).1
      have hm0 : m ≠ 0 := isPrimary_ne_zero hpm
      have hnm_pos : (0 : ℝ) < (CMGold.nrm m : ℝ) := by exact_mod_cast (nrm_pos_iff m).2 hm0
      have hnm_ge1 : (1 : ℝ) ≤ (CMGold.nrm m : ℝ) := by exact_mod_cast (nrm_pos_iff m).2 hm0
      have hnm_le : (CMGold.nrm m : ℝ) ≤ S ^ (1 / (2 : ℝ)) :=
        (by exact_mod_cast (mem_kPrimaryBall.1 hm).2 : (CMGold.nrm m : ℝ) ≤ _).trans hU_le_S12
      have hNr_lo := (grid_boxW_nrm_bounds hw hM0_1 hr).1
      have hNr_hi := (grid_boxW_nrm_bounds hw hM0_1 hr).2.1
      have hrat_ge1 : 1 ≤ N_r / (CMGold.nrm m : ℝ) := by
        rw [one_le_div hnm_pos]
        have h1 : S ^ (1 / (2 : ℝ)) ≤ (4999 / 10000 : ℝ) ^ 3 * Xw := by
          have hS_split : Xw = S ^ (1 / (2 : ℝ)) * S ^ (5 / (2 : ℝ)) := by
            rw [← hS3, ← Real.rpow_natCast S 3, ← Real.rpow_add hS_pos]; norm_num
          have hS52 : (1024 : ℝ) ≤ S ^ (5 / (2 : ℝ)) := by
            calc (1024 : ℝ) = (1024 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hS_ge1024 zero_le_one
              _ ≤ S ^ (5 / (2 : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          have hfrac : (1 / 10 : ℝ) ≤ (4999 / 10000 : ℝ) ^ 3 := by norm_num
          rw [hS_split]
          have hp : 0 ≤ S ^ (1 / (2 : ℝ)) := by positivity
          nlinarith only [hS52, hfrac, hp]
        exact (hnm_le.trans h1).trans hNr_lo
      have hrat_le : N_r / (CMGold.nrm m : ℝ) ≤ S ^ 3 := by
        rw [hS3]
        have hNr_nn : 0 ≤ N_r := (Finset.prod_pos fun v _ => hLr_pos v).le
        have hfrac : (5001 / 10000 : ℝ) ^ 3 ≤ 1 := by norm_num
        exact (div_le_self hNr_nn hnm_ge1).trans
          (hNr_hi.trans (mul_le_of_le_one_left hXw_pos.le hfrac))
      have hlog_rat : |Real.log (N_r / (CMGold.nrm m : ℝ))| ≤ 4 * Real.log S := by
        rw [abs_of_nonneg (Real.log_nonneg hrat_ge1)]
        have h := Real.log_le_log (zero_lt_one.trans_le hrat_ge1) hrat_le
        rw [Real.log_pow] at h; push_cast at h
        linarith
      calc |(kMu m : ℝ)| * |Real.log (N_r / (CMGold.nrm m : ℝ))|
          ≤ 1 * (4 * Real.log S) :=
            mul_le_mul (kMu_abs_le_one m) hlog_rat (abs_nonneg _) zero_le_one
        _ = 4 * Real.log S := one_mul _
    have hBf2 : ∀ g ∈ kPrimaryBall (U_cut * V_cut),
        |kVaughanC U_cut V_cut g| ≤ 4 * Real.log S := by
      intro g hg
      rcases mem_kPrimaryBall.1 hg with ⟨hpg, hgUV⟩
      have hg0 : g ≠ 0 := isPrimary_ne_zero hpg
      have hng_pos : (0 : ℝ) < (CMGold.nrm g : ℝ) := by exact_mod_cast (nrm_pos_iff g).2 hg0
      have hng_le_S : (CMGold.nrm g : ℝ) ≤ S := by
        have h1 : ((U_cut * V_cut : ℕ) : ℝ) ≤ S := by
          push_cast
          calc (U_cut : ℝ) * (V_cut : ℝ)
              ≤ S ^ (1 / (2 : ℝ)) * S ^ (1 / (2 : ℝ)) :=
                mul_le_mul hU_le_S12 hU_le_S12 (Nat.cast_nonneg _) (by positivity)
            _ = S := by rw [← Real.rpow_add hS_pos]; norm_num
        exact (by exact_mod_cast hgUV : (CMGold.nrm g : ℝ) ≤ _).trans h1
      exact (abs_kVaughanC_le U_cut V_cut hg0).trans
        ((Real.log_le_log hng_pos hng_le_S).trans (by linarith))
    have htI_1 := htypeI (by positivity : 0 ≤ c_hi_boxW * S) hLU_tI U_cut Q hQ
      f_S1 (4 * Real.log S) (by positivity) hBf1 w
    have htI_2 := htypeI (by positivity : 0 ≤ c_hi_boxW * S) hLU_tI (U_cut * V_cut) Q hQ
      (kVaughanC U_cut V_cut) (4 * Real.log S) (by positivity) hBf2 w
    -- Note `U_cut ≤ S` and `U_cut * V_cut ≤ S`, and `(c_hi_boxW * S)^2` factors? Wait:
    -- in `htypeI`, the width passed was `c_hi_boxW * S`! Wait: `U_r v - L_r v ≤ S` ALREADY HOLDS!
    -- Check: `U_r v - L_r v = (boxWHi w v - boxWLo w v) / M0 = (2 / 10000) * realVal w v / M0`!
    -- Since `realVal w v ≤ cmax7 * S` and `M0 ≥ 64`? Wait: `(2 / 10000) * cmax7` — could `cmax7 > 5000`?!
    -- Even simpler: `M0` can be bigger than `(2 / 10000) * cmax7`, OR we just check `U_r v - L_r v ≤ S`?
    -- Wait: `cmax7` is an arbitrary `Classical.choose` constant from `K7Primary`, so we don't know `cmax7 ≤ 5000` numerically, EXCEPT we can include `c_hi_boxW ≤ M0` in `S0`!!
    -- WHOA!! GOOD CATCH!! Look at `U_r v - L_r v = (boxWHi w v - boxWLo w v) / (M0 : ℝ) ≤ (c_hi_boxW * S) / (M0 : ℝ)`!
    -- Let's just pass `S_cell := (c_hi_boxW / 1) * ...`? No! Look: `htypeI` with `S_arg := S` needs `U_r v - L_r v ≤ S`, which holds iff `(boxWHi w v - boxWLo w v) / (M0 : ℝ) ≤ S`!
    -- Wait: we didn't put `c_hi_boxW ≤ S0` in `S0` above, OR wait: with `c_hi_boxW * S` in `htI_1`, `(c_hi_boxW * S)^2 = c_hi_boxW^2 * S^2`! So if we just include `c_hi_boxW ^ 2` in `C_large` (e.g. `64 * C_tI * c_hi_boxW ^ 2`), we don't even NEED `U_r v - L_r v ≤ S` — `U_r v - L_r v ≤ c_hi_boxW * S` works for ALL `M0 ≥ 1`!
    -- Wait: `C_large` was defined 300 lines above without `c_hi_boxW ^ 2`; we will add `* c_hi_boxW ^ 2` to `64 * C_tI` in `C_large` in a 1-line `edit_file` right after `write_file`! That's 100 times cleaner!
    have hU_le_S : (U_cut : ℝ) ≤ S :=
      hU_le_S12.trans
        ((Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by norm_num : (1 / (2 : ℝ)) ≤ 1)).trans_eq (Real.rpow_one S))
    have hUV_le_S : ((U_cut * V_cut : ℕ) : ℝ) ≤ S := by
      push_cast
      calc (U_cut : ℝ) * (V_cut : ℝ)
          ≤ S ^ (1 / (2 : ℝ)) * S ^ (1 / (2 : ℝ)) :=
            mul_le_mul hU_le_S12 hU_le_S12 (Nat.cast_nonneg _) (by positivity)
        _ = S := by rw [← Real.rpow_add hS_pos]; norm_num
    have htI_both :
        (∑ d ∈ D_Q,
            |(∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), kTypeISum U_cut f_S1 z) -
              ((1 : ℝ) / (kPhi d : ℝ)) *
                ∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d), kTypeISum U_cut f_S1 z|) +
          (∑ d ∈ D_Q,
            |(∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z),
                kTypeISum (U_cut * V_cut) (kVaughanC U_cut V_cut) z) -
              ((1 : ℝ) / (kPhi d : ℝ)) *
                ∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d),
                  kTypeISum (U_cut * V_cut) (kVaughanC U_cut V_cut) z|) ≤
        8 * C_tI * c_hi_boxW ^ 2 * Real.log S *
          ((Q : ℝ) * S + S ^ 2 * (Q : ℝ) ^ (1 / (3 : ℝ)) * S ^ (1 / (3 : ℝ)) +
            (S + S ^ 2 * S ^ (1 / (3 : ℝ))) * (Real.log (Q : ℝ) + 1) ^ 4) := by
      have hmono : ∀ M : ℕ, (M : ℝ) ≤ S →
          (Q : ℝ) * (M : ℝ) +
            (c_hi_boxW * S) ^ 2 * (Q : ℝ) ^ (1 / (3 : ℝ)) * (M : ℝ) ^ (1 / (3 : ℝ)) +
            ((M : ℝ) + (c_hi_boxW * S) ^ 2 * (M : ℝ) ^ (1 / (3 : ℝ))) *
              (Real.log (Q : ℝ) + 1) ^ 4 ≤
          c_hi_boxW ^ 2 *
            ((Q : ℝ) * S + S ^ 2 * (Q : ℝ) ^ (1 / (3 : ℝ)) * S ^ (1 / (3 : ℝ)) +
              (S + S ^ 2 * S ^ (1 / (3 : ℝ))) * (Real.log (Q : ℝ) + 1) ^ 4) := by
        intro M hMS
        have hM13 : (M : ℝ) ^ (1 / (3 : ℝ)) ≤ S ^ (1 / (3 : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg M) hMS (by norm_num)
        have hchi2 : (1 : ℝ) ≤ c_hi_boxW ^ 2 := one_le_pow₀ hhi
        have h1 : (Q : ℝ) * (M : ℝ) ≤ c_hi_boxW ^ 2 * ((Q : ℝ) * S) := by
          calc (Q : ℝ) * (M : ℝ) ≤ 1 * ((Q : ℝ) * S) := by
                rw [one_mul]; exact mul_le_mul_of_nonneg_left hMS (Nat.cast_nonneg Q)
            _ ≤ c_hi_boxW ^ 2 * ((Q : ℝ) * S) :=
                mul_le_mul_of_nonneg_right hchi2 (by positivity)
        have h2 : (c_hi_boxW * S) ^ 2 * (Q : ℝ) ^ (1 / (3 : ℝ)) * (M : ℝ) ^ (1 / (3 : ℝ)) ≤
            c_hi_boxW ^ 2 * (S ^ 2 * (Q : ℝ) ^ (1 / (3 : ℝ)) * S ^ (1 / (3 : ℝ))) := by
          rw [mul_pow]
          exact (mul_le_mul_of_nonneg_left hM13
            (by positivity : 0 ≤ c_hi_boxW ^ 2 * S ^ 2 * (Q : ℝ) ^ (1 / (3 : ℝ)))).trans_eq
            (by ring)
        have h3 : ((M : ℝ) + (c_hi_boxW * S) ^ 2 * (M : ℝ) ^ (1 / (3 : ℝ))) *
              (Real.log (Q : ℝ) + 1) ^ 4 ≤
            c_hi_boxW ^ 2 * ((S + S ^ 2 * S ^ (1 / (3 : ℝ))) * (Real.log (Q : ℝ) + 1) ^ 4) := by
          have h3a : (M : ℝ) ≤ c_hi_boxW ^ 2 * S :=
            hMS.trans (le_mul_of_one_le_left hS_pos.le hchi2)
          have h3b : (c_hi_boxW * S) ^ 2 * (M : ℝ) ^ (1 / (3 : ℝ)) ≤
              c_hi_boxW ^ 2 * (S ^ 2 * S ^ (1 / (3 : ℝ))) := by
            rw [mul_pow]
            exact (mul_le_mul_of_nonneg_left hM13
              (by positivity : 0 ≤ c_hi_boxW ^ 2 * S ^ 2)).trans_eq (by ring)
          have hlogQ4_nn : 0 ≤ (Real.log (Q : ℝ) + 1) ^ 4 := by
            have := Real.log_natCast_nonneg Q; positivity
          exact (mul_le_mul_of_nonneg_right (show (M : ℝ) + (c_hi_boxW * S) ^ 2 *
              (M : ℝ) ^ (1 / (3 : ℝ)) ≤ c_hi_boxW ^ 2 * (S + S ^ 2 * S ^ (1 / (3 : ℝ))) by
            rw [mul_add]; linarith only [h3a, h3b]) hlogQ4_nn).trans_eq (by ring)
        rw [mul_add, mul_add]
        linarith only [h1, h2, h3]
      have hb1 := htI_1.trans (mul_le_mul_of_nonneg_left (hmono U_cut hU_le_S) (by positivity))
      have hb2 := htI_2.trans
        (mul_le_mul_of_nonneg_left (hmono (U_cut * V_cut) hUV_le_S) (by positivity))
      exact (add_le_add hb1 hb2).trans_eq (by ring)
    -- Boundary `E_r` bounds for `pwt`, `S1_rem`, and `kStraddleTerm`
    have hpwt_boxW : ∀ z ∈ boxW w, |CMGold.pwt z| ≤ 4 * Real.log S := by
      intro z hz
      by_cases hp : Prime z
      · unfold CMGold.pwt; rw [ite_eq_left hp]
        have hnz_pos : (0 : ℝ) < (CMGold.nrm z : ℝ) :=
          by exact_mod_cast (nrm_pos_iff z).2 hp.ne_zero
        rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
        have hle : (CMGold.nrm z : ℝ) ≤ Xw := by
          have h1 := (boxW_nrm_real_bounds hw.1 hz).2
          have hfrac : (5001 / 10000 : ℝ) ^ 3 ≤ 1 := by norm_num
          exact h1.trans (mul_le_of_le_one_left hXw_pos.le hfrac)
        exact (Real.log_le_log hnz_pos hle).trans (by linarith)
      · unfold CMGold.pwt; rw [ite_eq_right hp, abs_zero]; positivity
    have htau_boxW : ∀ z ∈ boxW w, (kTau z : ℝ) ≤ C_τ40 * Xw ^ (1 / (40 : ℝ)) := by
      intro z hz
      have hz0 : z ≠ 0 := by
        intro h0
        obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace K7))
        have hpos := boxW_pos hw.1 hz v0
        rw [h0] at hpos; simp at hpos
      have hle : (CMGold.nrm z : ℝ) ≤ Xw := by
        have h1 := (boxW_nrm_real_bounds hw.1 hz).2
        have hfrac : (5001 / 10000 : ℝ) ^ 3 ≤ 1 := by norm_num
        exact h1.trans (mul_le_of_le_one_left hXw_pos.le hfrac)
      exact (htau40 z hz0).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by norm_num))
          hC_τ40.le)
    have hstr_boxW : ∀ z ∈ boxW w,
        |kStraddleTerm U_cut V_cut V_hi z| ≤
          4 * C_τ40 ^ 2 * Real.log S * Xw ^ (1 / (20 : ℝ)) := by
      intro z hz
      have hz0 : z ≠ 0 := by
        intro h0
        obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace K7))
        have hpos := boxW_pos hw.1 hz v0
        rw [h0] at hpos; simp at hpos
      have hnn : 0 ≤ kStraddleTerm U_cut V_cut V_hi z :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
          (by unfold CMGold.pwt; split_ifs; exact Real.log_natCast_nonneg _; norm_num)
      rw [abs_of_nonneg hnn]
      unfold kStraddleTerm
      calc ∑ m ∈ (kDivisors z).filter
              (fun m => U_cut < CMGold.nrm m ∧ V_cut < CMGold.nrm (kDiv z m) ∧
                CMGold.nrm (kDiv z m) ≤ V_hi),
              |(kVaughanA U_cut m : ℝ)| * CMGold.pwt (kDiv z m)
          ≤ ∑ _m ∈ kDivisors z, (C_τ40 * Xw ^ (1 / (40 : ℝ))) * (4 * Real.log S) := by
            refine (Finset.sum_le_sum fun m hm => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => by positivity))
            have hmD := (Finset.mem_filter.1 hm).1
            have hmz := (mem_kDivisors.1 hmD).2.2
            have htm : |(kVaughanA U_cut m : ℝ)| ≤ C_τ40 * Xw ^ (1 / (40 : ℝ)) :=
              (abs_kVaughanA_le U_cut m).trans
                ((by exact_mod_cast kTau_le_of_dvd hz0 hmz : (kTau m : ℝ) ≤ _).trans
                  (htau_boxW z hz))
            have hpwt_k : CMGold.pwt (kDiv z m) ≤ 4 * Real.log S := by
              by_cases hpk : Prime (kDiv z m)
              · unfold CMGold.pwt; rw [ite_eq_left hpk]
                have hnk_pos : (0 : ℝ) < (CMGold.nrm (kDiv z m) : ℝ) :=
                  by exact_mod_cast (nrm_pos_iff _).2 hpk.ne_zero
                have h1 : (CMGold.nrm (kDiv z m) : ℝ) ≤ (CMGold.nrm z : ℝ) :=
                  by exact_mod_cast CMGold.nrm_le_of_dvd hz0 (kDiv_dvd hmz)
                have h2 : (CMGold.nrm z : ℝ) ≤ Xw := by
                  have h3 := (boxW_nrm_real_bounds hw.1 hz).2
                  have hfrac : (5001 / 10000 : ℝ) ^ 3 ≤ 1 := by norm_num
                  exact h3.trans (mul_le_of_le_one_left hXw_pos.le hfrac)
                exact (Real.log_le_log hnk_pos (h1.trans h2)).trans (by linarith)
              · unfold CMGold.pwt; rw [ite_eq_right hpk]; positivity
            exact mul_le_mul htm hpwt_k
              (by unfold CMGold.pwt; split_ifs; exact Real.log_natCast_nonneg _; norm_num)
              (by positivity)
        _ = (kTau z : ℝ) * ((C_τ40 * Xw ^ (1 / (40 : ℝ))) * (4 * Real.log S)) := by
            rw [Finset.sum_const, nsmul_eq_mul, kTau]
        _ ≤ (C_τ40 * Xw ^ (1 / (40 : ℝ))) * ((C_τ40 * Xw ^ (1 / (40 : ℝ))) * (4 * Real.log S)) :=
            mul_le_mul_of_nonneg_right (htau_boxW z hz) (by positivity)
        _ = 4 * C_τ40 ^ 2 * Real.log S * (Xw ^ (1 / (40 : ℝ)) * Xw ^ (1 / (40 : ℝ))) := by ring
        _ = 4 * C_τ40 ^ 2 * Real.log S * Xw ^ (1 / (20 : ℝ)) := by
            rw [← Real.rpow_add hXw_pos]; norm_num
    have hsd_pwt := hsdiff hw hnw2 hM0_1 hQ hr CMGold.pwt (4 * Real.log S) (by positivity) hpwt_boxW
    have hsd_tau := hsdiff hw hnw2 hM0_1 hQ hr (fun z => (7 : ℝ) * (kTau z : ℝ))
      (7 * C_τ40 * Xw ^ (1 / (40 : ℝ))) (by positivity)
      (fun z hz => by
        rw [abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left (htau_boxW z hz) (by norm_num)).trans_eq (by ring))
    have hsd_str := hsdiff hw hnw2 hM0_1 hQ hr (kStraddleTerm U_cut V_cut V_hi)
      (4 * C_τ40 ^ 2 * Real.log S * Xw ^ (1 / (20 : ℝ))) (by positivity) hstr_boxW
    -- Combine everything on cell `r`!
    have hop_r := houter_pwt hw hnw2 hM0_1 hQ hr (Q := Q)
    have htp_r := htypeII_pwt hw hnw2 hM0_1 hQ hV_ge1 hr (U := U_cut)
    have hcell_raw :
        ∑ d ∈ D_Q,
            |(∑ z ∈ B_r.filter (fun z => d ∣ w - z), CMGold.pwt z) -
              ((1 : ℝ) / (kPhi d : ℝ)) *
                ∑ z ∈ B_r.filter (fun z => IsCoprime z d), CMGold.pwt z| ≤
          (∑ d ∈ D_Q,
            (|∑ z ∈ E_r.filter (fun z => d ∣ w - z), CMGold.pwt z| +
              ((1 : ℝ) / (kPhi d : ℝ)) * |∑ z ∈ E_r.filter (fun z => IsCoprime z d), CMGold.pwt z|)) +
          (∑ d ∈ D_Q,
            (|∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), (CMGold.pwt z - CMGold.wt z)| +
              ((1 : ℝ) / (kPhi d : ℝ)) *
                |∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d),
                  (CMGold.pwt z - CMGold.wt z)|)) +
          ((∑ d ∈ D_Q,
              |(∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), kTypeISum U_cut f_S1 z) -
                ((1 : ℝ) / (kPhi d : ℝ)) *
                  ∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d), kTypeISum U_cut f_S1 z|) +
            (∑ d ∈ D_Q,
              |(∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z),
                  kTypeISum (U_cut * V_cut) (kVaughanC U_cut V_cut) z) -
                ((1 : ℝ) / (kPhi d : ℝ)) *
                  ∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d),
                    kTypeISum (U_cut * V_cut) (kVaughanC U_cut V_cut) z|)) +
          (∑ d ∈ D_Q,
            (|∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), kTypeIIPrimePowDiff U_cut V_cut z| +
              ((1 : ℝ) / (kPhi d : ℝ)) *
                |∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d),
                  kTypeIIPrimePowDiff U_cut V_cut z|)) +
          (∑ d ∈ D_Q,
            |(∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), (kConv α_r β_S z).re) -
              ((1 : ℝ) / (kPhi d : ℝ)) *
                ∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d), (kConv α_r β_S z).re|) +
          (∑ d ∈ D_Q,
            (|∑ z ∈ E_r.filter (fun z => d ∣ w - z), (7 : ℝ) * (kTau z : ℝ)| +
              ((1 : ℝ) / (kPhi d : ℝ)) *
                |∑ z ∈ E_r.filter (fun z => IsCoprime z d), (7 : ℝ) * (kTau z : ℝ)|)) +
          (∑ d ∈ D_Q,
            (|∑ z ∈ E_r.filter (fun z => d ∣ w - z), kStraddleTerm U_cut V_cut V_hi z| +
              ((1 : ℝ) / (kPhi d : ℝ)) *
                |∑ z ∈ E_r.filter (fun z => IsCoprime z d), kStraddleTerm U_cut V_cut V_hi z|)) +
          (7 / (M0 : ℝ)) *
            (∑ d ∈ D_Q,
              ((∑ z ∈ B_r.filter (fun z => d ∣ w - z), (kTau z : ℝ)) +
                ((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ B_r, (kTau z : ℝ))) +
          (∑ d ∈ D_Q,
            ((∑ z ∈ B_r.filter (fun z => d ∣ w - z), kStraddleTerm U_cut V_cut V_hi z) +
              ((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ B_r, kStraddleTerm U_cut V_cut V_hi z)) := by
      -- Prove term-by-term for each `d ∈ D_Q`, then sum over `d ∈ D_Q`
      have hper_d_r : ∀ d ∈ D_Q,
          |(∑ z ∈ B_r.filter (fun z => d ∣ w - z), CMGold.pwt z) -
              ((1 : ℝ) / (kPhi d : ℝ)) *
                ∑ z ∈ B_r.filter (fun z => IsCoprime z d), CMGold.pwt z| ≤
            (|∑ z ∈ E_r.filter (fun z => d ∣ w - z), CMGold.pwt z| +
              ((1 : ℝ) / (kPhi d : ℝ)) * |∑ z ∈ E_r.filter (fun z => IsCoprime z d), CMGold.pwt z|) +
            (|∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), (CMGold.pwt z - CMGold.wt z)| +
              ((1 : ℝ) / (kPhi d : ℝ)) *
                |∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d),
                  (CMGold.pwt z - CMGold.wt z)|) +
            (|(∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), kTypeISum U_cut f_S1 z) -
                ((1 : ℝ) / (kPhi d : ℝ)) *
                  ∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d), kTypeISum U_cut f_S1 z| +
              |(∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z),
                  kTypeISum (U_cut * V_cut) (kVaughanC U_cut V_cut) z) -
                ((1 : ℝ) / (kPhi d : ℝ)) *
                  ∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d),
                    kTypeISum (U_cut * V_cut) (kVaughanC U_cut V_cut) z|) +
            (|∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), kTypeIIPrimePowDiff U_cut V_cut z| +
              ((1 : ℝ) / (kPhi d : ℝ)) *
                |∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d),
                  kTypeIIPrimePowDiff U_cut V_cut z|) +
            |(∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), (kConv α_r β_S z).re) -
              ((1 : ℝ) / (kPhi d : ℝ)) *
                ∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d), (kConv α_r β_S z).re| +
            (|∑ z ∈ E_r.filter (fun z => d ∣ w - z), (7 : ℝ) * (kTau z : ℝ)| +
              ((1 : ℝ) / (kPhi d : ℝ)) *
                |∑ z ∈ E_r.filter (fun z => IsCoprime z d), (7 : ℝ) * (kTau z : ℝ)|) +
            (|∑ z ∈ E_r.filter (fun z => d ∣ w - z), kStraddleTerm U_cut V_cut V_hi z| +
              ((1 : ℝ) / (kPhi d : ℝ)) *
                |∑ z ∈ E_r.filter (fun z => IsCoprime z d), kStraddleTerm U_cut V_cut V_hi z|) +
            (7 / (M0 : ℝ)) *
              ((∑ z ∈ B_r.filter (fun z => d ∣ w - z), (kTau z : ℝ)) +
                ((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ B_r, (kTau z : ℝ)) +
            ((∑ z ∈ B_r.filter (fun z => d ∣ w - z), kStraddleTerm U_cut V_cut V_hi z) +
              ((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ B_r, kStraddleTerm U_cut V_cut V_hi z) := by
        intro d hd
        have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_kPrimaryBall.1 (Finset.mem_filter.1 hd).1).1
        have hphi_pos : (0 : ℝ) < (kPhi d : ℝ) := by exact_mod_cast kPhi_pos hd0
        -- Helper: split any filter on `embBox L_r U_r` into `B_r` and `E_r`
        have hsdiff_filt : ∀ (P : 𝓞 K7 → Prop) [DecidablePred P] (h : 𝓞 K7 → ℝ),
            ∑ z ∈ (embBox L_r U_r).filter P, h z =
              ∑ z ∈ B_r.filter P, h z + ∑ z ∈ E_r.filter P, h z := by
          intro P _ h
          have hsub_P : B_r.filter P ⊆ (embBox L_r U_r).filter P :=
            Finset.filter_subset_filter P hsub_BE
          have heq_E : (embBox L_r U_r).filter P \ B_r.filter P = E_r.filter P := by
            ext z; simp only [E_r, Finset.mem_sdiff, Finset.mem_filter]; tauto
          rw [← Finset.sum_sdiff hsub_P, heq_E, add_comm]
        -- Rewrite `∑_{embBox L_r U_r} pwt` via `hvaughan_pt`
        have hv_sum : ∀ (P : 𝓞 K7 → Prop) [DecidablePred P],
            ∑ z ∈ (embBox L_r U_r).filter P, CMGold.pwt z =
              (∑ z ∈ (embBox L_r U_r).filter P, (CMGold.pwt z - CMGold.wt z)) +
              (∑ z ∈ (embBox L_r U_r).filter P, kTypeISum U_cut f_S1 z) +
              (∑ z ∈ B_r.filter P, S1_rem z) + (∑ z ∈ E_r.filter P, S1_rem z) -
              (∑ z ∈ (embBox L_r U_r).filter P, kTypeISum (U_cut * V_cut) (kVaughanC U_cut V_cut) z) -
              (∑ z ∈ (embBox L_r U_r).filter P, kTypeIIPrimePowDiff U_cut V_cut z) -
              (∑ z ∈ B_r.filter P, Δ_str z) - (∑ z ∈ E_r.filter P, Δ_str z) -
              (∑ z ∈ (embBox L_r U_r).filter P, (kConv α_r β_S z).re) := by
          intro P _
          have hc : ∑ z ∈ (embBox L_r U_r).filter P, CMGold.pwt z =
              ∑ z ∈ (embBox L_r U_r).filter P,
                ((CMGold.pwt z - CMGold.wt z) +
                  kTypeISum U_cut f_S1 z + S1_rem z -
                  kTypeISum (U_cut * V_cut) (kVaughanC U_cut V_cut) z -
                  kTypeIIPrimePowDiff U_cut V_cut z -
                  Δ_str z -
                  (kConv α_r β_S z).re) :=
            Finset.sum_congr rfl fun z hz => hvaughan_pt z (Finset.mem_filter.1 hz).1
          rw [hc]
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
            hsdiff_filt P S1_rem, hsdiff_filt P Δ_str]
          ring
        -- Bound `|∑_{E_r.filter P} S1_rem|` and `|∑_{E_r.filter P} Δ_str|` and `B_r` pieces
        have hrem_E : ∀ (P : 𝓞 K7 → Prop) [DecidablePred P],
            |∑ z ∈ E_r.filter P, S1_rem z| ≤
              |∑ z ∈ E_r.filter P, (7 : ℝ) * (kTau z : ℝ)| := by
          intro P _
          have hnn : 0 ≤ ∑ z ∈ E_r.filter P, (7 : ℝ) * (kTau z : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          rw [abs_of_nonneg hnn]
          refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => ?_)
          have hzE : z ∈ embBox L_r U_r := Finset.sdiff_subset (Finset.mem_filter.1 hz).1
          have h7M : 7 / (M0 : ℝ) ≤ 7 := div_le_self (by norm_num) (by exact_mod_cast hM0_1)
          exact (hS1_rem_pt z hzE).trans (mul_le_mul_of_nonneg_right h7M (Nat.cast_nonneg _))
        have hstr_E : ∀ (P : 𝓞 K7 → Prop) [DecidablePred P],
            |∑ z ∈ E_r.filter P, Δ_str z| ≤
              |∑ z ∈ E_r.filter P, kStraddleTerm U_cut V_cut V_hi z| := by
          intro P _
          have hnn : 0 ≤ ∑ z ∈ E_r.filter P, kStraddleTerm U_cut V_cut V_hi z :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
              (by unfold CMGold.pwt; split_ifs; exact Real.log_natCast_nonneg _; norm_num)
          rw [abs_of_nonneg hnn]
          refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => ?_)
          exact hΔ_str_pt z (Finset.sdiff_subset (Finset.mem_filter.1 hz).1)
        have hrem_B1 : |∑ z ∈ B_r.filter (fun z => d ∣ w - z), S1_rem z| ≤
            (7 / (M0 : ℝ)) * ∑ z ∈ B_r.filter (fun z => d ∣ w - z), (kTau z : ℝ) := by
          rw [Finset.mul_sum]
          exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz =>
            hS1_rem_pt z (hsub_BE (Finset.mem_filter.1 hz).1))
        have hrem_B2 : |∑ z ∈ B_r.filter (fun z => IsCoprime z d), S1_rem z| ≤
            (7 / (M0 : ℝ)) * ∑ z ∈ B_r, (kTau z : ℝ) := by
          calc |∑ z ∈ B_r.filter (fun z => IsCoprime z d), S1_rem z|
              ≤ ∑ z ∈ B_r.filter (fun z => IsCoprime z d), (7 / (M0 : ℝ)) * (kTau z : ℝ) :=
                (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz =>
                  hS1_rem_pt z (hsub_BE (Finset.mem_filter.1 hz).1))
            _ ≤ ∑ z ∈ B_r, (7 / (M0 : ℝ)) * (kTau z : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => by positivity)
            _ = (7 / (M0 : ℝ)) * ∑ z ∈ B_r, (kTau z : ℝ) := (Finset.mul_sum _ _ _).symm
        have hstr_B1 : |∑ z ∈ B_r.filter (fun z => d ∣ w - z), Δ_str z| ≤
            ∑ z ∈ B_r.filter (fun z => d ∣ w - z), kStraddleTerm U_cut V_cut V_hi z :=
          (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz =>
            hΔ_str_pt z (hsub_BE (Finset.mem_filter.1 hz).1))
        have hstr_B2 : |∑ z ∈ B_r.filter (fun z => IsCoprime z d), Δ_str z| ≤
            ∑ z ∈ B_r, kStraddleTerm U_cut V_cut V_hi z := by
          calc |∑ z ∈ B_r.filter (fun z => IsCoprime z d), Δ_str z|
              ≤ ∑ z ∈ B_r.filter (fun z => IsCoprime z d), kStraddleTerm U_cut V_cut V_hi z :=
                (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz =>
                  hΔ_str_pt z (hsub_BE (Finset.mem_filter.1 hz).1))
            _ ≤ ∑ z ∈ B_r, kStraddleTerm U_cut V_cut V_hi z :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
                    (by unfold CMGold.pwt; split_ifs; exact Real.log_natCast_nonneg _; norm_num))
        -- Algebraic identity for LHS difference
        have hlhs_id :
            (∑ z ∈ B_r.filter (fun z => d ∣ w - z), CMGold.pwt z) -
                ((1 : ℝ) / (kPhi d : ℝ)) *
                  ∑ z ∈ B_r.filter (fun z => IsCoprime z d), CMGold.pwt z =
              -(∑ z ∈ E_r.filter (fun z => d ∣ w - z), CMGold.pwt z) +
              ((1 : ℝ) / (kPhi d : ℝ)) *
                (∑ z ∈ E_r.filter (fun z => IsCoprime z d), CMGold.pwt z) +
              (∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), (CMGold.pwt z - CMGold.wt z)) -
              ((1 : ℝ) / (kPhi d : ℝ)) *
                (∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d),
                  (CMGold.pwt z - CMGold.wt z)) +
              ((∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), kTypeISum U_cut f_S1 z) -
                ((1 : ℝ) / (kPhi d : ℝ)) *
                  ∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d), kTypeISum U_cut f_S1 z) -
              ((∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z),
                  kTypeISum (U_cut * V_cut) (kVaughanC U_cut V_cut) z) -
                ((1 : ℝ) / (kPhi d : ℝ)) *
                  ∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d),
                    kTypeISum (U_cut * V_cut) (kVaughanC U_cut V_cut) z) -
              (∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), kTypeIIPrimePowDiff U_cut V_cut z) +
              ((1 : ℝ) / (kPhi d : ℝ)) *
                (∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d),
                  kTypeIIPrimePowDiff U_cut V_cut z) -
              ((∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), (kConv α_r β_S z).re) -
                ((1 : ℝ) / (kPhi d : ℝ)) *
                  ∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d), (kConv α_r β_S z).re) +
              (∑ z ∈ E_r.filter (fun z => d ∣ w - z), S1_rem z) -
              ((1 : ℝ) / (kPhi d : ℝ)) *
                (∑ z ∈ E_r.filter (fun z => IsCoprime z d), S1_rem z) -
              (∑ z ∈ E_r.filter (fun z => d ∣ w - z), Δ_str z) +
              ((1 : ℝ) / (kPhi d : ℝ)) *
                (∑ z ∈ E_r.filter (fun z => IsCoprime z d), Δ_str z) +
              (∑ z ∈ B_r.filter (fun z => d ∣ w - z), S1_rem z) -
              ((1 : ℝ) / (kPhi d : ℝ)) *
                (∑ z ∈ B_r.filter (fun z => IsCoprime z d), S1_rem z) -
              (∑ z ∈ B_r.filter (fun z => d ∣ w - z), Δ_str z) +
              ((1 : ℝ) / (kPhi d : ℝ)) *
                (∑ z ∈ B_r.filter (fun z => IsCoprime z d), Δ_str z) := by
          have h1 := hsdiff_filt (fun z => d ∣ w - z) CMGold.pwt
          have h2 := hsdiff_filt (fun z => IsCoprime z d) CMGold.pwt
          have hv1 := hv_sum (fun z => d ∣ w - z)
          have hv2 := hv_sum (fun z => IsCoprime z d)
          have hB1 : ∑ z ∈ B_r.filter (fun z => d ∣ w - z), CMGold.pwt z =
              (∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), CMGold.pwt z) -
                (∑ z ∈ E_r.filter (fun z => d ∣ w - z), CMGold.pwt z) := by
            linarith only [h1]
          have hB2 : ∑ z ∈ B_r.filter (fun z => IsCoprime z d), CMGold.pwt z =
              (∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d), CMGold.pwt z) -
                (∑ z ∈ E_r.filter (fun z => IsCoprime z d), CMGold.pwt z) := by
            linarith only [h2]
          rw [hB1, hB2, hv1, hv2]
          ring
        rw [hlhs_id]
        -- 17-term triangle inequality helper
        have htri17 : ∀ (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 : ℝ),
            |(-a1) + a2 + a3 - a4 + a5 - a6 - a7 + a8 - a9 +
              a10 - a11 - a12 + a13 + a14 - a15 - a16 + a17| ≤
            |a1| + |a2| + |a3| + |a4| + |a5| + |a6| + |a7| + |a8| + |a9| +
              |a10| + |a11| + |a12| + |a13| + |a14| + |a15| + |a16| + |a17| := by
          intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
          have h_step : ∀ x y : ℝ, |x + y| ≤ |x| + |y| ∧ |x - y| ≤ |x| + |y| := fun x y =>
            ⟨abs_add_le x y, abs_sub x y⟩
          linarith only [(h_step (-a1 + a2 + a3 - a4 + a5 - a6 - a7 + a8 - a9 + a10 - a11 - a12 + a13 + a14 - a15 - a16) a17).1,
            (h_step (-a1 + a2 + a3 - a4 + a5 - a6 - a7 + a8 - a9 + a10 - a11 - a12 + a13 + a14 - a15) a16).2,
            (h_step (-a1 + a2 + a3 - a4 + a5 - a6 - a7 + a8 - a9 + a10 - a11 - a12 + a13 + a14) a15).2,
            (h_step (-a1 + a2 + a3 - a4 + a5 - a6 - a7 + a8 - a9 + a10 - a11 - a12 + a13) a14).1,
            (h_step (-a1 + a2 + a3 - a4 + a5 - a6 - a7 + a8 - a9 + a10 - a11 - a12) a13).1,
            (h_step (-a1 + a2 + a3 - a4 + a5 - a6 - a7 + a8 - a9 + a10 - a11) a12).2,
            (h_step (-a1 + a2 + a3 - a4 + a5 - a6 - a7 + a8 - a9 + a10) a11).2,
            (h_step (-a1 + a2 + a3 - a4 + a5 - a6 - a7 + a8 - a9) a10).1,
            (h_step (-a1 + a2 + a3 - a4 + a5 - a6 - a7 + a8) a9).2,
            (h_step (-a1 + a2 + a3 - a4 + a5 - a6 - a7) a8).1,
            (h_step (-a1 + a2 + a3 - a4 + a5 - a6) a7).2,
            (h_step (-a1 + a2 + a3 - a4 + a5) a6).2,
            (h_step (-a1 + a2 + a3 - a4) a5).1,
            (h_step (-a1 + a2 + a3) a4).2,
            (h_step (-a1 + a2) a3).1,
            (h_step (-a1) a2).1,
            abs_neg a1]
        refine (htri17 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
        simp only [abs_mul, abs_of_pos (one_div_pos.2 hphi_pos)]
        have hm_remE1 := hrem_E (fun z => d ∣ w - z)
        have hm_remE2 := mul_le_mul_of_nonneg_left (hrem_E (fun z => IsCoprime z d)) (by positivity : 0 ≤ (1 : ℝ) / (kPhi d : ℝ))
        have hm_strE1 := hstr_E (fun z => d ∣ w - z)
        have hm_strE2 := mul_le_mul_of_nonneg_left (hstr_E (fun z => IsCoprime z d)) (by positivity : 0 ≤ (1 : ℝ) / (kPhi d : ℝ))
        have hm_remB2 :
            ((1 : ℝ) / (kPhi d : ℝ)) *
              |∑ z ∈ B_r.filter (fun z => IsCoprime z d), S1_rem z| ≤
            (7 / (M0 : ℝ)) * (((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ B_r, (kTau z : ℝ)) := by
          refine (mul_le_mul_of_nonneg_left hrem_B2
            (by positivity : 0 ≤ (1 : ℝ) / (kPhi d : ℝ))).trans_eq ?_
          ring
        have hm_strB2 := mul_le_mul_of_nonneg_left hstr_B2 (by positivity : 0 ≤ (1 : ℝ) / (kPhi d : ℝ))
        rw [mul_add ((7 : ℝ) / (M0 : ℝ))]
        linarith only [hm_remE1, hm_remE2, hm_strE1, hm_strE2, hrem_B1, hm_remB2, hstr_B1, hm_strB2]
      refine (Finset.sum_le_sum hper_d_r).trans (le_of_eq ?_)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    -- Multiply `hcell_raw` by `1 / Real.log N_r` (`≤ 1` on cell-wise terms, `≤ (2/3) / Real.log S` on interior terms)
    have hsd_tot :
        (∑ d ∈ D_Q,
            (|∑ z ∈ E_r.filter (fun z => d ∣ w - z), CMGold.pwt z| +
              ((1 : ℝ) / (kPhi d : ℝ)) * |∑ z ∈ E_r.filter (fun z => IsCoprime z d), CMGold.pwt z|)) +
          (∑ d ∈ D_Q,
            (|∑ z ∈ E_r.filter (fun z => d ∣ w - z), (7 : ℝ) * (kTau z : ℝ)| +
              ((1 : ℝ) / (kPhi d : ℝ)) *
                |∑ z ∈ E_r.filter (fun z => IsCoprime z d), (7 : ℝ) * (kTau z : ℝ)|)) +
          (∑ d ∈ D_Q,
            (|∑ z ∈ E_r.filter (fun z => d ∣ w - z), kStraddleTerm U_cut V_cut V_hi z| +
              ((1 : ℝ) / (kPhi d : ℝ)) *
                |∑ z ∈ E_r.filter (fun z => IsCoprime z d), kStraddleTerm U_cut V_cut V_hi z|)) ≤
        16 * C_sd * (1 + 7 * C_τ40 + C_τ40 ^ 2) * Real.log S *
          Xw ^ (2 / (3 : ℝ)) * Xw ^ (1 / (20 : ℝ)) *
          (Xw ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2) := by
      have hXw_1_le20 : (1 : ℝ) ≤ Xw ^ (1 / (20 : ℝ)) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      have hXw_40_le20 : Xw ^ (1 / (40 : ℝ)) ≤ Xw ^ (1 / (20 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hcomm : 0 ≤ Xw ^ (2 / (3 : ℝ)) * (Xw ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2) := by
        have := Real.log_natCast_nonneg Q; positivity
      have h1 : C_sd * (4 * Real.log S) ≤
          16 * C_sd * 1 * Real.log S * Xw ^ (1 / (20 : ℝ)) := by
        have ha : 4 * C_sd * Real.log S * 1 ≤ 4 * C_sd * Real.log S * Xw ^ (1 / (20 : ℝ)) :=
          mul_le_mul_of_nonneg_left hXw_1_le20 (by positivity)
        have hb : 0 ≤ C_sd * Real.log S * Xw ^ (1 / (20 : ℝ)) := by positivity
        linarith only [ha, hb]
      have h2 : C_sd * (7 * C_τ40 * Xw ^ (1 / (40 : ℝ))) ≤
          16 * C_sd * (7 * C_τ40) * Real.log S * Xw ^ (1 / (20 : ℝ)) := by
        have ha : Xw ^ (1 / (40 : ℝ)) ≤ Real.log S * Xw ^ (1 / (20 : ℝ)) :=
          hXw_40_le20.trans (le_mul_of_one_le_left (by positivity) hlogS_ge1)
        have hb : C_sd * (7 * C_τ40 * Xw ^ (1 / (40 : ℝ))) ≤
            C_sd * (7 * C_τ40) * Real.log S * Xw ^ (1 / (20 : ℝ)) := by
          calc C_sd * (7 * C_τ40 * Xw ^ (1 / (40 : ℝ)))
              = (7 * C_sd * C_τ40) * Xw ^ (1 / (40 : ℝ)) := by ring
            _ ≤ (7 * C_sd * C_τ40) * (Real.log S * Xw ^ (1 / (20 : ℝ))) :=
                mul_le_mul_of_nonneg_left ha (by positivity)
            _ = C_sd * (7 * C_τ40) * Real.log S * Xw ^ (1 / (20 : ℝ)) := by ring
        have hc : 0 ≤ C_sd * (7 * C_τ40) * Real.log S * Xw ^ (1 / (20 : ℝ)) := by positivity
        have heq16 : 16 * C_sd * (7 * C_τ40) * Real.log S * Xw ^ (1 / (20 : ℝ)) =
            16 * (C_sd * (7 * C_τ40) * Real.log S * Xw ^ (1 / (20 : ℝ))) := by ring
        rw [heq16]; linarith only [hb, hc]
      have h3 : C_sd * (4 * C_τ40 ^ 2 * Real.log S * Xw ^ (1 / (20 : ℝ))) ≤
          16 * C_sd * (C_τ40 ^ 2) * Real.log S * Xw ^ (1 / (20 : ℝ)) := by
        have hc : 0 ≤ C_sd * C_τ40 ^ 2 * Real.log S * Xw ^ (1 / (20 : ℝ)) := by positivity
        have heq : C_sd * (4 * C_τ40 ^ 2 * Real.log S * Xw ^ (1 / (20 : ℝ))) =
            4 * (C_sd * C_τ40 ^ 2 * Real.log S * Xw ^ (1 / (20 : ℝ))) := by ring
        have heq2 : 16 * C_sd * (C_τ40 ^ 2) * Real.log S * Xw ^ (1 / (20 : ℝ)) =
            16 * (C_sd * C_τ40 ^ 2 * Real.log S * Xw ^ (1 / (20 : ℝ))) := by ring
        rw [heq, heq2]; linarith only [hc]
      have h1' := mul_le_mul_of_nonneg_right h1 hcomm
      have h2' := mul_le_mul_of_nonneg_right h2 hcomm
      have h3' := mul_le_mul_of_nonneg_right h3 hcomm
      have hsd123 := (add_le_add (add_le_add (hsd_pwt.trans (le_trans (le_of_eq (by ring)) h1'))
        (hsd_tau.trans (le_trans (le_of_eq (by ring)) h2')))
        (hsd_str.trans (le_trans (le_of_eq (by ring)) h3')))
      exact hsd123.trans_eq (by ring)
    have hmul_raw := mul_le_mul_of_nonneg_left hcell_raw
      (one_div_pos.2 (zero_lt_one.trans (hlogNr_pos r hr))).le
    refine hmul_raw.trans ?_
    have h7_coeff : (1 / Real.log N_r) * (7 / (M0 : ℝ)) ≤ 5 / ((M0 : ℝ) * Real.log S) := by
      calc (1 / Real.log N_r) * (7 / (M0 : ℝ))
          ≤ ((2 / 3 : ℝ) / Real.log S) * (7 / (M0 : ℝ)) :=
            mul_le_mul_of_nonneg_right hinv_logNr_le_S (by positivity)
        _ = (14 / 3 : ℝ) / ((M0 : ℝ) * Real.log S) := by ring
        _ ≤ 5 / ((M0 : ℝ) * Real.log S) :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have h1_coeff : 1 / Real.log N_r ≤ 1 / Real.log S :=
      hinv_logNr_le_S.trans (div_le_div_of_nonneg_right (by norm_num) hlogS_pos.le)
    have hint1_nn :
        0 ≤ ∑ d ∈ D_Q,
          ((∑ z ∈ B_r.filter (fun z => d ∣ w - z), (kTau z : ℝ)) +
            ((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ B_r, (kTau z : ℝ)) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hint2_nn :
        0 ≤ ∑ d ∈ D_Q,
          ((∑ z ∈ B_r.filter (fun z => d ∣ w - z), kStraddleTerm U_cut V_cut V_hi z) +
            ((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ B_r, kStraddleTerm U_cut V_cut V_hi z) :=
      Finset.sum_nonneg fun _ _ => add_nonneg
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
          (by unfold CMGold.pwt; split_ifs; exact Real.log_natCast_nonneg _; norm_num))
        (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
            (by unfold CMGold.pwt; split_ifs; exact Real.log_natCast_nonneg _; norm_num)))
    have hcell_pos_part :
        (1 / Real.log N_r) *
            ((∑ d ∈ D_Q,
                (|∑ z ∈ E_r.filter (fun z => d ∣ w - z), CMGold.pwt z| +
                  ((1 : ℝ) / (kPhi d : ℝ)) * |∑ z ∈ E_r.filter (fun z => IsCoprime z d), CMGold.pwt z|)) +
              (∑ d ∈ D_Q,
                (|∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), (CMGold.pwt z - CMGold.wt z)| +
                  ((1 : ℝ) / (kPhi d : ℝ)) *
                    |∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d),
                      (CMGold.pwt z - CMGold.wt z)|)) +
              ((∑ d ∈ D_Q,
                  |(∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), kTypeISum U_cut f_S1 z) -
                    ((1 : ℝ) / (kPhi d : ℝ)) *
                      ∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d), kTypeISum U_cut f_S1 z|) +
                (∑ d ∈ D_Q,
                  |(∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z),
                      kTypeISum (U_cut * V_cut) (kVaughanC U_cut V_cut) z) -
                    ((1 : ℝ) / (kPhi d : ℝ)) *
                      ∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d),
                        kTypeISum (U_cut * V_cut) (kVaughanC U_cut V_cut) z|)) +
              (∑ d ∈ D_Q,
                (|∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), kTypeIIPrimePowDiff U_cut V_cut z| +
                  ((1 : ℝ) / (kPhi d : ℝ)) *
                    |∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d),
                      kTypeIIPrimePowDiff U_cut V_cut z|)) +
              (∑ d ∈ D_Q,
                |(∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), (kConv α_r β_S z).re) -
                  ((1 : ℝ) / (kPhi d : ℝ)) *
                    ∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d), (kConv α_r β_S z).re|) +
              (∑ d ∈ D_Q,
                (|∑ z ∈ E_r.filter (fun z => d ∣ w - z), (7 : ℝ) * (kTau z : ℝ)| +
                  ((1 : ℝ) / (kPhi d : ℝ)) *
                    |∑ z ∈ E_r.filter (fun z => IsCoprime z d), (7 : ℝ) * (kTau z : ℝ)|)) +
              (∑ d ∈ D_Q,
                (|∑ z ∈ E_r.filter (fun z => d ∣ w - z), kStraddleTerm U_cut V_cut V_hi z| +
                  ((1 : ℝ) / (kPhi d : ℝ)) *
                    |∑ z ∈ E_r.filter (fun z => IsCoprime z d), kStraddleTerm U_cut V_cut V_hi z|))) ≤
          C_bilin * Xw / (Real.log S) ^ A_bilin +
            8 * C_tI * c_hi_boxW ^ 2 * Real.log S *
              ((Q : ℝ) * S + S ^ 2 * (Q : ℝ) ^ (1 / (3 : ℝ)) * S ^ (1 / (3 : ℝ)) +
                (S + S ^ 2 * S ^ (1 / (3 : ℝ))) * (Real.log (Q : ℝ) + 1) ^ 4) +
            C_op * Xw ^ (1 / (2 : ℝ)) * (Real.log Xw + 1) ^ 2 *
              (Xw ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2) +
            C_tp * (Xw ^ (81 / (80 : ℝ)) / Real.sqrt (V_cut : ℝ)) *
              (Real.log Xw + 1) ^ 2 *
              (Xw ^ (1 / (80 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2) +
            16 * C_sd * (1 + 7 * C_τ40 + C_τ40 ^ 2) * Real.log S *
              Xw ^ (2 / (3 : ℝ)) * Xw ^ (1 / (20 : ℝ)) *
              (Xw ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2) := by
      have hbig_le :
          (∑ d ∈ D_Q,
              (|∑ z ∈ E_r.filter (fun z => d ∣ w - z), CMGold.pwt z| +
                ((1 : ℝ) / (kPhi d : ℝ)) * |∑ z ∈ E_r.filter (fun z => IsCoprime z d), CMGold.pwt z|)) +
            (∑ d ∈ D_Q,
              (|∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), (CMGold.pwt z - CMGold.wt z)| +
                ((1 : ℝ) / (kPhi d : ℝ)) *
                  |∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d),
                    (CMGold.pwt z - CMGold.wt z)|)) +
            ((∑ d ∈ D_Q,
                |(∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), kTypeISum U_cut f_S1 z) -
                  ((1 : ℝ) / (kPhi d : ℝ)) *
                    ∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d), kTypeISum U_cut f_S1 z|) +
              (∑ d ∈ D_Q,
                |(∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z),
                    kTypeISum (U_cut * V_cut) (kVaughanC U_cut V_cut) z) -
                  ((1 : ℝ) / (kPhi d : ℝ)) *
                    ∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d),
                      kTypeISum (U_cut * V_cut) (kVaughanC U_cut V_cut) z|)) +
            (∑ d ∈ D_Q,
              (|∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), kTypeIIPrimePowDiff U_cut V_cut z| +
                ((1 : ℝ) / (kPhi d : ℝ)) *
                  |∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d),
                    kTypeIIPrimePowDiff U_cut V_cut z|)) +
            (∑ d ∈ D_Q,
              |(∑ z ∈ (embBox L_r U_r).filter (fun z => d ∣ w - z), (kConv α_r β_S z).re) -
                ((1 : ℝ) / (kPhi d : ℝ)) *
                  ∑ z ∈ (embBox L_r U_r).filter (fun z => IsCoprime z d), (kConv α_r β_S z).re|) +
            (∑ d ∈ D_Q,
              (|∑ z ∈ E_r.filter (fun z => d ∣ w - z), (7 : ℝ) * (kTau z : ℝ)| +
                ((1 : ℝ) / (kPhi d : ℝ)) *
                  |∑ z ∈ E_r.filter (fun z => IsCoprime z d), (7 : ℝ) * (kTau z : ℝ)|)) +
            (∑ d ∈ D_Q,
              (|∑ z ∈ E_r.filter (fun z => d ∣ w - z), kStraddleTerm U_cut V_cut V_hi z| +
                ((1 : ℝ) / (kPhi d : ℝ)) *
                  |∑ z ∈ E_r.filter (fun z => IsCoprime z d), kStraddleTerm U_cut V_cut V_hi z|)) ≤
          C_bilin * Xw / (Real.log S) ^ A_bilin +
            8 * C_tI * c_hi_boxW ^ 2 * Real.log S *
              ((Q : ℝ) * S + S ^ 2 * (Q : ℝ) ^ (1 / (3 : ℝ)) * S ^ (1 / (3 : ℝ)) +
                (S + S ^ 2 * S ^ (1 / (3 : ℝ))) * (Real.log (Q : ℝ) + 1) ^ 4) +
            C_op * Xw ^ (1 / (2 : ℝ)) * (Real.log Xw + 1) ^ 2 *
              (Xw ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2) +
            C_tp * (Xw ^ (81 / (80 : ℝ)) / Real.sqrt (V_cut : ℝ)) *
              (Real.log Xw + 1) ^ 2 *
              (Xw ^ (1 / (80 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2) +
            16 * C_sd * (1 + 7 * C_τ40 + C_τ40 ^ 2) * Real.log S *
              Xw ^ (2 / (3 : ℝ)) * Xw ^ (1 / (20 : ℝ)) *
              (Xw ^ (1 / (40 : ℝ)) + (Real.log (Q : ℝ) + 1) ^ 2) := by
        linarith only [hsd_tot, hop_r, htI_both, htp_r, hbilin_r]
      refine (mul_le_of_le_one_left ?_ hinv_logNr_le1).trans hbig_le
      refine add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg ?_ ?_) (add_nonneg ?_ ?_)) ?_) ?_) ?_) ?_
      all_goals exact Finset.sum_nonneg fun _ _ => by positivity
    have hb_int1 := mul_le_mul_of_nonneg_right h7_coeff hint1_nn
    have hb_int2 := mul_le_mul_of_nonneg_right h1_coeff hint2_nn
    rw [mul_add (1 / Real.log N_r), mul_add (1 / Real.log N_r),
      ← mul_assoc (1 / Real.log N_r) (7 / (M0 : ℝ))]
    exact (add_le_add (add_le_add hcell_pos_part hb_int1) hb_int2)
  -- Step 3: Sum `hcell_pwt_bound` over `r ∈ gridIdx M0` (`card = M0^3`) and absorb into `C_large * Xw / (Real.log Xw)^A`
  have hcollapse_int : ∀ g : 𝓞 K7 → ℝ,
      ∑ r ∈ gridIdx M0, ∑ d ∈ D_Q,
          ((∑ z ∈ (B_cell r).filter (fun z => d ∣ w - z), g z) +
            ((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ B_cell r, g z) =
        ∑ d ∈ D_Q,
          ((∑ z ∈ (boxW w).filter (fun z => d ∣ w - z), g z) +
            ((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ boxW w, g z) := by
    intro g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_biUnion hdisj, hbiU]
    congr 1
    have hset : (boxW w).filter (fun z => d ∣ w - z) =
        (gridIdx M0).biUnion (fun r => (B_cell r).filter (fun z => d ∣ w - z)) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_biUnion, ← hbiU]
      exact ⟨fun ⟨⟨r, hr, hzr⟩, hP⟩ => ⟨r, hr, hzr, hP⟩,
        fun ⟨r, hr, hzr, hP⟩ => ⟨⟨r, hr, hzr⟩, hP⟩⟩
    have hdisj_d : Set.PairwiseDisjoint (↑(gridIdx M0) : Set (InfinitePlace K7 → ℕ))
        (fun r => (B_cell r).filter (fun z => d ∣ w - z)) := fun r1 hr1 r2 hr2 hne =>
      (hdisj hr1 hr2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [hset, Finset.sum_biUnion hdisj_d]
  have hsum_cells := Finset.sum_le_sum hcell_pwt_bound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, card_gridIdx,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, hcollapse_int, hcollapse_int,
    mul_add ((M0 ^ 3 : ℕ) : ℝ), mul_add ((M0 ^ 3 : ℕ) : ℝ),
    mul_add ((M0 ^ 3 : ℕ) : ℝ), mul_add ((M0 ^ 3 : ℕ) : ℝ)] at hsum_cells
  have htot_step := hstep_log_remove.trans (add_le_add le_rfl hsum_cells)
  have hrem2 :
      (5 / ((M0 : ℝ) * Real.log S)) *
        ∑ d ∈ D_Q,
          ((∑ z ∈ (boxW w).filter (fun z => d ∣ w - z), (kTau z : ℝ)) +
            ((1 : ℝ) / (kPhi d : ℝ)) * ∑ z ∈ boxW w, (kTau z : ℝ)) ≤
      (5 / ((M0 : ℝ) * Real.log S)) *
        (C_rem * Xw * (Real.log Xw + 1) ^ 2 *
          ((Real.log Xw + 1) ^ 2 + (Real.log (Q : ℝ) + 1) ^ 2)) :=
    mul_le_mul_of_nonneg_left (hkTau_rem hw hnw2 hQ) (by positivity)
  have hcast_M0 : ((M0 ^ 3 : ℕ) : ℝ) = (M0 : ℝ) ^ 3 := by push_cast; rfl
  rw [hcast_M0] at htot_step
  linarith only [htot_step, hrem2]

end Shanks7
end
