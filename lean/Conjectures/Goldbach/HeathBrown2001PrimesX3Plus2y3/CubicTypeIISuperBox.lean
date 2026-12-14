import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIISuperBoxHelpers
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIILiftB
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIIRoughMainTerm
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIIDyadicInterface

/-!
# Type II `a`-Side Replacement & Master Dyadic Type II Convolution Cancellation

Proves:
1. `typeII_aSide_replace_conv_by_zStarModel` (via 5 dyadic shells + super-box SW bounds from
   `CubicTypeIISuperBoxHelpers`), and
2. `typeII_dyadic_conv_diff_bound : TypeIIDyadicConvDiffHyp` (combining `a`-side replacement,
   `b`-side replacement in `CubicTypeIILiftB`, and `zStarModel_rough_main_term_diff_bound` in
   `CubicTypeIIRoughMainTerm`).
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators Finset
open scoped Classical

noncomputable section

/-! ## Section 4: Master `a`-Side Replacement Theorem (`typeII_aSide_replace_conv_by_zStarModel`) -/

private lemma existsUnique_shell_five {G_base v : ℕ} (hlo : G_base ≤ v) (hhi : v ≤ 32 * G_base) :
    ∃! k ∈ Finset.range 5,
      (if k = 0 then 2 ^ k * G_base ≤ v else 2 ^ k * G_base < v) ∧ v ≤ 2 ^ (k + 1) * G_base := by
  by_cases h0 : v ≤ 2 * G_base
  · refine ⟨0, ⟨by simp, by simp; omega⟩, fun k ⟨hk, hpk⟩ => ?_⟩
    rw [Finset.mem_range] at hk; interval_cases k <;> simp at hpk <;> omega
  · by_cases h1 : v ≤ 4 * G_base
    · refine ⟨1, ⟨by simp, by simp; omega⟩, fun k ⟨hk, hpk⟩ => ?_⟩
      rw [Finset.mem_range] at hk; interval_cases k <;> simp at hpk <;> omega
    · by_cases h2 : v ≤ 8 * G_base
      · refine ⟨2, ⟨by simp, by simp; omega⟩, fun k ⟨hk, hpk⟩ => ?_⟩
        rw [Finset.mem_range] at hk; interval_cases k <;> simp at hpk <;> omega
      · by_cases h3 : v ≤ 16 * G_base
        · refine ⟨3, ⟨by simp, by simp; omega⟩, fun k ⟨hk, hpk⟩ => ?_⟩
          rw [Finset.mem_range] at hk; interval_cases k <;> simp at hpk <;> omega
        · refine ⟨4, ⟨by simp, by simp; omega⟩, fun k ⟨hk, hpk⟩ => ?_⟩
          rw [Finset.mem_range] at hk; interval_cases k <;> simp at hpk <;> omega

private lemma surv_lo_of_log_le_sb {c x y z : ℝ} {n : ℕ} (hc : 0 < c) (hx : 0 < x)
    (hxy : x ^ n ≤ y) (hz : c / x ^ n ≤ z) :
    c / y ≤ z :=
  le_trans (div_le_div_of_nonneg_left hc.le (pow_pos hx n) hxy) hz

private lemma tendsto_log_pow_div_exp_quarter (p : ℕ) :
    Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ p / Real.exp ((Real.log (N : ℝ)) ^ ((1 : ℝ) / 4)))
      atTop (nhds 0) := by
  have h1 : Tendsto (fun t : ℝ => t ^ (4 * p) / Real.exp t) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (4 * p)).congr fun t => by rw [Real.exp_neg, div_eq_mul_inv]
  refine (h1.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 16] with N hN
  have hLnn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  dsimp only [Function.comp]
  rw [← Real.rpow_natCast ((Real.log (N : ℝ)) ^ ((1 : ℝ) / 4)) (4 * p), ← Real.rpow_mul hLnn,
    show ((1 : ℝ) / 4) * ((4 * p : ℕ) : ℝ) = (p : ℝ) by push_cast; ring, Real.rpow_natCast]

private lemma aSide_E_disc_le {AD AQ : ℕ} {D L L_sw G Mf C_mf C_sq C_mult B_exp L_exc : ℝ}
    (hDpos : 0 < D) (hLpos : 0 < L) (hLge1 : 1 ≤ L) (hLsw_ge : L ≤ L_sw) (hLsw_le : L_sw ≤ 2 * L)
    (hlogD_ge : L ≤ Real.log D) (hGpos : 0 < G) (hGlo : (2 / 5 : ℝ) * D ^ ((1 : ℝ) / 3) ≤ G)
    (hMf_eq : Mf = C_mf * L ^ 16) (hCmf_pos : 0 < C_mf) (hCsq_pos : 0 < C_sq)
    (hCmult_nn : 0 ≤ C_mult) (hBexp_pos : 0 < B_exp)
    (hBexp_eq : B_exp = 1000 * (C_mf + 1) * (C_mult + 1) * (C_sq + 1) * ((2 : ℝ) ^ AD + 1))
    (hLexc_pos : 0 < L_exc) (hLexc_half : Real.exp (L ^ ((1 : ℝ) / 4)) / 2 ≤ L_exc)
    (hL_AD : 4 * (2 : ℝ) ^ AD + 4 * (2 : ℝ) ^ AQ + 1000 ≤ L)
    (hlim1 : L ^ (AD + 20) / Real.exp (L ^ ((1 : ℝ) / 4)) ≤ 1 / B_exp) :
    2 * (G ^ 3 / (Real.log D) ^ (AD + 5)) + Mf * (C_sq * (2 * D) / L_exc) ≤ G ^ 3 / L_sw ^ AD := by
  have hLsw_pos : 0 < L_sw := lt_of_lt_of_le hLpos hLsw_ge
  have hL_AD' : 4 * (2 : ℝ) ^ AD ≤ L := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) AQ]
  have hLsw_pow : L_sw ^ AD ≤ (2 : ℝ) ^ AD * L ^ AD := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hLsw_pos.le hLsw_le AD
  have h2Ebox : 2 * (G ^ 3 / (Real.log D) ^ (AD + 5)) ≤ (1 / 2 : ℝ) * (G ^ 3 / L_sw ^ AD) := by
    have hpow_le : 4 * L_sw ^ AD ≤ (Real.log D) ^ (AD + 5) := by
      have h2 : 4 * (2 : ℝ) ^ AD ≤ L ^ 5 := le_trans hL_AD' (le_self_pow₀ hLge1 (by norm_num : 5 ≠ 0))
      calc 4 * L_sw ^ AD ≤ 4 * ((2 : ℝ) ^ AD * L ^ AD) := mul_le_mul_of_nonneg_left hLsw_pow (by norm_num)
        _ = (4 * (2 : ℝ) ^ AD) * L ^ AD := by ring
        _ ≤ L ^ 5 * L ^ AD := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = L ^ (AD + 5) := by rw [← pow_add, add_comm]
        _ ≤ (Real.log D) ^ (AD + 5) := pow_le_pow_left₀ hLpos.le hlogD_ge (AD + 5)
    rw [show (1 / 2 : ℝ) * (G ^ 3 / L_sw ^ AD) = G ^ 3 / (2 * L_sw ^ AD) by ring,
      show 2 * (G ^ 3 / (Real.log D) ^ (AD + 5)) = G ^ 3 / ((Real.log D) ^ (AD + 5) / 2) by ring]
    exact div_le_div_of_nonneg_left (pow_nonneg hGpos.le 3) (mul_pos (by norm_num) (pow_pos hLsw_pos AD)) (by linarith)
  have hEnp : Mf * (C_sq * (2 * D) / L_exc) ≤ (1 / 2 : ℝ) * (G ^ 3 / L_sw ^ AD) := by
    have hD_le_G3 : 2 * D ≤ 32 * G ^ 3 := by
      have h1 : ((2 / 5 : ℝ) * D ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) ≤ G ^ 3 :=
        pow_le_pow_left₀ (by positivity) hGlo 3
      rw [mul_pow, ← Real.rpow_natCast (D ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hDpos.le] at h1
      norm_num at h1; linarith
    have hinv_Lexc : (1 : ℝ) / L_exc ≤ 2 / Real.exp (L ^ ((1 : ℝ) / 4)) := by
      rw [div_le_div_iff₀ hLexc_pos (Real.exp_pos _)]; linarith
    have hcoef : 128 * C_mf * C_sq * (2 : ℝ) ^ AD ≤ B_exp := by
      rw [hBexp_eq]
      have h1 := mul_le_mul (show C_mf ≤ C_mf + 1 by linarith) (show (1 : ℝ) ≤ C_mult + 1 by linarith) (by norm_num) (by positivity)
      have h2 := mul_le_mul (show C_sq ≤ C_sq + 1 by linarith) (show (2 : ℝ) ^ AD ≤ (2 : ℝ) ^ AD + 1 by linarith) (by positivity) (by positivity)
      have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith [mul_one C_mf]
    have hL16AD : L ^ 16 * L ^ AD ≤ L ^ (AD + 20) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hLge1 (by omega)
    have hMf_nn : 0 ≤ Mf := by rw [hMf_eq]; positivity
    have hprod_le : (Mf * (C_sq * (2 * D) / L_exc)) * L_sw ^ AD ≤ (1 / 2 : ℝ) * G ^ 3 := by
      calc (Mf * (C_sq * (2 * D) / L_exc)) * L_sw ^ AD
          = Mf * (C_sq * (2 * D * (1 / L_exc))) * L_sw ^ AD := by ring
        _ ≤ Mf * (C_sq * (32 * G ^ 3 * (2 / Real.exp (L ^ ((1 : ℝ) / 4))))) * ((2 : ℝ) ^ AD * L ^ AD) := by
            have h1 := mul_le_mul hD_le_G3 hinv_Lexc (by positivity) (by positivity)
            have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hCsq_pos.le) hMf_nn
            exact mul_le_mul h2 hLsw_pow (by positivity) (by positivity)
        _ = (64 * C_mf * C_sq * (2 : ℝ) ^ AD) * (L ^ 16 * L ^ AD / Real.exp (L ^ ((1 : ℝ) / 4))) * G ^ 3 := by
            rw [hMf_eq]; ring
        _ ≤ (B_exp / 2) * (1 / B_exp) * G ^ 3 := by
            have hfrac : L ^ 16 * L ^ AD / Real.exp (L ^ ((1 : ℝ) / 4)) ≤ 1 / B_exp :=
              le_trans (div_le_div_of_nonneg_right hL16AD (Real.exp_pos _).le) hlim1
            exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hfrac (by positivity) (by positivity)) (pow_nonneg hGpos.le 3)
        _ = (1 / 2 : ℝ) * G ^ 3 := by field_simp [hBexp_pos.ne']
    rw [show (1 / 2 : ℝ) * (G ^ 3 / L_sw ^ AD) = ((1 / 2 : ℝ) * G ^ 3) / L_sw ^ AD by ring,
      le_div_iff₀ (pow_pos hLsw_pos AD)]
    exact hprod_le
  linarith

private lemma aSide_SW_bd_le {E : ℕ} (hE : E = 100) {N L L_sw B G K_s Mf C_mf C_mult : ℝ}
    (_hN_nn : 0 ≤ N) (hLpos : 0 < L) (hLge1 : 1 ≤ L) (hLsw_ge : L ≤ L_sw)
    (hKs_nn : 0 ≤ K_s) (hKs_le : K_s ≤ 2 * L ^ 25)
    (hBG_nn : 0 ≤ B * G) (hBG_le : B * G ≤ 64 * N)
    (hMf_eq : Mf = C_mf * L ^ 16) (hCmf_pos : 0 < C_mf) (hCmult_nn : 0 ≤ C_mult)
    (hL_big : 10 ^ 9 * (C_mf + 1) * (C_mult + 1) ≤ L) :
    (K_s ^ 3 / L_sw ^ E) * (60 * (Mf + 1) * (B * G) ^ 2) ≤ (1 / 20 : ℝ) * (N ^ 2 / L ^ 4) := by
  have hMf1 : Mf + 1 ≤ (C_mf + 1) * L ^ 16 := by
    rw [hMf_eq]; have : (1 : ℝ) ≤ L ^ 16 := one_le_pow₀ hLge1; nlinarith
  have hL5_ge : 4 * 10 ^ 7 * (C_mf + 1) ≤ L ^ 5 := by
    have h1 : 4 * 10 ^ 7 * (C_mf + 1) ≤ L := by nlinarith
    exact le_trans h1 (le_self_pow₀ hLge1 (by norm_num : 5 ≠ 0))
  have hLsw_pow : L ^ E ≤ L_sw ^ E := pow_le_pow_left₀ hLpos.le hLsw_ge E
  have hL_pow_split : L ^ E = L ^ 75 * L ^ 16 * L ^ 5 * L ^ 4 := by
    rw [← pow_add, ← pow_add, ← pow_add, hE]
  have hL25_3 : (2 * L ^ 25) ^ 3 = 8 * L ^ 75 := by
    rw [mul_pow, ← pow_mul]; norm_num
  have hMf_nn : 0 ≤ Mf := by rw [hMf_eq]; positivity
  calc (K_s ^ 3 / L_sw ^ E) * (60 * (Mf + 1) * (B * G) ^ 2)
      ≤ ((2 * L ^ 25) ^ 3 / L ^ E) * (60 * ((C_mf + 1) * L ^ 16) * (64 * N) ^ 2) := by
        have h1 := div_le_div₀ (by positivity) (pow_le_pow_left₀ hKs_nn hKs_le 3) (pow_pos hLpos E) hLsw_pow
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hMf1 (by norm_num : (0 : ℝ) ≤ 60))
          (pow_le_pow_left₀ hBG_nn hBG_le 2) (by positivity) (by positivity)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (1966080 * (C_mf + 1) / L ^ 5) * (N ^ 2 / L ^ 4) := by
        rw [hL25_3, hL_pow_split]
        have h75 : L ^ 75 ≠ 0 := pow_ne_zero 75 hLpos.ne'
        have h16 : L ^ 16 ≠ 0 := pow_ne_zero 16 hLpos.ne'
        have h5 : L ^ 5 ≠ 0 := pow_ne_zero 5 hLpos.ne'
        have h4 : L ^ 4 ≠ 0 := pow_ne_zero 4 hLpos.ne'
        field_simp [h75, h16, h5, h4]
        ring
    _ ≤ (1 / 20 : ℝ) * (N ^ 2 / L ^ 4) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_iff₀ (pow_pos hLpos 5)]; linarith

private lemma aSide_M_le_log {AQ AD M : ℕ} {L L_sw logD : ℝ}
    (hLpos : 0 < L) (hLge1 : 1 ≤ L) (hLsw_ge : L ≤ L_sw) (hLsw_le : L_sw ≤ 2 * L)
    (hlogD_ge : L ≤ logD) (hL_AD : 4 * (2 : ℝ) ^ AD + 4 * (2 : ℝ) ^ AQ + 1000 ≤ L)
    (hMQ : M ≤ ⌈L_sw ^ AQ⌉₊) :
    (M : ℝ) ≤ logD ^ (AQ + 2) := by
  have hLsw_pos : 0 < L_sw := lt_of_lt_of_le hLpos hLsw_ge
  have hL_AQ : 4 * (2 : ℝ) ^ AQ ≤ L := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) AD]
  have h1 : (⌈L_sw ^ AQ⌉₊ : ℝ) < L_sw ^ AQ + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : L_sw ^ AQ ≤ (2 : ℝ) ^ AQ * L ^ AQ := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hLsw_pos.le hLsw_le AQ
  have hL2 : (2 : ℝ) ^ AQ + 1 ≤ L ^ 2 := by
    have h2pow1 : (1 : ℝ) ≤ (2 : ℝ) ^ AQ := one_le_pow₀ (by norm_num)
    have : (2 : ℝ) ^ AQ + 1 ≤ L := by linarith only [hL_AQ, h2pow1]
    exact le_trans this (le_self_pow₀ hLge1 (by norm_num : 2 ≠ 0))
  have hLAQ1 : (1 : ℝ) ≤ L ^ AQ := one_le_pow₀ hLge1
  have h3 : (2 : ℝ) ^ AQ * L ^ AQ + 1 ≤ L ^ (AQ + 2) := by
    rw [pow_add]
    have hmul := mul_le_mul_of_nonneg_left hL2 (pow_nonneg hLpos.le AQ)
    linarith [show L ^ AQ * ((2 : ℝ) ^ AQ + 1) = (2 : ℝ) ^ AQ * L ^ AQ + L ^ AQ by ring]
  have hQ_le : (⌈L_sw ^ AQ⌉₊ : ℝ) ≤ L ^ (AQ + 2) := by linarith
  exact le_trans (by exact_mod_cast hMQ) (le_trans hQ_le (pow_le_pow_left₀ hLpos.le hlogD_ge (AQ + 2)))

set_option maxHeartbeats 4800000 in
/-- Auxiliary version with generalized `E, AQ, AD : ℕ` so the kernel never unfolds `AD = 2334`. -/
private theorem typeII_aSide_replace_conv_by_zStarModel_aux
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 12) {r Y : ℕ} (hY : 24 ≤ Y)
    (E AQ AD : ℕ) (hE : E = 100) (hAQ : AQ = swTypeIIExpQ E) (hAD : AD = swTypeIIExpD E) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        let X : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
        ∀ {D : ℝ} {U_lo P_hi : ℕ},
          X ^ ((1 : ℝ) / 3 + τ) ≤ D → D ≤ X ^ ((1 : ℝ) / 2 - τ) →
          X ^ (2 * τ) ≤ (U_lo : ℝ) → (P_hi : ℝ) ≤ X →
          ∀ (S_prev : Finset ℕ),
            (∀ u ∈ S_prev, 1 ≤ u ∧ (u : ℝ) ≤ D / D ^ (2 * τ) ∧
              (∀ q : ℕ, q.Prime → q < zStar D → ¬ q ∣ u) ∧
              (∀ q : ℕ, q.Prime → q ∣ u → 2 * D / (u : ℝ) < (q : ℝ))) →
            let M_set := primeProdSet r U_lo P_hi
            let A0 := (fundDomainFinset (D / D ^ (2 * τ))).filter (fun α₀ => α₀.norm.natAbs ∈ S_prev)
            |(∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
                  (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
                aIdealWeight N Y (m * d) *
                  (if ∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ d = u * p then (1 : ℝ) else 0)) -
             (∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
                  (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
                aIdealWeight N Y (m * d) * zStarModelNormWeight A0 D d)| ≤
              (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 4 := by
  have hE1 : 1 ≤ E := by omega
  obtain ⟨N_sw0, hNsw0_16, hsw_master⟩ :=
    norm_typeII_sw_hb_regime (τ := τ / 2) (by positivity) (by linarith) E hE1
  obtain ⟨D_sb, hDsb16, hsb⟩ := short_box_conv_sub_zStarModel_discrepancy hτ0 (AQ + 2) (AD + 5)
  obtain ⟨C_h, hCh_pos, hCh⟩ := sum_inv_norm_fundDomainFinset_le
  obtain ⟨c_surv, hcsurv_pos, hcsurv⟩ := idealSurvivalProd_ge_inv_log_pow
  obtain ⟨C_sq, hCsq_pos, hCsq⟩ := card_fundDomainFinset_sq_prime_dvd_le
  set K_div : ℕ := ⌊1 / (2 * τ)⌋₊
  set C_mult : ℝ := (2 : ℝ) ^ K_div * (3 : ℝ) ^ r
  set C_mod : ℝ := C_h / (2 * τ * gamma0 * c_surv) + 1
  have hCmod_pos : 0 < C_mod := by have := gamma0_pos; positivity
  set C_mf : ℝ := (4 : ℝ) ^ 16 * C_mod + 2
  have hCmf_pos : 0 < C_mf := by positivity
  -- Asymptotic thresholds via `Tendsto`.
  have hlim_zstar_hi : Tendsto (fun N : ℕ =>
      Real.exp ((4 * Real.log (N : ℝ)) ^ ((1 : ℝ) / 4)) / (N : ℝ) ^ (2 * τ)) atTop (nhds 0) := by
    have h1 := Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
      (show -τ < 0 by linarith) (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ h1
    filter_upwards [Filter.eventually_ge_atTop (⌈Real.exp ((4 / τ) ^ (4 : ℕ))⌉₊ + 16)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hL_ge : (4 / τ) ^ (4 : ℕ) ≤ Real.log (N : ℝ) := by
      have hle : Real.exp ((4 / τ) ^ (4 : ℕ)) ≤ (N : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp ((4 / τ) ^ (4 : ℕ))⌉₊ ≤ N by omega))
      have := Real.log_le_log (Real.exp_pos _) hle; rwa [Real.log_exp] at this
    have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by positivity) hL_ge
    have h14_le : (4 * Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) ≤ τ * Real.log (N : ℝ) := by
      have hmul : 4 * Real.log (N : ℝ) ≤ (τ * Real.log (N : ℝ)) ^ (4 : ℕ) := by
        have hL1 : 1 ≤ Real.log (N : ℝ) := by
          have : (1 : ℝ) ≤ 4 / τ := by rw [le_div_iff₀ (by positivity)]; linarith
          exact le_trans (one_le_pow₀ this) hL_ge
        have h4 : (4 / τ) ^ (4 : ℕ) * Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ (4 : ℕ) := by
          have h3 : (4 / τ) ^ (4 : ℕ) ≤ (Real.log (N : ℝ)) ^ (3 : ℕ) :=
            le_trans hL_ge (le_self_pow₀ hL1 (by norm_num : 3 ≠ 0))
          calc (4 / τ) ^ (4 : ℕ) * Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ (3 : ℕ) * Real.log (N : ℝ) :=
                mul_le_mul_of_nonneg_right h3 hLpos.le
            _ = (Real.log (N : ℝ)) ^ (4 : ℕ) := by ring
        have hτ4 : 4 ≤ (4 / τ) ^ (4 : ℕ) * τ ^ (4 : ℕ) := by
          rw [div_pow, div_mul_cancel₀ _ (pow_pos (by positivity) 4).ne']; norm_num
        calc 4 * Real.log (N : ℝ) ≤ ((4 / τ) ^ (4 : ℕ) * τ ^ (4 : ℕ)) * Real.log (N : ℝ) :=
              mul_le_mul_of_nonneg_right hτ4 hLpos.le
          _ = τ ^ (4 : ℕ) * ((4 / τ) ^ (4 : ℕ) * Real.log (N : ℝ)) := by ring
          _ ≤ τ ^ (4 : ℕ) * (Real.log (N : ℝ)) ^ (4 : ℕ) := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = (τ * Real.log (N : ℝ)) ^ (4 : ℕ) := (mul_pow _ _ _).symm
      have hrp := Real.rpow_le_rpow (by positivity) hmul (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at hrp
      exact hrp
    dsimp only [Function.comp]
    rw [Real.rpow_def_of_pos hNpos, ← Real.exp_sub]
    apply Real.exp_le_exp.mpr; linarith
  -- Limit 1: `L^(AD + 20) / exp(L^(1/4)) → 0` (controls BOTH `E_np` and `BadCop / BadNonCop`!).
  set B_exp : ℝ := 1000 * (C_mf + 1) * (C_mult + 1) * (C_sq + 1) * ((2 : ℝ) ^ AD + 1)
  have hBexp_pos : 0 < B_exp := by positivity
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (tendsto_log_pow_div_exp_quarter (AD + 20))) (1 / B_exp) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hlim_zstar_hi) 1 zero_lt_one
  -- Limit 2: `L^25 / N^(1/3) → 0` (so `2 * G_k / K_s ≥ 1` and `N^(1/2) ≥ ...`).
  have hlim_L25 : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 25 / (N : ℝ) ^ ((1 : ℝ) / 3)) atTop (nhds 0) := by
    have h1 := tendsto_log_add_one_pow_div_rpow_zero (α := 1 / 3) (by norm_num) 25
    refine squeeze_zero' (Filter.Eventually.of_forall fun N => by
      by_cases h0 : N = 0
      · subst h0; simp
      · exact div_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) 25) (by positivity))
      ?_ h1
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) (by linarith) 25) (by positivity)
  obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.mp hlim_L25) (1 / 100 : ℝ) (by norm_num)
  -- Limit 3: `L^20 / N^(1/4) → 0` (controls `72 * N * M^(1/3) + 3 * M` in `card_coprimeBox_sq_prime_dvd_le`!).
  have hlim_L20 : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 20 / (N : ℝ) ^ ((1 : ℝ) / 4)) atTop (nhds 0) := by
    have h1 := tendsto_log_add_one_pow_div_rpow_zero (α := 1 / 4) (by norm_num) 20
    refine squeeze_zero' (Filter.Eventually.of_forall fun N => by
      by_cases h0 : N = 0
      · subst h0; simp
      · exact div_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) 20) (by positivity))
      ?_ h1
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) (by linarith) 20) (by positivity)
  obtain ⟨N₄, hN₄⟩ := (Metric.tendsto_atTop.mp hlim_L20) (1 / (10 ^ 6 * (C_mf + 1) * (C_mult + 1))) (by positivity)
  -- Explicit `L` threshold for polynomial-in-`L` inequalities and `N^(τ/2) ≥ 100`.
  set L_req : ℝ := max (max ((Real.log ((Y : ℝ) + 100)) ^ 4 + 100) (max (Real.log D_sb) (100 / τ)))
    (max (4 * (2 : ℝ) ^ AD + 4 * (2 : ℝ) ^ AQ + 1000) (10 ^ 9 * (C_mf + 1) * (C_mult + 1)))
  set N₀ : ℕ := max (max (max N₁ N₂) (max N₃ N₄)) (max (max N_sw0 (⌈Real.exp L_req⌉₊ + 16)) 16)
  refine ⟨N₀, le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
  intro N hN X D U_lo P_hi hDlo hDhi hUlo hPhi S_prev hS_prev M_set A0
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN))
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN))
  have hN3 : N₃ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN))
  have hN4 : N₄ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN))
  have hNsw0 : N_sw0 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hXpos : 0 < X := by dsimp only [X]; push_cast; positivity
  set L : ℝ := Real.log (N : ℝ)
  have hL_ge_req : L_req ≤ L := by
    have hN_big : ⌈Real.exp L_req⌉₊ + 16 ≤ N :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
    have h1 : Real.exp L_req ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp L_req⌉₊ ≤ N by omega))
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have hL100 : 100 ≤ L := by
    have h1000 : (1000 : ℝ) ≤ 4 * (2 : ℝ) ^ AD + 4 * (2 : ℝ) ^ AQ + 1000 := by
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) AD, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) AQ]
    have : (1000 : ℝ) ≤ L := le_trans h1000 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL_ge_req))
    linarith
  have hLpos : 0 < L := by linarith
  have hLge1 : 1 ≤ L := by linarith
  have hX_ge_N3 : (N : ℝ) ^ (3 : ℕ) ≤ X := by
    dsimp only [X]; exact_mod_cast Nat.le_mul_of_pos_left (N ^ 3) (by omega : 0 < 3)
  have hX1 : 1 ≤ X := by
    dsimp only [X]
    exact_mod_cast (show 1 ≤ 3 * N ^ 3 by have := Nat.one_le_pow 3 N (by omega); omega)
  have hD_ge_N : (N : ℝ) ≤ D := by
    have h1 : (N : ℝ) ≤ X ^ ((1 : ℝ) / 3) := by
      have := Real.rpow_le_rpow (by positivity) hX_ge_N3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
        show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at this
      exact this
    have h2 : X ^ ((1 : ℝ) / 3) ≤ X ^ ((1 : ℝ) / 3 + τ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    linarith
  have hlogD_ge_L : L ≤ Real.log D := Real.log_le_log hNpos hD_ge_N
  have hD_ge_Dsb : D_sb ≤ D := by
    have h1 : Real.log D_sb ≤ L :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL_ge_req))
    have h2 : D_sb ≤ (N : ℝ) := by
      have := Real.exp_le_exp.mpr h1
      rwa [Real.exp_log (by linarith [hDsb16]), Real.exp_log hNpos] at this
    exact le_trans h2 hD_ge_N
  have hD16 : 16 ≤ D := le_trans hDsb16 hD_ge_Dsb
  have hDpos : 0 < D := by linarith
  have hD13_pos : 0 < D ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hDpos _
  have hzst_ge_exp : Real.exp (L ^ ((1 : ℝ) / 4)) - 1 ≤ (zStar D : ℝ) := by
    have h1 : L ^ ((1 : ℝ) / 4) ≤ (Real.log D) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow hLpos.le hlogD_ge_L (by norm_num)
    have h2 : Real.exp (L ^ ((1 : ℝ) / 4)) ≤ Real.exp ((Real.log D) ^ ((1 : ℝ) / 4)) := Real.exp_le_exp.mpr h1
    have h3 : Real.exp ((Real.log D) ^ ((1 : ℝ) / 4)) - 1 < (zStar D : ℝ) := by
      unfold zStar; linarith [Nat.lt_floor_add_one (Real.exp ((Real.log D) ^ ((1 : ℝ) / 4)))]
    linarith
  have hzst_gt_Y : Y + 10 ≤ zStar D := by
    have h1 : (Real.log ((Y : ℝ) + 100)) ^ 4 + 100 ≤ L :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge_req)
    have h2 : Real.log ((Y : ℝ) + 100) ≤ L ^ ((1 : ℝ) / 4) := by
      have hlogY_nn : 0 ≤ Real.log ((Y : ℝ) + 100) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Y])
      have hp := Real.rpow_le_rpow (pow_nonneg hlogY_nn 4) (show (Real.log ((Y : ℝ) + 100)) ^ (4 : ℕ) ≤ L by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlogY_nn, show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at hp
      exact hp
    have h3 : (Y : ℝ) + 100 ≤ Real.exp (L ^ ((1 : ℝ) / 4)) := by
      have := Real.exp_le_exp.mpr h2; rwa [Real.exp_log (by positivity)] at this
    have h4 : ((Y + 10 : ℕ) : ℝ) ≤ (zStar D : ℝ) := by push_cast; linarith
    exact_mod_cast h4
  have hlogD_le_4L : Real.log D ≤ 4 * L := by
    have hX_le_N4 : X ≤ (N : ℝ) ^ (4 : ℕ) := by
      dsimp only [X]; push_cast
      have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
      nlinarith [pow_nonneg hNpos.le 3]
    have hD_le_X : D ≤ X := le_trans hDhi (Real.rpow_le_self_of_one_le (by linarith) (by linarith))
    have h1 := Real.log_le_log hDpos (le_trans hD_le_X hX_le_N4)
    rw [Real.log_pow] at h1; push_cast at h1; exact h1
  have hzst_le_N2τ : (zStar D : ℝ) ≤ (N : ℝ) ^ (2 * τ) := by
    have h2 := hN₂ N hN2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    have h3 : Real.exp ((4 * L) ^ ((1 : ℝ) / 4)) ≤ (N : ℝ) ^ (2 * τ) := by
      have := (div_lt_iff₀ (Real.rpow_pos_of_pos hNpos _)).mp h2; linarith
    have h4 : (zStar D : ℝ) ≤ Real.exp ((4 * L) ^ ((1 : ℝ) / 4)) :=
      le_trans (Nat.floor_le (Real.exp_pos _).le)
        (Real.exp_le_exp.mpr (Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlogD_le_4L (by norm_num)))
    exact le_trans h4 h3
  have hzst_le_D2τ : (zStar D : ℝ) ≤ D ^ (2 * τ) :=
    le_trans hzst_le_N2τ (Real.rpow_le_rpow hNpos.le hD_ge_N (by positivity))
  have hzst_le_U : zStar D ≤ U_lo := by
    have hU_ge : (N : ℝ) ^ (2 * τ) ≤ (U_lo : ℝ) := by
      have hN1 : (N : ℝ) ≤ X := le_trans (le_self_pow₀ (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num : 3 ≠ 0)) hX_ge_N3
      exact le_trans (Real.rpow_le_rpow hNpos.le hN1 (by positivity)) hUlo
    exact_mod_cast le_trans hzst_le_N2τ hU_ge
  have hA0_adm : ∀ α₀ ∈ A0, inFundDomain α₀ ∧ (α₀.norm.natAbs : ℝ) ≤ D / D ^ (2 * τ) ∧ zStarRoughPred D α₀ := by
    intro α₀ hα
    have ⟨hfd, hS⟩ := Finset.mem_filter.mp hα
    exact ⟨(mem_fundDomainFinset.mp hfd).1, (hS_prev _ hS).2.1, (hS_prev _ hS).2.2.1⟩
  have hconv_le1 : ∀ γ ∈ fundDomainIoc D D, convDeg1Weight A0 γ ≤ 1 :=
    convDeg1Weight_le_one_of_minFac_sep hDpos S_prev A0
      (fun α₀ hα => ⟨(mem_fundDomainFinset.mp (Finset.mem_filter.mp hα).1).1, (Finset.mem_filter.mp hα).2⟩)
      (fun u hu => ⟨(hS_prev u hu).1, (hS_prev u hu).2.2.2⟩)
  set Mf : ℝ := C_mf * L ^ 16
  have hMf_nn : 0 ≤ Mf := by positivity
  have hzmod_ub : ∀ x : ℝ, D ≤ x → 0 ≤ zStarModelRealWeight A0 D x ∧ zStarModelRealWeight A0 D x ≤ C_mod * (4 * L) ^ 16 := by
    intro x hx
    have hconv := convDensitySum_le_of_ge hτ0 hD16 hx (fun α₀ hα => ⟨(hA0_adm α₀ hα).1, (hA0_adm α₀ hα).2.1⟩)
    refine ⟨div_nonneg hconv.1 (mul_pos gamma0_pos (idealSurvivalProd_pos _)).le, ?_⟩
    have hA0_sub : A0 ⊆ fundDomainFinset D := fun α₀ hα => by
      have ⟨hdom, hle⟩ := mem_fundDomainFinset.mp (Finset.mem_filter.mp hα).1
      exact mem_fundDomainFinset.mpr ⟨hdom, le_trans hle (div_le_self hDpos.le (Real.one_le_rpow (by linarith) (by positivity)))⟩
    have hSA0_le : ∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ) ≤ C_h * Real.log D :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hA0_sub fun _ _ _ => by positivity) (hCh (by linarith))
    have hlogD_pos : 0 < Real.log D := lt_of_lt_of_le hLpos hlogD_ge_L
    have hconv_le : convDensitySum A0 x ≤ C_h / (2 * τ) := by
      calc convDensitySum A0 x ≤ (∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ)) / (2 * τ * Real.log D) := hconv.2
        _ ≤ (C_h * Real.log D) / (2 * τ * Real.log D) := div_le_div_of_nonneg_right hSA0_le (by positivity)
        _ = C_h / (2 * τ) := by field_simp [hτ0.ne', hlogD_pos.ne']
    have hsurv_lo : c_surv / (4 * L) ^ 16 ≤ idealSurvivalProd (zStar D) := by
      have h1 := hcsurv (zStar D) (by omega)
      rw [show (64 : ℝ) = ((64 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
      have hlogz_le : Real.log (zStar D : ℝ) ≤ (4 * L) ^ ((1 : ℝ) / 4) := by
        have hz_le : (zStar D : ℝ) ≤ Real.exp ((4 * L) ^ ((1 : ℝ) / 4)) :=
          le_trans (Nat.floor_le (Real.exp_pos _).le)
            (Real.exp_le_exp.mpr (Real.rpow_le_rpow hlogD_pos.le hlogD_le_4L (by norm_num)))
        have := Real.log_le_log (by exact_mod_cast (show 0 < zStar D by omega)) hz_le
        rwa [Real.log_exp] at this
      have hlogz_pow : (Real.log (zStar D : ℝ)) ^ 64 ≤ (4 * L) ^ 16 := by
        calc (Real.log (zStar D : ℝ)) ^ 64 ≤ ((4 * L) ^ ((1 : ℝ) / 4)) ^ 64 :=
              pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ zStar D by omega))) hlogz_le 64
          _ = (4 * L) ^ 16 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
                show ((1 : ℝ) / 4) * ((64 : ℕ) : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hlogz_pos : 0 < Real.log (zStar D : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < zStar D by omega))
      exact surv_lo_of_log_le_sb hcsurv_pos hlogz_pos hlogz_pow h1
    have hden_lo : gamma0 * (c_surv / (4 * L) ^ 16) ≤ gamma0 * idealSurvivalProd (zStar D) :=
      mul_le_mul_of_nonneg_left hsurv_lo gamma0_pos.le
    calc zStarModelRealWeight A0 D x
        = convDensitySum A0 x / (gamma0 * idealSurvivalProd (zStar D)) := rfl
      _ ≤ (C_h / (2 * τ)) / (gamma0 * (c_surv / (4 * L) ^ 16)) :=
          div_le_div₀ (by positivity) hconv_le (mul_pos gamma0_pos (div_pos hcsurv_pos (by positivity))) hden_lo
      _ = (C_h / (2 * τ * gamma0 * c_surv)) * (4 * L) ^ 16 := by
          field_simp [hτ0.ne', gamma0_pos.ne', hcsurv_pos.ne', hLpos.ne']
      _ ≤ C_mod * (4 * L) ^ 16 :=
          mul_le_mul_of_nonneg_right (by dsimp only [C_mod]; linarith) (by positivity)
  have h1_Cmod_le : 1 + C_mod * (4 * L) ^ 16 ≤ Mf := by
    dsimp only [Mf, C_mf]
    have h1 : (1 : ℝ) ≤ L ^ 16 := one_le_pow₀ hLge1
    have h2 : (4 * L) ^ 16 = (4 : ℝ) ^ 16 * L ^ 16 := mul_pow 4 L 16
    rw [h2]; nlinarith
  have hvanish : ∀ γ ∈ fundDomainIoc D D, ¬ zStarRoughPred D γ →
      convDeg1Weight A0 γ - zStarModelWeight A0 D γ = 0 := by
    intro γ hγ hnr
    have h2 : zStarModelWeight A0 D γ = 0 := by unfold zStarModelWeight; simp [hnr]
    have h1 : convDeg1Weight A0 γ = 0 := by
      unfold convDeg1Weight
      have hempty : A0.filter (fun α₀ => ∃ π₁, isDeg1CanonPrime π₁ ∧ γ = canonRep (α₀ * π₁)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro α₀ hα ⟨π₁, hπ₁, hγ_eq⟩
        apply hnr
        intro q hq hqz hqd
        have hγn : γ.norm.natAbs = α₀.norm.natAbs * π₁.norm.natAbs := by
          conv_lhs => rw [hγ_eq]; rw [canonRep_norm_natAbs, CubicInt.norm_mul, Int.natAbs_mul]
        rw [hγn] at hqd
        rcases hq.dvd_mul.mp hqd with hqα | hqπ
        · exact (hA0_adm α₀ hα).2.2 q hq hqz hqα
        · have heq : q = π₁.norm.natAbs := (Nat.prime_dvd_prime_iff_eq hq hπ₁.2).mp hqπ
          have hγ_gt : D < (γ.norm.natAbs : ℝ) := by
            have ⟨hdom, hlo, _⟩ := mem_fundDomainIoc_iff.mp hγ
            rwa [norm_natAbs_cast_eq_of_inFundDomain hdom]
          have hα_pos : (0 : ℝ) < (α₀.norm.natAbs : ℝ) := by
            exact_mod_cast Int.natAbs_pos.mpr (norm_pos_of_inFundDomain (hA0_adm α₀ hα).1).ne'
          have hπ_gt : D ^ (2 * τ) < (π₁.norm.natAbs : ℝ) := by
            have h1 : D / (D / D ^ (2 * τ)) = D ^ (2 * τ) := by
              field_simp [hDpos.ne', (Real.rpow_pos_of_pos hDpos _).ne']
            have h2 : D / (α₀.norm.natAbs : ℝ) < (π₁.norm.natAbs : ℝ) := by
              rw [div_lt_iff₀ hα_pos]
              have : (π₁.norm.natAbs : ℝ) * (α₀.norm.natAbs : ℝ) = (γ.norm.natAbs : ℝ) := by
                rw [hγn]; push_cast; ring
              linarith
            have h3 : D / (D / D ^ (2 * τ)) ≤ D / (α₀.norm.natAbs : ℝ) :=
              div_le_div_of_nonneg_left hDpos.le hα_pos (hA0_adm α₀ hα).2.1
            linarith
          have hqR : (q : ℝ) < (zStar D : ℝ) := by exact_mod_cast hqz
          rw [heq] at hqR; linarith
      rw [hempty, Finset.card_empty, Nat.cast_zero]
    rw [h1, h2, sub_self]
  have hf_γ_bd : ∀ γ ∈ fundDomainIoc D D, |convDeg1Weight A0 γ - zStarModelWeight A0 D γ| ≤ Mf := by
    intro γ hγ
    have h1 : 0 ≤ convDeg1Weight A0 γ := Nat.cast_nonneg _
    have h2 : convDeg1Weight A0 γ ≤ 1 := hconv_le1 γ hγ
    have hz := hzmod_ub (γ.norm : ℝ) (mem_fundDomainIoc_iff.mp hγ).2.1.le
    have h3 : 0 ≤ zStarModelWeight A0 D γ := by
      unfold zStarModelWeight; split_ifs
      · exact hz.1
      · exact le_rfl
    have h4 : zStarModelWeight A0 D γ ≤ C_mod * (4 * L) ^ 16 := by
      unfold zStarModelWeight; split_ifs; exact hz.2; positivity
    rw [abs_le]; constructor <;> linarith
  have hf_d_bd : ∀ d : ℕ, D < (d : ℝ) →
      |(if ∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ d = u * p then (1 : ℝ) else 0) - zStarModelNormWeight A0 D d| ≤ Mf := by
    intro d hdlo
    have h1 : (0 : ℝ) ≤ if ∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ d = u * p then 1 else 0 := by split_ifs <;> norm_num
    have h2 : (if ∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ d = u * p then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    have hz := hzmod_ub (d : ℝ) hdlo.le
    rw [abs_le]; constructor <;> unfold zStarModelNormWeight <;> linarith
  -- Restrict `M_set` to `M_sub` (terms with `m > X / D` have empty inner sum).
  set M_sub := M_set.filter (fun m : ℕ => (m : ℝ) ≤ X / D)
  set f_int : ℕ → ℝ := fun d =>
    (if ∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ d = u * p then (1 : ℝ) else 0) - zStarModelNormWeight A0 D d
  have hLHS_eq :
      (∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
        aIdealWeight N Y (m * d) * (if ∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ d = u * p then (1 : ℝ) else 0)) -
      (∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
        aIdealWeight N Y (m * d) * zStarModelNormWeight A0 D d) =
      ∑ m ∈ M_sub, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D), aIdealWeight N Y (m * d) * f_int d := by
    rw [← Finset.sum_sub_distrib]
    have hrew : ∀ m, (∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
          aIdealWeight N Y (m * d) * (if ∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ d = u * p then (1 : ℝ) else 0)) -
        (∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
          aIdealWeight N Y (m * d) * zStarModelNormWeight A0 D d) =
        ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D), aIdealWeight N Y (m * d) * f_int d := fun m => by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun d _ => by dsimp only [f_int]; ring
    simp_rw [hrew]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_
    refine Finset.sum_eq_zero fun d hd => ?_
    exfalso
    have hgt : X / D < (m : ℝ) := lt_of_not_ge fun hle => hnot (Finset.mem_filter.mpr ⟨hm, hle⟩)
    have ⟨hd_s, hd_lo, _⟩ := Finset.mem_filter.mp hd
    have hmd_le : (m : ℝ) * (d : ℝ) ≤ X := by
      have : m * d ≤ 3 * N ^ 3 := le_trans (Nat.mul_le_mul_left m (mem_harmanSiftSet_iff.mp hd_s).2.1) (Nat.mul_div_le _ _)
      dsimp only [X]; exact_mod_cast this
    have hmd_gt : X < (m : ℝ) * (d : ℝ) := by
      have := mul_lt_mul'' hgt hd_lo (by positivity) hDpos.le
      rwa [div_mul_cancel₀ _ hDpos.ne'] at this
    linarith
  rw [hLHS_eq]
  set B_tot : ℕ := ⌈6 * (N : ℝ) / D ^ ((1 : ℝ) / 3)⌉₊
  set U_vec := (vec3Box B_tot).filter (fun a => isPrimitive3 a ∧ (revVecToCubic a).norm.natAbs ∈ M_sub)
  set V_c := (fundDomainIoc D D).filter (fun γ => isPrimitive3 (cubicToVec3 γ))
  -- Step 1: Integer sum vs lifted primitive sum (`≤ (1/2) * N^2 / L^4`).
  set L_exc : ℕ := zStar D - 1
  have hLexc_ge_half : Real.exp (L ^ ((1 : ℝ) / 4)) / 2 ≤ (L_exc : ℝ) := by
    have h1 : (L_exc : ℝ) = (zStar D : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ zStar D)
    have hexp4 : 4 ≤ Real.exp (L ^ ((1 : ℝ) / 4)) := by
      have hL4 : (2 : ℝ) ≤ L ^ ((1 : ℝ) / 4) := by
        have := Real.rpow_le_rpow (by norm_num) (show (16 : ℝ) ≤ L by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have h16 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      have h2e : (4 : ℝ) ≤ Real.exp 2 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (4 : ℝ) = 2 * 2 := by norm_num
          _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul this this (by norm_num) (Real.exp_pos 1).le
          _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      exact le_trans h2e (Real.exp_le_exp.mpr hL4)
    linarith
  have hlim1 : L ^ (AD + 20) / Real.exp (L ^ ((1 : ℝ) / 4)) < 1 / B_exp := by
    have h := hN₁ N hN1
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  have hL20_div_exp : L ^ 20 / Real.exp (L ^ ((1 : ℝ) / 4)) ≤ 1 / B_exp := by
    have hp : L ^ 20 ≤ L ^ (AD + 20) := pow_le_pow_right₀ hLge1 (by omega)
    exact le_trans (div_le_div_of_nonneg_right hp (Real.exp_pos _).le) hlim1.le
  have hStep1 :
      |(∑ m ∈ M_sub, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D), aIdealWeight N Y (m * d) * f_int d) -
       (∑ a ∈ U_vec, ∑ γ ∈ V_c.filter (fun γ => dot3 a (cubicToVec3 γ) = 0),
          let β := revVecToCubic a
          (if 1 ≤ (β * γ).a ∧ (β * γ).a ≤ (N : ℤ) ∧ 1 ≤ (β * γ).b ∧ (β * γ).b ≤ (N : ℤ) then (1 : ℝ) else 0) *
            (convDeg1Weight A0 γ - zStarModelWeight A0 D γ))| ≤
      (1 / 2 : ℝ) * ((N : ℝ) ^ 2 / L ^ 4) := by
    have hraw := aSide_int_sub_lifted_bound (N := N) (r := r) (U_lo := U_lo) (P_hi := P_hi) (Y := Y)
      (B_tot := B_tot) (τ := τ) (D := D) (Mf := Mf) (S_prev := S_prev)
      (by omega) hτ0 hDpos hMf_nn hUlo (by omega) hzst_le_U (by omega)
      (Nat.le_ceil _) hS_prev A0 rfl hvanish hf_γ_bd hf_d_bd
    have hexp_pos : 0 < Real.exp (L ^ ((1 : ℝ) / 4)) := Real.exp_pos _
    have hinv_Lexc : (1 : ℝ) / (L_exc : ℝ) ≤ 2 / Real.exp (L ^ ((1 : ℝ) / 4)) := by
      rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < L_exc by omega)) hexp_pos]; linarith
    have hterm_inv : 2 * Mf * C_mult * (13 * (N : ℝ) ^ 2 / (L_exc : ℝ)) ≤ (1 / 4 : ℝ) * ((N : ℝ) ^ 2 / L ^ 4) := by
      have h1 : 13 * (N : ℝ) ^ 2 / (L_exc : ℝ) ≤ 26 * (N : ℝ) ^ 2 / Real.exp (L ^ ((1 : ℝ) / 4)) := by
        have := mul_le_mul_of_nonneg_left hinv_Lexc (show 0 ≤ 13 * (N : ℝ) ^ 2 by positivity)
        linarith [show 13 * (N : ℝ) ^ 2 * (1 / (L_exc : ℝ)) = 13 * (N : ℝ) ^ 2 / (L_exc : ℝ) by ring,
          show 13 * (N : ℝ) ^ 2 * (2 / Real.exp (L ^ ((1 : ℝ) / 4))) = 26 * (N : ℝ) ^ 2 / Real.exp (L ^ ((1 : ℝ) / 4)) by ring]
      have hcoef : 52 * C_mf * C_mult ≤ B_exp / 4 := by
        dsimp only [B_exp]
        have h1' : C_mf * C_mult ≤ (C_mf + 1) * (C_mult + 1) * (C_sq + 1) * ((2 : ℝ) ^ AD + 1) := by
          have ha : C_mf ≤ C_mf + 1 := by linarith
          have hb : C_mult ≤ C_mult + 1 := by linarith
          have hc : (1 : ℝ) ≤ C_sq + 1 := by linarith
          have hd : (1 : ℝ) ≤ (2 : ℝ) ^ AD + 1 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) AD]
          have h12 := mul_le_mul ha hb (by positivity) (by positivity)
          have h34 := mul_le_mul hc hd (by positivity) (by positivity)
          have h1234 := mul_le_mul h12 h34 (by positivity) (by positivity)
          linarith [mul_one (C_mf * C_mult)]
        linarith
      have hL16_eq : L ^ 16 / Real.exp (L ^ ((1 : ℝ) / 4)) = (L ^ 20 / Real.exp (L ^ ((1 : ℝ) / 4))) / L ^ 4 := by
        field_simp [hLpos.ne']
      calc 2 * Mf * C_mult * (13 * (N : ℝ) ^ 2 / (L_exc : ℝ))
          ≤ 2 * Mf * C_mult * (26 * (N : ℝ) ^ 2 / Real.exp (L ^ ((1 : ℝ) / 4))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (52 * C_mf * C_mult) * (L ^ 16 / Real.exp (L ^ ((1 : ℝ) / 4))) * (N : ℝ) ^ 2 := by
            dsimp only [Mf]; ring
        _ ≤ (B_exp / 4) * ((1 / B_exp) / L ^ 4) * (N : ℝ) ^ 2 := by
            rw [hL16_eq]
            have hdiv := div_le_div_of_nonneg_right hL20_div_exp (pow_nonneg hLpos.le 4)
            have hmul := mul_le_mul hcoef hdiv (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
        _ = (1 / 4 : ℝ) * ((N : ℝ) ^ 2 / L ^ 4) := by field_simp [hBexp_pos.ne']
    have hterm_sqrt : 2 * Mf * C_mult * (72 * (N : ℝ) * ((Nat.sqrt (3 * N ^ 3) : ℝ) ^ ((1 : ℝ) / 3)) +
          3 * (Nat.sqrt (3 * N ^ 3) : ℝ)) ≤ (1 / 4 : ℝ) * ((N : ℝ) ^ 2 / L ^ 4) := by
      have hM_le : (Nat.sqrt (3 * N ^ 3) : ℝ) ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 2) := by
        have hsq_le : ((Nat.sqrt (3 * N ^ 3) : ℝ)) ^ 2 ≤ (2 * (N : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
          have h1 : (Nat.sqrt (3 * N ^ 3)) ^ 2 ≤ 3 * N ^ 3 := by rw [sq]; exact Nat.sqrt_le (3 * N ^ 3)
          have h1R : ((Nat.sqrt (3 * N ^ 3) : ℝ)) ^ 2 ≤ 3 * (N : ℝ) ^ 3 := by exact_mod_cast h1
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hNpos.le]
          norm_num; nlinarith [pow_nonneg hNpos.le 3]
        nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt (3 * N ^ 3)), Real.rpow_nonneg hNpos.le ((3 : ℝ) / 2)]
      have hM13_le : (Nat.sqrt (3 * N ^ 3) : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
        calc (Nat.sqrt (3 * N ^ 3) : ℝ) ^ ((1 : ℝ) / 3)
            ≤ (2 * (N : ℝ) ^ ((3 : ℝ) / 2)) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (Nat.cast_nonneg _) hM_le (by norm_num)
          _ = (2 : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hNpos.le]; norm_num
          _ ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := Real.rpow_one 2
      have hN12_le : (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) ^ ((3 : ℝ) / 2) := by
        calc (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2)
            = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_add hNpos]; norm_num
      have hsum_M : 72 * (N : ℝ) * ((Nat.sqrt (3 * N ^ 3) : ℝ) ^ ((1 : ℝ) / 3)) + 3 * (Nat.sqrt (3 * N ^ 3) : ℝ) ≤
          150 * (N : ℝ) ^ ((3 : ℝ) / 2) := by
        have h1 : 72 * (N : ℝ) * ((Nat.sqrt (3 * N ^ 3) : ℝ) ^ ((1 : ℝ) / 3)) ≤ 144 * (N : ℝ) ^ ((3 : ℝ) / 2) := by
          have := mul_le_mul_of_nonneg_left hM13_le (show 0 ≤ 72 * (N : ℝ) by positivity)
          linarith [show 72 * (N : ℝ) * (2 * (N : ℝ) ^ ((1 : ℝ) / 2)) = 144 * ((N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2)) by ring]
        linarith
      have hlim4 := hN₄ N hN4
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlim4
      have hN14_le : (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
      have hN32_eq : (N : ℝ) ^ ((3 : ℝ) / 2) = (N : ℝ) ^ 2 / (N : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [eq_div_iff (Real.rpow_pos_of_pos hNpos _).ne', ← Real.rpow_add hNpos,
          show (3 : ℝ) / 2 + 1 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h1 : L ^ 16 / (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (1 / (10 ^ 6 * (C_mf + 1) * (C_mult + 1))) / L ^ 4 := by
        have hrew : L ^ 16 / (N : ℝ) ^ ((1 : ℝ) / 2) = (L ^ 20 / (N : ℝ) ^ ((1 : ℝ) / 2)) / L ^ 4 := by
          field_simp [hLpos.ne']
        rw [hrew]
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg hLpos.le 4)
        exact le_trans (div_le_div_of_nonneg_left (pow_nonneg hLpos.le 20) (Real.rpow_pos_of_pos hNpos _) hN14_le) hlim4.le
      calc 2 * Mf * C_mult * (72 * (N : ℝ) * ((Nat.sqrt (3 * N ^ 3) : ℝ) ^ ((1 : ℝ) / 3)) + 3 * (Nat.sqrt (3 * N ^ 3) : ℝ))
          ≤ 2 * Mf * C_mult * (150 * (N : ℝ) ^ ((3 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hsum_M (by positivity)
        _ = (300 * C_mf * C_mult) * (L ^ 16 / (N : ℝ) ^ ((1 : ℝ) / 2)) * (N : ℝ) ^ 2 := by
            dsimp only [Mf]; rw [hN32_eq]; ring
        _ ≤ (300 * (C_mf + 1) * (C_mult + 1)) * ((1 / (10 ^ 6 * (C_mf + 1) * (C_mult + 1))) / L ^ 4) * (N : ℝ) ^ 2 := by
            have hc : 300 * C_mf * C_mult ≤ 300 * (C_mf + 1) * (C_mult + 1) := by
              have := mul_le_mul (show C_mf ≤ C_mf + 1 by linarith) (show C_mult ≤ C_mult + 1 by linarith) (by positivity) (by positivity)
              linarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul hc h1 (by positivity) (by positivity)) (sq_nonneg _)
        _ ≤ (1 / 4 : ℝ) * ((N : ℝ) ^ 2 / L ^ 4) := by
            have hsimp : 300 * (C_mf + 1) * (C_mult + 1) * (1 / (10 ^ 6 * (C_mf + 1) * (C_mult + 1)) / L ^ 4) * (N : ℝ) ^ 2 =
                (300 / 10 ^ 6 : ℝ) * ((N : ℝ) ^ 2 / L ^ 4) := by
              field_simp [(show (0 : ℝ) < C_mf + 1 by positivity).ne', (show (0 : ℝ) < C_mult + 1 by positivity).ne']
            rw [hsimp]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith [show 2 * Mf * C_mult * (12 * (N : ℝ) ^ 2 / (L_exc : ℝ) +
        72 * (N : ℝ) * ((Nat.sqrt (3 * N ^ 3) : ℝ) ^ ((1 : ℝ) / 3)) + 3 * (Nat.sqrt (3 * N ^ 3) : ℝ) +
        (N : ℝ) ^ 2 / (L_exc : ℝ)) =
      2 * Mf * C_mult * (13 * (N : ℝ) ^ 2 / (L_exc : ℝ)) +
      2 * Mf * C_mult * (72 * (N : ℝ) * ((Nat.sqrt (3 * N ^ 3) : ℝ) ^ ((1 : ℝ) / 3)) + 3 * (Nat.sqrt (3 * N ^ 3) : ℝ)) by ring]
  -- Step 2: Partition `V_c` into 5 dyadic `vec3InfNorm` shells and bound each by `(1/10) * N^2 / L^4`.
  set G_base : ℕ := ⌊(1 / 4 : ℝ) * D ^ ((1 : ℝ) / 3)⌋₊
  have hD13_ge_N13 : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ D ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow hNpos.le hD_ge_N (by norm_num)
  have hN13_ge100 : (100 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have hL25 := hN₃ N hN3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hL25
    have h1 : (1 : ℝ) ≤ L ^ 25 := one_le_pow₀ hLge1
    have h2 : L ^ 25 < (1 / 100 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3) :=
      (div_lt_iff₀ (Real.rpow_pos_of_pos hNpos _)).mp hL25
    linarith
  have hGbase_lo : (1 / 5 : ℝ) * D ^ ((1 : ℝ) / 3) ≤ (G_base : ℝ) := by
    have h1 : (1 / 4 : ℝ) * D ^ ((1 : ℝ) / 3) - 1 < (G_base : ℝ) := by
      dsimp only [G_base]; linarith [Nat.lt_floor_add_one ((1 / 4 : ℝ) * D ^ ((1 : ℝ) / 3))]
    linarith
  have hGbase_hi : (G_base : ℝ) ≤ (1 / 4 : ℝ) * D ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hGbase_pos : 1 ≤ G_base := by
    have : (1 : ℝ) ≤ (G_base : ℝ) := by linarith
    exact_mod_cast this
  set shellPred : ℕ → CubicInt → Prop := fun k γ =>
    (if k = 0 then 2 ^ k * G_base ≤ vec3InfNorm (cubicToVec3 γ) else 2 ^ k * G_base < vec3InfNorm (cubicToVec3 γ)) ∧
    vec3InfNorm (cubicToVec3 γ) ≤ 2 ^ (k + 1) * G_base
  have hVc_cover : ∀ γ ∈ V_c, ∃! k ∈ Finset.range 5, shellPred k γ := by
    intro γ hγ
    have ⟨hγdom, hγlo, hγhi⟩ := mem_fundDomainIoc_iff.mp (Finset.mem_filter.mp hγ).1
    have ⟨hinf_lo, hinf_hi⟩ := vec3InfNorm_bounds_of_inFundDomain hγdom
    have hlo_b : G_base ≤ vec3InfNorm (cubicToVec3 γ) := by
      have h1 : (1 / 4 : ℝ) * D ^ ((1 : ℝ) / 3) ≤ (vec3InfNorm (cubicToVec3 γ) : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hDpos.le hγlo.le (by norm_num)) (by norm_num)) hinf_lo
      exact_mod_cast le_trans hGbase_hi h1
    have hhi_b : vec3InfNorm (cubicToVec3 γ) ≤ 32 * G_base := by
      have h2D : (2 * D) ^ ((1 : ℝ) / 3) ≤ (3 / 2 : ℝ) * D ^ ((1 : ℝ) / 3) := by
        rw [Real.mul_rpow (by norm_num) hDpos.le]
        refine mul_le_mul_of_nonneg_right ?_ hD13_pos.le
        have h3 : (2 : ℝ) ≤ ((3 / 2 : ℝ)) ^ (3 : ℕ) := by norm_num
        have hr := Real.rpow_le_rpow (by norm_num) h3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hr; norm_num at hr; exact hr
      have h1 : (vec3InfNorm (cubicToVec3 γ) : ℝ) ≤ 6 * D ^ ((1 : ℝ) / 3) := by
        have h2 : ((γ.norm : ℝ)) ^ ((1 : ℝ) / 3) ≤ (2 * D) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by exact_mod_cast (norm_pos_of_inFundDomain hγdom).le) (by linarith) (by norm_num)
        linarith
      have h2 : 6 * D ^ ((1 : ℝ) / 3) ≤ (32 * G_base : ℝ) := by linarith
      exact_mod_cast le_trans h1 h2
    exact existsUnique_shell_five hlo_b hhi_b
  -- Decompose the lifted sum over `k ∈ Finset.range 5`.
  have hLift_decomp :
      (∑ a ∈ U_vec, ∑ γ ∈ V_c.filter (fun γ => dot3 a (cubicToVec3 γ) = 0),
        let β := revVecToCubic a
        (if 1 ≤ (β * γ).a ∧ (β * γ).a ≤ (N : ℤ) ∧ 1 ≤ (β * γ).b ∧ (β * γ).b ≤ (N : ℤ) then (1 : ℝ) else 0) *
          (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)) =
      ∑ k ∈ Finset.range 5, ∑ a ∈ U_vec,
        ∑ b ∈ (((V_c.filter (shellPred k)).image cubicToVec3)).filter (fun b => dot3 a b = 0),
          let β := revVecToCubic a
          let γ := vec3ToCubic b
          (if 1 ≤ (β * γ).a ∧ (β * γ).a ≤ (N : ℤ) ∧ 1 ≤ (β * γ).b ∧ (β * γ).b ≤ (N : ℤ) then (1 : ℝ) else 0) *
            (convDeg1Weight A0 γ - zStarModelWeight A0 D γ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpart_V : V_c.filter (fun γ => dot3 a (cubicToVec3 γ) = 0) =
        (Finset.range 5).biUnion (fun k => (V_c.filter (shellPred k)).filter (fun γ => dot3 a (cubicToVec3 γ) = 0)) := by
      ext γ; simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hγ, hdot⟩
        obtain ⟨k, ⟨hk, hpk⟩, _⟩ := hVc_cover γ hγ
        exact ⟨k, hk, ⟨hγ, hpk⟩, hdot⟩
      · rintro ⟨k, _, ⟨hγ, _⟩, hdot⟩; exact ⟨hγ, hdot⟩
    have hdisj_V : Set.PairwiseDisjoint (Finset.range 5 : Set ℕ)
        (fun k => (V_c.filter (shellPred k)).filter (fun γ => dot3 a (cubicToVec3 γ) = 0)) := by
      intro k₁ hk₁ k₂ hk₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro γ h1 h2
      have hγV := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
      have hp1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have hp2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      obtain ⟨k, _, huniq⟩ := hVc_cover γ hγV
      exact hne ((huniq k₁ ⟨hk₁, hp1⟩).trans (huniq k₂ ⟨hk₂, hp2⟩).symm)
    rw [hpart_V, Finset.sum_biUnion hdisj_V]
    refine Finset.sum_congr rfl fun k _ => ?_
    have himg_filt : ((V_c.filter (shellPred k)).image cubicToVec3).filter (fun b => dot3 a b = 0) =
        ((V_c.filter (shellPred k)).filter (fun γ => dot3 a (cubicToVec3 γ) = 0)).image cubicToVec3 := by
      ext b; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨γ, hγ, rfl⟩, hdot⟩; exact ⟨γ, ⟨hγ, hdot⟩, rfl⟩
      · rintro ⟨γ, ⟨hγ, hdot⟩, rfl⟩; exact ⟨⟨γ, hγ, rfl⟩, hdot⟩
    rw [himg_filt, Finset.sum_image (fun _ _ _ _ h => cubicToVec3_injective h)]
    refine Finset.sum_congr rfl fun γ _ => by rw [vec3ToCubic_cubicToVec3]
  -- Bound each of the 5 shells by `(1 / 10) * (N^2 / L^4)`.
  set N_sw : ℕ := 16 * N
  set L_sw : ℝ := Real.log (N_sw : ℝ) + 1
  have hLsw_ge_L : L ≤ L_sw := by
    dsimp only [L, L_sw, N_sw]
    have hle : (N : ℝ) ≤ ((16 * N : ℕ) : ℝ) := by exact_mod_cast (show N ≤ 16 * N by omega)
    linarith [Real.log_le_log hNpos hle]
  have hLsw_le_2L : L_sw ≤ 2 * L := by
    dsimp only [L, L_sw, N_sw]
    have h16 : Real.log ((16 * N : ℕ) : ℝ) = Real.log 16 + L := by
      rw [Nat.cast_mul, Real.log_mul (by norm_num) hNpos.ne']; push_cast; rfl
    have hlog16 : Real.log 16 ≤ 4 := by
      have : (16 : ℝ) ≤ Real.exp 4 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
    linarith
  have hN_tau2 : (100 : ℝ) ≤ (N : ℝ) ^ (τ / 2) := by
    have h1 : 100 / τ ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL_ge_req))
    have h2 : (50 : ℝ) ≤ (τ / 2) * L := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ τ / 2 by positivity)
      have heq : τ / 2 * (100 / τ) = 50 := by field_simp [hτ0.ne']; ring
      linarith
    have h3 : Real.exp 50 ≤ (N : ℝ) ^ (τ / 2) := by
      rw [Real.rpow_def_of_pos hNpos]; exact Real.exp_le_exp.mpr (by linarith)
    have h4 : (100 : ℝ) ≤ Real.exp 50 := by
      have : (51 : ℝ) ≤ Real.exp 50 := by linarith [Real.add_one_le_exp (50 : ℝ)]
      have h5 : Real.exp 5 ≥ 100 := by
        have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (100 : ℝ) ≤ (2.7 : ℝ) ^ 5 := by norm_num
          _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h2 5
          _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
      exact le_trans h5 (Real.exp_le_exp.mpr (by norm_num))
    linarith
  have hper_shell : ∀ k ∈ Finset.range 5,
      |∑ a ∈ U_vec, ∑ b ∈ (((V_c.filter (shellPred k)).image cubicToVec3)).filter (fun b => dot3 a b = 0),
          let β := revVecToCubic a
          let γ := vec3ToCubic b
          (if 1 ≤ (β * γ).a ∧ (β * γ).a ≤ (N : ℤ) ∧ 1 ≤ (β * γ).b ∧ (β * γ).b ≤ (N : ℤ) then (1 : ℝ) else 0) *
            (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)| ≤
        (1 / 10 : ℝ) * ((N : ℝ) ^ 2 / L ^ 4) := by
    intro k hk
    have hk5 : k < 5 := Finset.mem_range.mp hk
    set G0 : ℕ := 2 ^ k * G_base
    set G : ℕ := 2 ^ (k + 1) * G_base
    set inc : Bool := decide (k = 0)
    set V_shell := ((V_c.filter (shellPred k)).image cubicToVec3)
    have hG0_pos : 1 ≤ G0 := Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) hGbase_pos
    have hG_eq : G = 2 * G0 := by dsimp only [G, G0]; rw [pow_succ]; ring
    have hG0_le : G0 ≤ G := by omega
    have hG_le2 : G ≤ 2 * G0 := by omega
    have hpow2_le32 : (2 : ℝ) ^ (k + 1) ≤ 32 := by
      have : 2 ^ (k + 1) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have hpow2_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have hG_lo_D : (2 / 5 : ℝ) * D ^ ((1 : ℝ) / 3) ≤ (G : ℝ) := by
      dsimp only [G]; push_cast
      nlinarith only [hGbase_lo, hpow2_ge2, hD13_pos]
    have hG_hi_D : (G : ℝ) ≤ 8 * D ^ ((1 : ℝ) / 3) := by
      dsimp only [G]; push_cast
      nlinarith only [hGbase_hi, hpow2_le32, hD13_pos]
    have hGpos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (le_trans hG0_pos hG0_le)
    -- Verify `G` lies in `[N_sw^(1/3 + τ/2), N_sw^(1/2 - τ/2)]`.
    have hG_lo_sw : (N_sw : ℝ) ^ ((1 : ℝ) / 3 + τ / 2) ≤ (G : ℝ) := by
      have h1 : (N : ℝ) ^ ((1 : ℝ) / 3 + τ) ≤ D ^ ((1 : ℝ) / 3) := by
        have hX_pow := Real.rpow_le_rpow (by positivity) hX_ge_N3 (show 0 ≤ (1 : ℝ) / 3 + τ by positivity)
        rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_mul hNpos.le] at hX_pow
        have hD_rpow := Real.rpow_le_rpow (by positivity) (le_trans hX_pow hDlo) (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_mul hNpos.le] at hD_rpow
        have hexp : ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3 + τ) * ((1 : ℝ) / 3) = (1 : ℝ) / 3 + τ := by push_cast; ring
        rwa [hexp] at hD_rpow
      have h16_pow : (16 : ℝ) ^ ((1 : ℝ) / 3 + τ / 2) ≤ 16 := by
        calc (16 : ℝ) ^ ((1 : ℝ) / 3 + τ / 2) ≤ (16 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 16 := Real.rpow_one 16
      have hNsw_eq : (N_sw : ℝ) ^ ((1 : ℝ) / 3 + τ / 2) =
          (16 : ℝ) ^ ((1 : ℝ) / 3 + τ / 2) * (N : ℝ) ^ ((1 : ℝ) / 3 + τ / 2) := by
        dsimp only [N_sw]; push_cast; exact Real.mul_rpow (by norm_num) hNpos.le
      have hsplit : (N : ℝ) ^ ((1 : ℝ) / 3 + τ) = (N : ℝ) ^ ((1 : ℝ) / 3 + τ / 2) * (N : ℝ) ^ (τ / 2) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      rw [hNsw_eq]
      calc (16 : ℝ) ^ ((1 : ℝ) / 3 + τ / 2) * (N : ℝ) ^ ((1 : ℝ) / 3 + τ / 2)
          ≤ 16 * (N : ℝ) ^ ((1 : ℝ) / 3 + τ / 2) := mul_le_mul_of_nonneg_right h16_pow (by positivity)
        _ ≤ (2 / 5 : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 3 + τ / 2) * (N : ℝ) ^ (τ / 2)) := by
            nlinarith only [hN_tau2, Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 3 + τ / 2)]
        _ = (2 / 5 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3 + τ) := by rw [← hsplit]
        _ ≤ (2 / 5 : ℝ) * D ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ (G : ℝ) := hG_lo_D
    have hG_hi_sw : (G : ℝ) ≤ (N_sw : ℝ) ^ ((1 : ℝ) / 2 - τ / 2) := by
      have hD_le_pow : D ^ ((1 : ℝ) / 3) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2 - τ) := by
        have hX_eq : X = 3 * (N : ℝ) ^ (3 : ℕ) := by dsimp only [X]; push_cast; rfl
        have h1 : D ^ ((1 : ℝ) / 3) ≤ (X ^ ((1 : ℝ) / 2 - τ)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow hDpos.le hDhi (by norm_num)
        rw [← Real.rpow_mul hXpos.le, hX_eq, Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_mul hNpos.le] at h1
        have hexp : ((3 : ℕ) : ℝ) * (((1 : ℝ) / 2 - τ) * ((1 : ℝ) / 3)) = (1 : ℝ) / 2 - τ := by push_cast; ring
        rw [hexp] at h1
        have h3_le : (3 : ℝ) ^ (((1 : ℝ) / 2 - τ) * ((1 : ℝ) / 3)) ≤ 2 := by
          calc (3 : ℝ) ^ (((1 : ℝ) / 2 - τ) * ((1 : ℝ) / 3)) ≤ (3 : ℝ) ^ ((1 : ℝ) / 2) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
            _ = 2 := by rw [← Real.sqrt_eq_rpow]; norm_num
        exact le_trans h1 (mul_le_mul_of_nonneg_right h3_le (by positivity))
      have hNsw_ge : (N : ℝ) ^ ((1 : ℝ) / 2 - τ / 2) ≤ (N_sw : ℝ) ^ ((1 : ℝ) / 2 - τ / 2) :=
        Real.rpow_le_rpow hNpos.le (by dsimp only [N_sw]; exact_mod_cast (show N ≤ 16 * N by omega)) (by linarith)
      have hsplit : (N : ℝ) ^ ((1 : ℝ) / 2 - τ / 2) = (N : ℝ) ^ ((1 : ℝ) / 2 - τ) * (N : ℝ) ^ (τ / 2) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      calc (G : ℝ) ≤ 8 * D ^ ((1 : ℝ) / 3) := hG_hi_D
        _ ≤ 16 * (N : ℝ) ^ ((1 : ℝ) / 2 - τ) := by linarith only [hD_le_pow]
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2 - τ) * (N : ℝ) ^ (τ / 2) := by
            nlinarith only [hN_tau2, Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 2 - τ)]
        _ = (N : ℝ) ^ ((1 : ℝ) / 2 - τ / 2) := hsplit.symm
        _ ≤ (N_sw : ℝ) ^ ((1 : ℝ) / 2 - τ / 2) := hNsw_ge
    set B : ℕ := ⌈48 * (N : ℝ) / (G : ℝ)⌉₊
    have hB_lo : (N_sw : ℝ) / (4 * (G : ℝ)) ≤ (B : ℝ) := by
      have h1 : (N_sw : ℝ) / (4 * (G : ℝ)) = 4 * (N : ℝ) / (G : ℝ) := by dsimp only [N_sw]; push_cast; ring
      rw [h1]
      exact le_trans (div_le_div_of_nonneg_right (by linarith only [hNpos]) hGpos.le) (Nat.le_ceil _)
    have hG_le_16N : (G : ℝ) ≤ 16 * (N : ℝ) := by
      have h1 : (N_sw : ℝ) ^ ((1 : ℝ) / 2 - τ / 2) ≤ (N_sw : ℝ) :=
        Real.rpow_le_self_of_one_le (by dsimp only [N_sw]; exact_mod_cast (show 1 ≤ 16 * N by omega)) (by linarith only [hτ0])
      have h2 : (N_sw : ℝ) = 16 * (N : ℝ) := by dsimp only [N_sw]; push_cast; rfl
      linarith only [hG_hi_sw, h1, h2]
    have hB_hi : (B : ℝ) ≤ 4 * (N_sw : ℝ) / (G : ℝ) := by
      have h1_le : (1 : ℝ) ≤ 16 * (N : ℝ) / (G : ℝ) := (one_le_div hGpos).mpr hG_le_16N
      have hceil : (B : ℝ) < 48 * (N : ℝ) / (G : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h4Nsw : 4 * (N_sw : ℝ) / (G : ℝ) = 64 * (N : ℝ) / (G : ℝ) := by dsimp only [N_sw]; push_cast; ring
      rw [h4Nsw]
      linarith only [h1_le, hceil, show 48 * (N : ℝ) / (G : ℝ) + 16 * (N : ℝ) / (G : ℝ) = 64 * (N : ℝ) / (G : ℝ) by ring]
    have hB_pos : 1 ≤ B := by
      have h1 : (1 : ℝ) ≤ 48 * (N : ℝ) / (G : ℝ) := (one_le_div hGpos).mpr (by linarith only [hG_le_16N, hNpos])
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := le_trans h1 (Nat.le_ceil _)
      exact_mod_cast hB1
    have hBtot_le_B : B_tot ≤ B := by
      refine Nat.ceil_mono ?_
      rw [div_le_div_iff₀ hD13_pos hGpos]; nlinarith only [hG_hi_D, hNpos]
    have hU_box_B : ∀ a ∈ U_vec, vec3InfNorm a ≤ B := fun a ha =>
      le_trans (mem_vec3Box_iff.mp (Finset.mem_filter.mp ha).1) hBtot_le_B
    have hU_prim : ∀ a ∈ U_vec, isPrimitive3 a := fun a ha => (Finset.mem_filter.mp ha).2.1
    have hU_mem : ∀ a ∈ U_vec, (revVecToCubic a).norm.natAbs ∈ primeProdSet r U_lo P_hi := fun a ha =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp ha).2.2).1
    have hV_def : V_shell = ((fundDomainIoc D D).filter (fun γ =>
        isPrimitive3 (cubicToVec3 γ) ∧
        (if inc then G0 ≤ vec3InfNorm (cubicToVec3 γ) else G0 < vec3InfNorm (cubicToVec3 γ)) ∧
        vec3InfNorm (cubicToVec3 γ) ≤ G)).image cubicToVec3 := by
      dsimp only [V_shell, V_c, shellPred, inc, G0, G]
      congr 1; ext γ; simp only [Finset.mem_filter]
      by_cases hk0 : k = 0 <;> simp [hk0] <;> tauto
    have hV_box : ∀ b ∈ V_shell, vec3InfNorm b ≤ G := by
      intro b hb; rw [hV_def] at hb
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hb
      exact (Finset.mem_filter.mp hγ).2.2.2
    have hV_dom : ∀ b ∈ V_shell, inFundDomain (vec3ToCubic b) := by
      intro b hb; rw [hV_def] at hb
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hb
      rw [vec3ToCubic_cubicToVec3]; exact (mem_fundDomainIoc_iff.mp (Finset.mem_filter.mp hγ).1).1
    -- Super-box partition parameters `K_s = ⌈L^25⌉₊`, `h_s = 2 * G / K_s + 1`.
    set K_s : ℕ := ⌈L ^ 25⌉₊
    have hKs_pos : 1 ≤ K_s := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hceil : L ^ 25 ≤ (K_s : ℝ) := Nat.le_ceil (L ^ 25)
      rw [h0, Nat.cast_zero] at hceil
      have h1 : (1 : ℝ) ≤ L ^ 25 := one_le_pow₀ hLge1
      linarith)
    set h_s : ℕ := 2 * G / K_s + 1
    have hhs_pos : 1 ≤ h_s := Nat.succ_le_succ (Nat.zero_le _)
    have hcov_s : 2 * G < K_s * h_s := by
      have h1 := Nat.lt_div_mul_add (a := 2 * G) (b := K_s) hKs_pos
      have h2 : K_s * h_s = (2 * G) / K_s * K_s + K_s := by dsimp only [h_s]; ring
      rw [h2]; exact h1
    set W : ℕ := 5 * B * h_s
    set c_s : ((ℕ × ℕ) × ℕ) → Vec3Z → ℝ := fun idx_s a =>
      let β := revVecToCubic a
      let γ_s := vec3ToCubic (t2ShortBoxCorner G h_s idx_s)
      if (1 + (W : ℤ) < (β * γ_s).a ∧ (β * γ_s).a < (N : ℤ) - (W : ℤ)) ∧
         (1 + (W : ℤ) < (β * γ_s).b ∧ (β * γ_s).b < (N : ℤ) - (W : ℤ)) then 1 else 0
    -- Part A: Collar decoupling error `≤ (1/20) * N^2 / L^4`.
    have hCollar := shell_collar_decouple_bound (N := N) (r := r) (U_lo := U_lo) (P_hi := P_hi)
      (B := B) (G := G) (K_s := K_s) (h_s := h_s) (τ := τ) (Mf := Mf)
      (by omega) hτ0 hUlo hhs_pos hcov_s hMf_nn U_vec V_shell hU_box_B hU_mem hV_box hV_dom
      (fun γ => convDeg1Weight A0 γ - zStarModelWeight A0 D γ)
      (fun b hb => by
        rw [hV_def] at hb; obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hb
        rw [vec3ToCubic_cubicToVec3]; exact hf_γ_bd γ (Finset.mem_filter.mp hγ).1)
    have hCollar_bd : Mf * ((2 : ℝ) ^ ⌊1 / (2 * τ)⌋₊ * (3 : ℝ) ^ r) * (4 * (N : ℝ) * (2 * (W : ℝ) + 2)) ≤
        (1 / 20 : ℝ) * ((N : ℝ) ^ 2 / L ^ 4) := by
      have hBG_le : (B : ℝ) * (G : ℝ) ≤ 64 * (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hB_hi hGpos.le
        have h4 : 4 * (N_sw : ℝ) / (G : ℝ) * (G : ℝ) = 64 * (N : ℝ) := by
          dsimp only [N_sw]; push_cast; field_simp [hGpos.ne']; ring
        linarith only [hmul, h4]
      have hL25_le_G : L ^ 25 ≤ (G : ℝ) := by
        have h3 := hN₃ N hN3
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h3
        have h1 : L ^ 25 < (1 / 100 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3) :=
          (div_lt_iff₀ (Real.rpow_pos_of_pos hNpos _)).mp h3
        linarith only [h1, hG_lo_D, hD13_ge_N13]
      have hhs_le : (h_s : ℝ) ≤ 3 * (G : ℝ) / L ^ 25 := by
        have hdiv : ((2 * G / K_s : ℕ) : ℝ) ≤ 2 * (G : ℝ) / (K_s : ℝ) := by
          have : ((2 * G / K_s : ℕ) : ℝ) ≤ ((2 * G : ℕ) : ℝ) / (K_s : ℝ) := Nat.cast_div_le
          simpa [Nat.cast_mul] using this
        have hKs_ge : L ^ 25 ≤ (K_s : ℝ) := Nat.le_ceil _
        have h1 : 2 * (G : ℝ) / (K_s : ℝ) ≤ 2 * (G : ℝ) / L ^ 25 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hLpos 25) hKs_ge
        have h2 : (1 : ℝ) ≤ (G : ℝ) / L ^ 25 := (one_le_div (pow_pos hLpos 25)).mpr hL25_le_G
        have hcast : (h_s : ℝ) = ((2 * G / K_s : ℕ) : ℝ) + 1 := by dsimp only [h_s]; push_cast; rfl
        linarith only [hdiv, h1, h2, hcast, show 2 * (G : ℝ) / L ^ 25 + (G : ℝ) / L ^ 25 = 3 * (G : ℝ) / L ^ 25 by ring]
      have hW_le : (W : ℝ) ≤ 960 * (N : ℝ) / L ^ 25 := by
        have hcast : (W : ℝ) = 5 * (B : ℝ) * (h_s : ℝ) := by dsimp only [W]; push_cast; ring
        rw [hcast]
        calc 5 * (B : ℝ) * (h_s : ℝ) ≤ 5 * (B : ℝ) * (3 * (G : ℝ) / L ^ 25) :=
              mul_le_mul_of_nonneg_left hhs_le (by positivity)
          _ = 15 * ((B : ℝ) * (G : ℝ)) / L ^ 25 := by ring
          _ ≤ 15 * (64 * (N : ℝ)) / L ^ 25 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBG_le (by norm_num)) (by positivity)
          _ = 960 * (N : ℝ) / L ^ 25 := by ring
      have h2_le_N : (2 : ℝ) ≤ 40 * (N : ℝ) / L ^ 25 := by
        have hN_ge_N13 : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) :=
          Real.rpow_le_self_of_one_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
        have h3 := hN₃ N hN3
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h3
        have h1 : L ^ 25 < (1 / 100 : ℝ) * (N : ℝ) := lt_of_lt_of_le ((div_lt_iff₀ (Real.rpow_pos_of_pos hNpos _)).mp h3)
          (mul_le_mul_of_nonneg_left hN_ge_N13 (by norm_num))
        rw [le_div_iff₀ (pow_pos hLpos 25)]; linarith only [h1]
      have hcol_w : 4 * (N : ℝ) * (2 * (W : ℝ) + 2) ≤ 8000 * (N : ℝ) ^ 2 / L ^ 25 := by
        have h1 : 2 * (W : ℝ) + 2 ≤ 2000 * (N : ℝ) / L ^ 25 := by
          have ha : 2 * (W : ℝ) + 2 ≤ 1960 * (N : ℝ) / L ^ 25 := by
            linarith only [hW_le, h2_le_N, show 2 * (960 * (N : ℝ) / L ^ 25) + 40 * (N : ℝ) / L ^ 25 = 1960 * (N : ℝ) / L ^ 25 by ring]
          have hb : 1960 * (N : ℝ) / L ^ 25 ≤ 2000 * (N : ℝ) / L ^ 25 :=
            div_le_div_of_nonneg_right (by linarith only [hNpos]) (pow_nonneg hLpos.le 25)
          exact le_trans ha hb
        calc 4 * (N : ℝ) * (2 * (W : ℝ) + 2) ≤ 4 * (N : ℝ) * (2000 * (N : ℝ) / L ^ 25) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 8000 * (N : ℝ) ^ 2 / L ^ 25 := by ring
      have hL_big : 10 ^ 9 * (C_mf + 1) * (C_mult + 1) ≤ L :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL_ge_req)
      have hL5_ge : 160000 * C_mf * C_mult ≤ L ^ 5 := by
        have hCmult_nn : 0 ≤ C_mult := by dsimp only [C_mult]; positivity
        have hprod : C_mf * C_mult ≤ (C_mf + 1) * (C_mult + 1) :=
          mul_le_mul (by linarith only []) (by linarith only []) hCmult_nn (by positivity)
        have h1' : 160000 * (C_mf * C_mult) ≤ 10 ^ 9 * ((C_mf + 1) * (C_mult + 1)) := by
          have hnn : 0 ≤ C_mf * C_mult := mul_nonneg hCmf_pos.le hCmult_nn
          have hmul := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 10 ^ 9)
          linarith only [hnn, hmul]
        have h1 : 160000 * C_mf * C_mult ≤ L := by
          linarith only [h1', hL_big, show 160000 * C_mf * C_mult = 160000 * (C_mf * C_mult) by ring,
            show 10 ^ 9 * (C_mf + 1) * (C_mult + 1) = 10 ^ 9 * ((C_mf + 1) * (C_mult + 1)) by ring]
        exact le_trans h1 (le_self_pow₀ hLge1 (by norm_num : 5 ≠ 0))
      have hL25_eq : L ^ 25 = L ^ 16 * L ^ 5 * L ^ 4 := by rw [← pow_add, ← pow_add]
      calc Mf * C_mult * (4 * (N : ℝ) * (2 * (W : ℝ) + 2))
          ≤ Mf * C_mult * (8000 * (N : ℝ) ^ 2 / L ^ 25) := mul_le_mul_of_nonneg_left hcol_w (by positivity)
        _ = (8000 * C_mf * C_mult / L ^ 5) * ((N : ℝ) ^ 2 / L ^ 4) := by
            dsimp only [Mf]; rw [hL25_eq]
            have h16 : L ^ 16 ≠ 0 := pow_ne_zero 16 hLpos.ne'
            have h5 : L ^ 5 ≠ 0 := pow_ne_zero 5 hLpos.ne'
            have h4 : L ^ 4 ≠ 0 := pow_ne_zero 4 hLpos.ne'
            field_simp [h16, h5, h4]
        _ ≤ (1 / 20 : ℝ) * ((N : ℝ) ^ 2 / L ^ 4) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [div_le_iff₀ (pow_pos hLpos 5)]; linarith only [hL5_ge]
    -- Part B: SW bilinear bound across all `K_s^3` super-boxes `≤ (1/20) * N^2 / L^4`.
    set E_box : ℝ := (G : ℝ) ^ 3 / (Real.log D) ^ (AD + 5)
    set E_np : ℝ := Mf * (C_sq * (2 * D) / (L_exc : ℝ))
    have h_np_bd : ∑ γ ∈ (fundDomainIoc D D).filter (fun γ => ¬ isPrimitive3 (cubicToVec3 γ)),
        |convDeg1Weight A0 γ - zStarModelWeight A0 D γ| ≤ E_np :=
      sum_abs_not_isPrimitive3_le (by linarith only [hD_ge_Dsb, hDsb16]) (by omega) hMf_nn hvanish hf_γ_bd (fun h1 h2 => hCsq h1 h2)
    have h_box_bd : ∀ (M : ℕ), 1 ≤ M → M ≤ ⌈L_sw ^ AQ⌉₊ →
        ∀ (r1 r2 r3 : ℕ), r1 < M → r2 < M → r3 < M →
        ∀ (x₁ x₂ y₁ y₂ z₁ z₂ : ℤ),
          |∑ γ ∈ (fundDomainIoc D D).filter (fun γ =>
              inIntBox x₁ x₂ y₁ y₂ z₁ z₂ γ ∧ vec3InfNorm (cubicToVec3 γ) ≤ G ∧
              cubicCongr M γ ⟨(r1 : ℤ), (r2 : ℤ), (r3 : ℤ)⟩),
            (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)| ≤ E_box := by
      intro M hM1 hMQ r1 r2 r3 hr1 hr2 hr3 x₁ x₂ y₁ y₂ z₁ z₂
      have hM_le_log : (M : ℝ) ≤ (Real.log D) ^ (AQ + 2) :=
        aSide_M_le_log hLpos hLge1 hLsw_ge_L hLsw_le_2L hlogD_ge_L
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL_ge_req)) hMQ
      have hr_mem : (⟨(r1 : ℤ), (r2 : ℤ), (r3 : ℤ)⟩ : CubicInt) ∈ cubicResidueFinset M :=
        mem_cubicResidueFinset_iff.mpr
          ⟨⟨Nat.cast_nonneg r1, by dsimp; exact_mod_cast hr1⟩,
           ⟨Nat.cast_nonneg r2, by dsimp; exact_mod_cast hr2⟩,
           ⟨Nat.cast_nonneg r3, by dsimp; exact_mod_cast hr3⟩⟩
      exact hsb hD_ge_Dsb hDpos.le le_rfl (le_trans hG0_pos hG0_le) (by linarith only [hG_lo_D]) (by linarith only [hG_hi_D, hD13_pos])
        A0 hA0_adm hconv_le1 x₁ x₂ y₁ y₂ z₁ z₂ hM1 hM_le_log hr_mem
    have hE_disc : 2 * E_box + E_np ≤ (G : ℝ) ^ 3 / L_sw ^ AD :=
      aSide_E_disc_le hDpos hLpos hLge1 hLsw_ge_L hLsw_le_2L hlogD_ge_L hGpos hG_lo_D
        rfl hCmf_pos hCsq_pos (by dsimp only [C_mult]; positivity) hBexp_pos rfl
        (by exact_mod_cast (show 0 < L_exc by omega)) hLexc_ge_half
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL_ge_req)) hlim1.le
    have hSW_shell := shell_superboxes_sw_bound (N_sw := N_sw) (B := B) (G := G) (G0 := G0)
      (K_s := K_s) (h_s := h_s) (E := E) (D_r := D) (Mf := Mf) (E_box := E_box) (E_np := E_np)
      (A0 := A0) (by omega) hB_pos hG0_pos hG0_le hMf_nn inc U_vec V_shell hU_box_B hV_def
      hf_γ_bd h_np_bd (hAQ ▸ h_box_bd) (hAD ▸ hE_disc)
      (fun V c f hVp hVb hVn hf =>
        hsw_master N_sw B G G0 (by omega) hB_pos hG0_pos hG0_le hG_le2 hG_lo_sw hG_hi_sw hB_lo hB_hi
          U_vec V c f hU_prim hU_box_B hVp hVb hVn hMf_nn hf)
      c_s (fun _ _ _ _ => by dsimp only [c_s]; split_ifs <;> norm_num)
    have hSW_bd : ((K_s : ℝ) ^ 3 / L_sw ^ E) * (60 * (Mf + 1) * ((B : ℝ) * (G : ℝ)) ^ 2) ≤
        (1 / 20 : ℝ) * ((N : ℝ) ^ 2 / L ^ 4) := by
      have hKs_le : (K_s : ℝ) ≤ 2 * L ^ 25 := by
        have h1 : (K_s : ℝ) < L ^ 25 + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2 : (1 : ℝ) ≤ L ^ 25 := one_le_pow₀ hLge1
        linarith only [h1, h2]
      have hBG_le : (B : ℝ) * (G : ℝ) ≤ 64 * (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hB_hi hGpos.le
        have h4 : 4 * (N_sw : ℝ) / (G : ℝ) * (G : ℝ) = 64 * (N : ℝ) := by
          dsimp only [N_sw]; push_cast; field_simp [hGpos.ne']; ring
        linarith only [hmul, h4]
      exact aSide_SW_bd_le hE hNpos.le hLpos hLge1 hLsw_ge_L (Nat.cast_nonneg _) hKs_le
        (by positivity) hBG_le rfl hCmf_pos (by dsimp only [C_mult]; positivity)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL_ge_req))
    have htri := abs_add_le
      ((∑ a ∈ U_vec, ∑ b ∈ V_shell.filter (fun b => dot3 a b = 0),
          let β := revVecToCubic a; let γ := vec3ToCubic b
          (if 1 ≤ (β * γ).a ∧ (β * γ).a ≤ (N : ℤ) ∧ 1 ≤ (β * γ).b ∧ (β * γ).b ≤ (N : ℤ) then (1 : ℝ) else 0) *
            (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)) -
       (∑ idx_s ∈ t2ShortBoxIdx K_s, ∑ a ∈ U_vec, c_s idx_s a *
          ∑ b ∈ (t2ShortBox3 G h_s idx_s V_shell).filter (fun b => dot3 a b = 0),
            (convDeg1Weight A0 (vec3ToCubic b) - zStarModelWeight A0 D (vec3ToCubic b))))
      (∑ idx_s ∈ t2ShortBoxIdx K_s, ∑ a ∈ U_vec, c_s idx_s a *
        ∑ b ∈ (t2ShortBox3 G h_s idx_s V_shell).filter (fun b => dot3 a b = 0),
          (convDeg1Weight A0 (vec3ToCubic b) - zStarModelWeight A0 D (vec3ToCubic b)))
    rw [sub_add_cancel] at htri
    linarith only [htri, hCollar, hCollar_bd, hSW_shell, hSW_bd]
  have hStep2 :
      |∑ a ∈ U_vec, ∑ γ ∈ V_c.filter (fun γ => dot3 a (cubicToVec3 γ) = 0),
        let β := revVecToCubic a
        (if 1 ≤ (β * γ).a ∧ (β * γ).a ≤ (N : ℤ) ∧ 1 ≤ (β * γ).b ∧ (β * γ).b ≤ (N : ℤ) then (1 : ℝ) else 0) *
          (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)| ≤
      (1 / 2 : ℝ) * ((N : ℝ) ^ 2 / L ^ 4) := by
    rw [hLift_decomp]
    calc |∑ k ∈ Finset.range 5, _|
        ≤ ∑ k ∈ Finset.range 5, |∑ a ∈ U_vec,
            ∑ b ∈ (((V_c.filter (shellPred k)).image cubicToVec3)).filter (fun b => dot3 a b = 0),
              let β := revVecToCubic a; let γ := vec3ToCubic b
              (if 1 ≤ (β * γ).a ∧ (β * γ).a ≤ (N : ℤ) ∧ 1 ≤ (β * γ).b ∧ (β * γ).b ≤ (N : ℤ) then (1 : ℝ) else 0) *
                (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range 5, ((1 / 10 : ℝ) * ((N : ℝ) ^ 2 / L ^ 4)) := Finset.sum_le_sum hper_shell
      _ = (1 / 2 : ℝ) * ((N : ℝ) ^ 2 / L ^ 4) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num; ring
  have htri_fin := abs_add_le
    ((∑ m ∈ M_sub, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
        (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D), aIdealWeight N Y (m * d) * f_int d) -
     (∑ a ∈ U_vec, ∑ γ ∈ V_c.filter (fun γ => dot3 a (cubicToVec3 γ) = 0),
        let β := revVecToCubic a
        (if 1 ≤ (β * γ).a ∧ (β * γ).a ≤ (N : ℤ) ∧ 1 ≤ (β * γ).b ∧ (β * γ).b ≤ (N : ℤ) then (1 : ℝ) else 0) *
          (convDeg1Weight A0 γ - zStarModelWeight A0 D γ)))
    (∑ a ∈ U_vec, ∑ γ ∈ V_c.filter (fun γ => dot3 a (cubicToVec3 γ) = 0),
      let β := revVecToCubic a
      (if 1 ≤ (β * γ).a ∧ (β * γ).a ≤ (N : ℤ) ∧ 1 ≤ (β * γ).b ∧ (β * γ).b ≤ (N : ℤ) then (1 : ℝ) else 0) *
        (convDeg1Weight A0 γ - zStarModelWeight A0 D γ))
  rw [sub_add_cancel] at htri_fin
  linarith only [htri_fin, hStep1, hStep2]

/-- **`a`-Side Replacement Theorem**:
    replaces the convolution indicator `1_{d = u * p, u ∈ S_prev, p prime}` on the `a`-side
    by `zStarModelNormWeight A0 D d` up to `N^2 / (log N)^4`. -/
theorem typeII_aSide_replace_conv_by_zStarModel
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 12) {r Y : ℕ} (hY : 24 ≤ Y) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N →
        let X : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
        ∀ {D : ℝ} {U_lo P_hi : ℕ},
          X ^ ((1 : ℝ) / 3 + τ) ≤ D → D ≤ X ^ ((1 : ℝ) / 2 - τ) →
          X ^ (2 * τ) ≤ (U_lo : ℝ) → (P_hi : ℝ) ≤ X →
          ∀ (S_prev : Finset ℕ),
            (∀ u ∈ S_prev, 1 ≤ u ∧ (u : ℝ) ≤ D / D ^ (2 * τ) ∧
              (∀ q : ℕ, q.Prime → q < zStar D → ¬ q ∣ u) ∧
              (∀ q : ℕ, q.Prime → q ∣ u → 2 * D / (u : ℝ) < (q : ℝ))) →
            let M_set := primeProdSet r U_lo P_hi
            let A0 := (fundDomainFinset (D / D ^ (2 * τ))).filter (fun α₀ => α₀.norm.natAbs ∈ S_prev)
            |(∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
                  (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
                aIdealWeight N Y (m * d) *
                  (if ∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ d = u * p then (1 : ℝ) else 0)) -
             (∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
                  (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
                aIdealWeight N Y (m * d) * zStarModelNormWeight A0 D d)| ≤
              (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 4 :=
  typeII_aSide_replace_conv_by_zStarModel_aux hτ0 hτ1 hY 100 (swTypeIIExpQ 100) (swTypeIIExpD 100) rfl rfl rfl

/-! ## Section 5: Master Dyadic Type II Convolution Cancellation (`typeII_dyadic_conv_diff_bound`) -/

/-- **Unconditional Proof of `TypeIIDyadicConvDiffHyp`**:
    combines `typeII_aSide_replace_conv_by_zStarModel`, `typeII_bSide_replace_conv_by_zStarModel`,
    and `zStarModel_rough_main_term_diff_bound` via a single triangle inequality. -/
theorem typeII_dyadic_conv_diff_bound : TypeIIDyadicConvDiffHyp := by
  intro τ hτ0 hτ1 r hr
  obtain ⟨Y₀, C_Y, hY₀24, hCY_pos, hMain⟩ := zStarModel_rough_main_term_diff_bound hτ0 hτ1 hr
  refine ⟨Y₀, C_Y, hY₀24, hCY_pos, ?_⟩
  intro Y hY
  have hY24 : 24 ≤ Y := le_trans hY₀24 hY
  obtain ⟨C_N, N_m, hCN_pos, hNm16, hMainY⟩ := hMain hY
  obtain ⟨N_a, hNa16, hA⟩ := typeII_aSide_replace_conv_by_zStarModel hτ0 hτ1 (r := r) hY24
  obtain ⟨N_b, hNb16, hB⟩ := typeII_bSide_replace_conv_by_zStarModel hτ0 hτ1 (r := r) hY24
  refine ⟨C_N + 2, max (max N_m N_a) (max N_b 16), by linarith, le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
  intro N hN X L D U_lo P_hi hDlo hDhi hUlo hPhi hr1 S_prev hS_prev M_set A0 S_A0
  have hNm : N_m ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hNa : N_a ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hNb : N_b ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hA0_sub : ∀ α₀ ∈ A0, inFundDomain α₀ ∧ (α₀.norm.natAbs : ℝ) ≤ D / D ^ (2 * τ) := fun α₀ hα =>
    ⟨(mem_fundDomainFinset.mp (Finset.mem_filter.mp hα).1).1, (hS_prev _ (Finset.mem_filter.mp hα).2).2.1⟩
  have hm_bd := hMainY N hNm hDlo hDhi hUlo hPhi hr1 A0 hA0_sub
  have ha_bd := hA N hNa hDlo hDhi hUlo hPhi S_prev hS_prev
  have hb_bd := hB N hNb hDlo hDhi hUlo hPhi S_prev hS_prev
  set ind : ℕ → ℝ := fun d => if ∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ d = u * p then 1 else 0
  set SumA_c : ℝ := ∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
      (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D), aIdealWeight N Y (m * d) * ind d
  set SumB_c : ℝ := ∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
      (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D), bIdealWeight N Y (m * d) * ind d
  set SumA_z : ℝ := ∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
      (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D), aIdealWeight N Y (m * d) * zStarModelNormWeight A0 D d
  set SumB_z : ℝ := ∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
      (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D), bIdealWeight N Y (m * d) * zStarModelNormWeight A0 D d
  have hdiff_eq :
      (∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D), idealDiffWeight N Y (m * d) * ind d) =
      (SumA_c - SumA_z) + (SumA_z - SumB_z) - (SumB_c - SumB_z) := by
    have hsub : (∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D), idealDiffWeight N Y (m * d) * ind d) =
        SumA_c - SumB_c := by
      dsimp only [SumA_c, SumB_c]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold idealDiffWeight; ring
    linarith
  have ht1 := abs_sub ((SumA_c - SumA_z) + (SumA_z - SumB_z)) (SumB_c - SumB_z)
  have ht2 := abs_add_le (SumA_c - SumA_z) (SumA_z - SumB_z)
  have hL_ge1 : 1 ≤ L := by
    have h1 : Real.exp 1 ≤ (N : ℝ) :=
      le_trans (show Real.exp 1 ≤ (16 : ℝ) by linarith [Real.exp_one_lt_d9]) (by exact_mod_cast hN16)
    have := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at this
  have hL_pos : 0 < L := by linarith
  have hlogL1_ge1 : 1 ≤ (Real.log L + 1) ^ 2 := by
    have : 0 ≤ Real.log L := Real.log_nonneg hL_ge1
    nlinarith
  have hSA0_nn : 0 ≤ S_A0 := Finset.sum_nonneg fun _ _ => by positivity
  have hN2L4_le : (N : ℝ) ^ 2 / L ^ 4 ≤ (S_A0 + 1) * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) := by
    have h1 : (N : ℝ) ^ 2 / L ^ 4 ≤ (N : ℝ) ^ 2 / L ^ 3 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hL_pos 3) (by
        calc L ^ 3 = L ^ 3 * 1 := by ring
          _ ≤ L ^ 3 * L := mul_le_mul_of_nonneg_left hL_ge1 (by positivity)
          _ = L ^ 4 := by ring)
    have h2 : (N : ℝ) ^ 2 / L ^ 3 ≤ (N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3 :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (N : ℝ)]) (pow_nonneg hL_pos.le 3)
    have h3 : (N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3 ≤
        (S_A0 + 1) * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) := by
      nlinarith [show 0 ≤ (N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3 by positivity]
    linarith
  change |∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
      (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D), idealDiffWeight N Y (m * d) * ind d| ≤ _
  rw [hdiff_eq]
  linarith [ht1, ht2, ha_bd, hb_bd, hm_bd, hN2L4_le]

end

end HeathBrown2001

