import Mathlib
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.Core
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.BjsBridge
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.CoarseAnalyticBridge
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.SmallCore
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.GrhPrimeAP
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.SmallSieveDirect
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.ShortSwitchBoxesAux
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.ShortSwitchBoxes
import Conjectures.Goldbach.Cai2002ChenTheoremSmallPrimes19over20.ShortSieveEval

open scoped BigOperators
open CaiChenCore CaiBjsBridge CaiSmallCore CaiGrhPrimeAP CaiSieveDirect
  CaiShortSwitchBoxes CaiShortSieveEval

namespace CaiAssembly

private lemma weighted_margin_ge :
    (55 / 1000 : ℝ) ≤ (20 / 19 : ℝ) * realDirectIntegral - (θ / θSw) * realSwitchIntegral := by
  obtain ⟨I_D, hID_eq⟩ : ∃ x : ℝ, x = realDirectIntegral := ⟨realDirectIntegral, rfl⟩
  obtain ⟨I_S, hIS_eq⟩ : ∃ x : ℝ, x = realSwitchIntegral := ⟨realSwitchIntegral, rfl⟩
  have hd_num : ((3925211964 : ℚ) / 1000000000 : ℝ) ≤ (CaiChenCoarse.directCert : ℝ) := by
    exact_mod_cast CaiChenCoarse.directCert_ge
  have hs_num : (CaiChenCoarse.switchCert : ℝ) ≤ ((3883557368 : ℚ) / 1000000000 : ℝ) := by
    exact_mod_cast CaiChenCoarse.switchCert_le
  have h1 : (3925211964 : ℝ) / 1000000000 ≤ (CaiChenCoarse.directCert : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hd_num
  have h2 : (CaiChenCoarse.switchCert : ℝ) ≤ (3883557368 : ℝ) / 1000000000 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hs_num
  have hD : (3925211964 : ℝ) / 1000000000 - 1 / 63504 ≤ I_D := by
    rw [hID_eq]
    exact le_trans (sub_le_sub_right h1 _) CaiCoarseAnalyticBridge.directCert_sub_loss_le_realDirectIntegral
  have hS : I_S ≤ (3883557368 : ℝ) / 1000000000 := by
    rw [hIS_eq]
    exact le_trans CaiCoarseAnalyticBridge.realSwitchIntegral_le_switchCert h2
  have hratio : θ / θSw = (2333 : ℝ) / 2225 := by
    unfold θ θSw; norm_num
  rw [← hID_eq, ← hIS_eq, hratio]
  linarith

private lemma rem_log9_le_smallScale {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1048576 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      C * (XReal N / (Real.log (N : ℝ)) ^ 9) ≤ δ * smallScale N := by
  set L₀ : ℝ := max 1 (2 * C / δ)
  set N₀ : ℕ := max 1048576 (Nat.ceil (Real.exp L₀))
  refine ⟨N₀, le_max_left _ _, fun N hN => ?_⟩
  have hNbig : 1048576 ≤ N := (le_max_left _ _).trans hN
  have hlog_ge : L₀ ≤ Real.log (N : ℝ) :=
    (Real.log_exp L₀).symm.trans_le
      (Real.log_le_log (Real.exp_pos L₀)
        ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)))
  have hlog1 : 1 ≤ Real.log (N : ℝ) := (le_max_left 1 _).trans hlog_ge
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlog_2C : 2 * C / δ ≤ Real.log (N : ℝ) := (le_max_right 1 _).trans hlog_ge
  have hpow7 : 2 * C / δ ≤ (Real.log (N : ℝ)) ^ 7 := by
    have hpow6 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 6 := one_le_pow₀ hlog1
    have h7 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 7 := by
      have hmul := mul_le_mul_of_nonneg_left hpow6 hlog_pos.le
      simpa [pow_succ'] using hmul
    exact hlog_2C.trans h7
  have hC_le : C ≤ (δ / 2) * (Real.log (N : ℝ)) ^ 7 := by
    have hmul := mul_le_mul_of_nonneg_left hpow7 (show 0 ≤ δ / 2 by positivity)
    have hid : (δ / 2) * (2 * C / δ) = C := by field_simp [hδ.ne']
    linarith
  have hXpos := XReal_pos (N := N) (by omega)
  have hstep1 : C * (XReal N / (Real.log (N : ℝ)) ^ 9) ≤
      δ * ((1 / 2 : ℝ) * XReal N / (Real.log (N : ℝ)) ^ 2) := by
    rw [show C * (XReal N / (Real.log (N : ℝ)) ^ 9) = C * XReal N / (Real.log (N : ℝ)) ^ 9 by ring,
      show δ * ((1 / 2 : ℝ) * XReal N / (Real.log (N : ℝ)) ^ 2) =
        (δ / 2) * XReal N / (Real.log (N : ℝ)) ^ 2 by ring,
      div_le_div_iff₀ (pow_pos hlog_pos 9) (sq_pos_of_pos hlog_pos)]
    have hpow9 : (Real.log (N : ℝ)) ^ 9 = (Real.log (N : ℝ)) ^ 7 * (Real.log (N : ℝ)) ^ 2 := by
      rw [← pow_add]
    rw [hpow9]
    have hmul := mul_le_mul_of_nonneg_right hC_le (mul_nonneg hXpos.le (sq_nonneg (Real.log (N : ℝ))))
    linarith
  exact hstep1.trans (mul_le_mul_of_nonneg_left (smallScale_ge_div (by omega)) hδ.le)

/-- Main quantitative short-range Chen theorem at `X = N^(19/20)` conditional on `GrhPsiHyp`. -/
theorem cai_2002_chen_small_primes_of_grh (hGRH : GrhPsiHyp) :
    ∃ (c_cai : ℝ) (N₀ : ℕ),
      0 < c_cai ∧ 16 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → Even N →
        c_cai * XReal N / (Real.log (N : ℝ)) ^ 2 ≤ (goodCountSmall N : ℝ) := by
  obtain ⟨I_D, hID_eq⟩ : ∃ x : ℝ, x = realDirectIntegral := ⟨realDirectIntegral, rfl⟩
  obtain ⟨I_S, hIS_eq⟩ : ∃ x : ℝ, x = realSwitchIntegral := ⟨realSwitchIntegral, rfl⟩
  have hmargin : (55 / 1000 : ℝ) ≤ (20 / 19 : ℝ) * I_D - (θ / θSw) * I_S := by
    rw [hID_eq, hIS_eq]; exact weighted_margin_ge
  obtain ⟨C_dir, hCdir_pos, N_dir, hNdir_big, hDir⟩ :=
    direct_sieve_lower_bound_small (1 / 200) (by norm_num)
  obtain ⟨N_drem, _, hDrem⟩ := directRemErrorSmall_bound hGRH
  obtain ⟨N_dlog, _, hDlog⟩ := rem_log9_le_smallScale hCdir_pos (δ := 1 / 200) (by norm_num)
  obtain ⟨N_sw, _, hSw⟩ := switched_sieve_upper_bound_small hGRH (1 / 200) (by norm_num)
  obtain ⟨C_sw, hCsw_pos, N_srem, _, hSrem⟩ := shortSwitchRemError_bound hGRH
  obtain ⟨N_slog, _, hSlog⟩ := rem_log9_le_smallScale hCsw_pos (δ := 1 / 200) (by norm_num)
  obtain ⟨N_nsq, _, hNsq⟩ := nonSquarefree_rough_small_cai (1 / 200) (by norm_num)
  set N₀ : ℕ := max (max (max N_dir N_drem) (max N_dlog N_sw)) (max (max N_srem N_slog) N_nsq)
  have hN₀_big : 1048576 ≤ N₀ :=
    hNdir_big.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨1 / 200, N₀, by norm_num, by omega, fun N hN hEven => ?_⟩
  have hN_dir : N_dir ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
  have hN_drem : N_drem ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hN
  have hN_dlog : N_dlog ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
  have hN_sw : N_sw ≤ N := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
  have hN_srem : N_srem ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN_slog : N_slog ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN_nsq : N_nsq ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hNbig : 1048576 ≤ N := hN₀_big.trans hN
  have hpt := pointwise_chen_weight_ineq_small hNbig
  have h1 := hDir N hN_dir hEven
  rw [← hID_eq, smallDirectScale] at h1
  have h2 : C_dir * directRemErrorSmall N ≤ (1 / 200 : ℝ) * smallScale N :=
    (mul_le_mul_of_nonneg_left (hDrem N hN_drem) hCdir_pos.le).trans (hDlog N hN_dlog)
  have h3 := hSw N hN_sw hEven
  rw [← hIS_eq] at h3
  have h4 : shortSwitchRemError N ≤ (1 / 200 : ℝ) * smallScale N :=
    (hSrem N hN_srem).trans (hSlog N hN_slog)
  have h5 := hNsq N hN_nsq
  have hss_pos := smallScale_pos (by omega : 2 ≤ N)
  have hss_ge := smallScale_ge_div (by omega : 2 ≤ N)
  have hcoef : (1 / 50 : ℝ) * smallScale N ≤
      ((20 / 19 : ℝ) * (I_D - 1 / 200) - ((θ / θSw) * I_S + 1 / 200) - 3 / 200) * smallScale N :=
    mul_le_mul_of_nonneg_right (by linarith) hss_pos.le
  have htwo_good : (1 / 50 : ℝ) * smallScale N ≤ 2 * (goodCountSmall N : ℝ) := by
    have hrhs :
        (I_D - 1 / 200) * ((20 / 19 : ℝ) * smallScale N) - (1 / 200 : ℝ) * smallScale N -
        (((θ / θSw) * I_S + 1 / 200) * smallScale N + (1 / 200 : ℝ) * smallScale N) -
        (1 / 200 : ℝ) * smallScale N =
        ((20 / 19 : ℝ) * (I_D - 1 / 200) - ((θ / θSw) * I_S + 1 / 200) - 3 / 200) * smallScale N := by
      ring
    linarith
  have hscale_div : (1 / 100 : ℝ) * XReal N / (Real.log (N : ℝ)) ^ 2 ≤ (1 / 50 : ℝ) * smallScale N := by
    have hmul := mul_le_mul_of_nonneg_left hss_ge (by norm_num : (0 : ℝ) ≤ 1 / 50)
    linarith [show (1 / 50 : ℝ) * ((1 / 2 : ℝ) * XReal N / (Real.log (N : ℝ)) ^ 2) =
      (1 / 100 : ℝ) * XReal N / (Real.log (N : ℝ)) ^ 2 by ring]
  linarith [show (1 / 200 : ℝ) * XReal N / (Real.log (N : ℝ)) ^ 2 =
    ((1 / 100 : ℝ) * XReal N / (Real.log (N : ℝ)) ^ 2) / 2 by ring]

end CaiAssembly
