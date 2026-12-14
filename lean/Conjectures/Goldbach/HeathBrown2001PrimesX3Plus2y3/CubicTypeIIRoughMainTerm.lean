import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIIRoughMainTermA

/-!
# Type II Rough Main-Term Cancellation (`zStarModelWeight` on `a`-side vs `b`-side)

Combines `CubicTypeIIRoughMainTermA.roughMainTerm_aSide_eval` with the `b`-side interval
evaluation (`interval_bIdealWeight_zstar_sifted_asymptotic`) and uniform Euler-product proximity
(`abs_prod_one_sub_typeIDensity_sub_ideal_le`) to prove `zStarModel_rough_main_term_diff_bound`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators Finset
open scoped Classical

noncomputable section

/-! ## Section 4: Master Rough Main-Term Cancellation Theorem -/

set_option maxHeartbeats 2400000 in
/-- **Master Rough Main-Term Cancellation Theorem (`zStarModelWeight` `a`-side vs `b`-side)**:
    For every `τ ∈ (0, 1/12)` and `r ≥ 1`, there exist `Y₀ ≥ 24` and a constant `C_Y > 0`
    (depending ONLY on `τ` and `r`, INDEPENDENT of `Y`, `N`, `D`, `A0`) such that for every
    `Y ≥ Y₀`, there exist `C_N > 0` and `N₀ ≥ 16` such that for all `N ≥ N₀`,
    `D ∈ [X^(1/3 + τ), X^(1/2 - τ)]` (`X = 3 * N^3`), `U_lo ≥ X^(2*τ)`, `P_hi ≤ X`
    (and the `r = 1` boundary condition), and any `A0` with norms `≤ D / D^(2*τ)`,
    the `a`-side vs `b`-side `z_*`-rough smooth-model difference is at most
    `C_Y * (1 / Y) * S_A0 * (N^2 / L^2) + C_N * (S_A0 + 1) * (N^2 * (log L + 1)^2 / L^3)`. -/
theorem zStarModel_rough_main_term_diff_bound
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 12) {r : ℕ} (hr : 1 ≤ r) :
    ∃ (Y₀ : ℕ) (C_Y : ℝ), 24 ≤ Y₀ ∧ 0 < C_Y ∧
      ∀ {Y : ℕ}, Y₀ ≤ Y →
        ∃ (C_N : ℝ) (N₀ : ℕ), 0 < C_N ∧ 16 ≤ N₀ ∧
          ∀ (N : ℕ), N₀ ≤ N →
            let X : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
            let L : ℝ := Real.log (N : ℝ)
            ∀ {D : ℝ} {U_lo P_hi : ℕ},
              X ^ ((1 : ℝ) / 3 + τ) ≤ D → D ≤ X ^ ((1 : ℝ) / 2 - τ) →
              X ^ (2 * τ) ≤ (U_lo : ℝ) → (P_hi : ℝ) ≤ X →
              (r = 1 → (U_lo : ℝ) ≤ (X / (Real.log X) ^ 4) / (2 * D) ∧ X / D ≤ (P_hi : ℝ)) →
              ∀ (A0 : Finset CubicInt),
                (∀ α₀ ∈ A0, inFundDomain α₀ ∧ (α₀.norm.natAbs : ℝ) ≤ D / D ^ (2 * τ)) →
                let M_set := primeProdSet r U_lo P_hi
                let S_A0 : ℝ := ∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ)
                |(∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
                      (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
                    aIdealWeight N Y (m * d) * zStarModelNormWeight A0 D d) -
                 (∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
                      (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
                    bIdealWeight N Y (m * d) * zStarModelNormWeight A0 D d)| ≤
                  C_Y * (1 / (Y : ℝ)) * S_A0 * ((N : ℝ) ^ 2 / L ^ 2) +
                  C_N * (S_A0 + 1) * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) := by
  -- Step 1: Choose `Y₀ ≥ 24` and `Y`-independent `C_Y` using `tendsto_idealMainTermConst_sigma0`.
  obtain ⟨Y_lim, hYlim⟩ := (Metric.tendsto_atTop.mp tendsto_idealMainTermConst_sigma0) 1 zero_lt_one
  set Y₀ : ℕ := max Y_lim 24
  have h2τ0 : 0 < 2 * τ := by positivity
  have h2τ1 : 2 * τ ≤ 1 := by linarith
  obtain ⟨X_tot, hXtot16, hM_tot⟩ := sum_idealTypeIDensityMul_primeProdSet_le h2τ0 h2τ1 r
  obtain ⟨X_band, hXband16, hM_band⟩ := primeProdSet_harmonic_band_bound h2τ0 h2τ1 hr
  obtain ⟨C_sbd, X_sbd, hCsbd_pos, hXsbd16, hsbd⟩ := primeProdSet_short_band_bound h2τ0 h2τ1 hr
  obtain ⟨C_const, X_const, hCconst_pos, hXconst16, hconst⟩ := primeProdSet_roughMainH_constancy hτ0 hτ1 hr
  obtain ⟨c_surv, hcsurv_pos, hcsurv⟩ := idealSurvivalProd_ge_inv_log_pow
  set B_tot : ℝ := (64 / (2 * τ)) ^ r
  set C_H : ℝ := (3 / (2 * τ)) * ((64 / (2 * τ)) ^ (r - 1) * (32 * (Real.log 2 + 1) / (2 * τ)))
  set C_Y : ℝ := (sigma0 + 1) * 24 * C_H
  have hCY_pos : 0 < C_Y := by
    have h1 := sigma0_pos
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  refine ⟨Y₀, C_Y, le_max_right _ _, hCY_pos, ?_⟩
  intro Y hY0
  have hY24 : 24 ≤ Y := le_trans (le_max_right _ _) hY0
  have hideal_le : idealMainTermConst Y ≤ sigma0 + 1 := by
    have h := hYlim Y (le_trans (le_max_left _ _) hY0)
    rw [Real.dist_eq] at h
    linarith [(abs_sub_le_iff.mp h.le).1]
  have hideal_pos : 0 < idealMainTermConst Y := by
    rw [← idealMainTermConst_eq_ratio]
    exact div_pos
      (mul_pos coprimeLatticeDensity_one_pos
        (Finset.prod_pos fun p hp => one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2))
      (mul_pos gamma0_pos
        (Finset.prod_pos fun p hp => idealLocalSurvival_pos (Finset.mem_filter.mp hp).2))
  -- Instantiate tile and interval `z_*`-rough sieves at this `Y`.
  obtain ⟨N_tile, hNtile16, htile_sieve⟩ := tile_zstar_sifted_asymptotic hY24 hτ0 hτ1
  obtain ⟨N_int, hNint16, hint_sieve⟩ := interval_bIdealWeight_zstar_sifted_asymptotic hY24 hτ0 hτ1 r
  -- Asymptotic thresholds for `N`.
  set C_surv : ℝ := 4 ^ 16 / (gamma0 * c_surv)
  have hCsurv_pos : 0 < C_surv := by have := gamma0_pos; positivity
  -- Thresholds so that:
  -- (a) `X = 3 * N^3 ≥ max X_tot (max X_band (max X_sbd X_const))`,
  -- (b) `L = log N ≥ max (1000 / τ) (Real.exp 20)`,
  -- (c) `zStar D > Y` and `zStar D ≤ X^(2*τ)` (for `D ≥ X^(1/3 + τ)`),
  -- (d) `R_tile = ⌈L^24⌉₊ ≤ N`,
  -- (e) `(r * 6^r * (4 * L + 2)) / X^(2*τ) ≤ 1 / L^20`.
  have hlim_zstar : Tendsto (fun N : ℕ => Real.exp ((4 * Real.log (N : ℝ)) ^ ((1 : ℝ) / 4)) / (N : ℝ) ^ (2 * τ))
      atTop (nhds 0) := by
    have h1 := Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
      (show -(τ) < 0 by linarith) (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    refine squeeze_zero' (Filter.Eventually.of_forall fun N => by positivity) ?_ h1
    filter_upwards [Filter.eventually_ge_atTop (⌈Real.exp ((4 / τ) ^ (4 : ℕ))⌉₊ + 16)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hL_ge : (4 / τ) ^ (4 : ℕ) ≤ Real.log (N : ℝ) := by
      have hle : Real.exp ((4 / τ) ^ (4 : ℕ)) ≤ (N : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp ((4 / τ) ^ (4 : ℕ))⌉₊ ≤ N by omega))
      have := Real.log_le_log (Real.exp_pos _) hle; rwa [Real.log_exp] at this
    have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by positivity) hL_ge
    have h14_le : (4 * Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) ≤ τ * Real.log (N : ℝ) := by
      have hmul : (4 * Real.log (N : ℝ)) ≤ (τ * Real.log (N : ℝ)) ^ (4 : ℕ) := by
        have h4 : (4 / τ) ^ (4 : ℕ) * Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ (4 : ℕ) := by
          have h1 : (4 / τ) ^ (4 : ℕ) ≤ (Real.log (N : ℝ)) ^ (3 : ℕ) := by
            have hL1 : 1 ≤ Real.log (N : ℝ) := by
              have : (1 : ℝ) ≤ 4 / τ := by rw [le_div_iff₀ hτ0]; linarith
              exact le_trans (one_le_pow₀ this) hL_ge
            exact le_trans hL_ge (le_self_pow₀ hL1 (by norm_num : 3 ≠ 0))
          calc (4 / τ) ^ (4 : ℕ) * Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ (3 : ℕ) * Real.log (N : ℝ) :=
                mul_le_mul_of_nonneg_right h1 hLpos.le
            _ = (Real.log (N : ℝ)) ^ (4 : ℕ) := by ring
        have hτ4 : 4 ≤ (4 / τ) ^ (4 : ℕ) * τ ^ (4 : ℕ) := by
          rw [div_pow, div_mul_cancel₀ _ (pow_pos hτ0 4).ne']; norm_num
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
  obtain ⟨N_zst, hNzst⟩ := (Metric.tendsto_atTop.mp hlim_zstar) 1 zero_lt_one
  have hlim_rho : Tendsto (fun N : ℕ =>
      ((r : ℝ) * (6 : ℝ) ^ r * (4 * Real.log (N : ℝ) + 2)) * (Real.log (N : ℝ)) ^ 20 / (N : ℝ) ^ (6 * τ))
      atTop (nhds 0) := by
    have h21 := (tendsto_log_pow_div_rpow_nat (α := 6 * τ) (by positivity) 21).const_mul (6 * (r : ℝ) * (6 : ℝ) ^ r)
    rw [mul_zero] at h21
    refine squeeze_zero' (Filter.Eventually.of_forall fun N => by
      by_cases h0 : N = 0
      · subst h0; simp
      · have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
        positivity) ?_ h21
    filter_upwards [Filter.eventually_ge_atTop 16] with N hN
    have hL1 : 1 ≤ Real.log (N : ℝ) := by
      have h16 : Real.exp 1 ≤ (N : ℝ) :=
        le_trans (show Real.exp 1 ≤ (16 : ℝ) by linarith [Real.exp_one_lt_d9]) (by exact_mod_cast hN)
      have := Real.log_le_log (Real.exp_pos 1) h16; rwa [Real.log_exp] at this
    have h4L2 : 4 * Real.log (N : ℝ) + 2 ≤ 6 * Real.log (N : ℝ) := by linarith
    have hmul : ((r : ℝ) * (6 : ℝ) ^ r * (4 * Real.log (N : ℝ) + 2)) * (Real.log (N : ℝ)) ^ 20 ≤
        6 * (r : ℝ) * (6 : ℝ) ^ r * (Real.log (N : ℝ)) ^ 21 := by
      have hrew : 6 * (r : ℝ) * (6 : ℝ) ^ r * (Real.log (N : ℝ)) ^ 21 =
          ((r : ℝ) * (6 : ℝ) ^ r * (6 * Real.log (N : ℝ))) * (Real.log (N : ℝ)) ^ 20 := by ring
      rw [hrew]; gcongr
    have hdiv := div_le_div_of_nonneg_right hmul (Real.rpow_nonneg (Nat.cast_nonneg N) (6 * τ))
    linarith [show 6 * (r : ℝ) * (6 : ℝ) ^ r * ((Real.log (N : ℝ)) ^ 21 / (N : ℝ) ^ (6 * τ)) =
      6 * (r : ℝ) * (6 : ℝ) ^ r * (Real.log (N : ℝ)) ^ 21 / (N : ℝ) ^ (6 * τ) by ring]
  obtain ⟨N_rho, hNrho⟩ := (Metric.tendsto_atTop.mp hlim_rho) 1 zero_lt_one
  have hlim_R : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 24 / (N : ℝ)) atTop (nhds 0) := by
    have h := tendsto_log_pow_div_rpow_nat (α := 1) zero_lt_one 24
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [Real.rpow_one]
  obtain ⟨N_Rtile, hNRtile⟩ := (Metric.tendsto_atTop.mp hlim_R) (1 / 2) (by norm_num)
  set X_need : ℝ := max (max X_tot X_band) (max X_sbd X_const)
  set L_need : ℝ := max (max (1000 / τ) (Real.exp 20)) (max ((Real.log ((Y : ℝ) + 2)) ^ 4 + 100) (B_tot + 10))
  set N_big : ℕ := max (⌈X_need⌉₊ + 16) (⌈Real.exp L_need⌉₊ + 16)
  set N₀ : ℕ := max (max (max N_tile N_int) (max N_zst N_rho)) (max N_Rtile (max N_big 16))
  -- Explicit `C_N` absorbing all `O(N^2 * (log L + 1)^2 / L^3)` errors.
  set C_N : ℝ :=
    (sigma0 + 1) * (4 * C_const + 10 ^ 5 * (B_tot + C_sbd + 1) / τ ^ 2 + 100 * C_H) +
    100 * C_surv / τ + 10
  refine ⟨C_N, N₀, ?_, le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
  · have := sigma0_pos; have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp only [C_N, B_tot, C_H]; positivity
  intro N hN X L D U_lo P_hi hDlo hDhi hUlo hPhi hr1 A0 hA0 M_set S_A0
  -- Unpack `N` thresholds.
  have hN_tile : N_tile ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN))
  have hN_int : N_int ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN))
  have hN_zst : N_zst ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN))
  have hN_rho : N_rho ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN))
  have hN_Rtile : N_Rtile ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN_big : N_big ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hXpos : 0 < X := by dsimp only [X]; push_cast; positivity
  have hX_ge_N : (N : ℝ) ≤ X := by
    dsimp only [X]; exact_mod_cast (show N ≤ 3 * N ^ 3 by
      have : N ≤ N ^ 3 := le_self_pow₀ (by omega : 1 ≤ N) (by norm_num : 3 ≠ 0); omega)
  have hX_ge_need : X_need ≤ X := by
    have h1 : X_need ≤ (N : ℝ) := le_trans (Nat.le_ceil _)
      (by exact_mod_cast (show ⌈X_need⌉₊ ≤ N by omega))
    linarith
  have hL_ge_need : L_need ≤ L := by
    have h1 : Real.exp L_need ≤ (N : ℝ) := le_trans (Nat.le_ceil _)
      (by exact_mod_cast (show ⌈Real.exp L_need⌉₊ ≤ N by omega))
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  have hL_ge_1000τ : 1000 / τ ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge_need)
  have hL_ge_exp20 : Real.exp 20 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL_ge_need)
  have hL_ge_Y : (Real.log ((Y : ℝ) + 2)) ^ 4 + 100 ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL_ge_need)
  have hL_ge_Btot : B_tot + 10 ≤ L :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL_ge_need)
  have hL_ge100 : 100 ≤ L := by
    have : 0 ≤ (Real.log ((Y : ℝ) + 2)) ^ 4 := by positivity
    linarith
  have hLpos : 0 < L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg hL_ge1
  have hτL_ge : 1000 ≤ τ * L := by
    have := mul_le_mul_of_nonneg_left hL_ge_1000τ hτ0.le
    rwa [mul_div_cancel₀ _ hτ0.ne'] at this
  have hlogX_ge_L : L ≤ Real.log X := Real.log_le_log hNpos hX_ge_N
  have hlogX_le_4L : Real.log X ≤ 4 * L := by
    have hX_le : X ≤ (N : ℝ) ^ (4 : ℕ) := by
      dsimp only [X]; push_cast
      have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
      nlinarith [pow_nonneg hNpos.le 3]
    have := Real.log_le_log hXpos hX_le
    rw [Real.log_pow] at this; push_cast at this; exact this
  have hlogX_pos : 0 < Real.log X := by linarith
  -- `D` bounds: `16 ≤ D`, `(1/3) * L ≤ log D ≤ 4 * L`.
  have hX_ge1 : 1 ≤ X := by linarith [show (16 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN16]
  have hD_ge_N : (N : ℝ) ≤ D := by
    have hN3 : (N : ℝ) ^ (3 : ℕ) ≤ X := by
      dsimp only [X]; exact_mod_cast Nat.le_mul_of_pos_left (N ^ 3) (by omega : 0 < 3)
    have h1 := Real.rpow_le_rpow (by positivity) hN3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
    exact le_trans h1 (le_trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)) hDlo)
  have hD16 : 16 ≤ D := le_trans (by exact_mod_cast hN16) hD_ge_N
  have hDpos : 0 < D := by linarith
  have hD_le_X : D ≤ X := le_trans hDhi
    (le_trans (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith : (1 : ℝ) / 2 - τ ≤ 1)) (by rw [Real.rpow_one]))
  have hlogD_ge_L : L ≤ Real.log D := Real.log_le_log hNpos hD_ge_N
  have hlogD_ge_third : (1 / 3) * L ≤ Real.log D := by linarith
  have hlogD_le_4L : Real.log D ≤ 4 * L := le_trans (Real.log_le_log hDpos hD_le_X) hlogX_le_4L
  -- `zStar D` bounds: `Y < zStar D` and `(zStar D : ℝ) ≤ U_lo`!
  have hYz : Y < zStar D := by
    have hY2_pos : (0 : ℝ) < (Y : ℝ) + 2 := by positivity
    have hlog_ge : Real.log ((Y : ℝ) + 2) ≤ (Real.log D) ^ ((1 : ℝ) / 4) := by
      have hpow : (Real.log ((Y : ℝ) + 2)) ^ (4 : ℕ) ≤ Real.log D := by linarith
      have hrp := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hlnn : 0 ≤ Real.log ((Y : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Y])
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlnn,
        show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at hrp
      exact hrp
    have hexp := Real.exp_le_exp.mpr hlog_ge
    rw [Real.exp_log hY2_pos] at hexp
    have hfl : Y + 1 ≤ zStar D := Nat.le_floor (by push_cast; linarith)
    omega
  have hz3 : 3 ≤ zStar D := by omega
  have hz_le_Ulo : zStar D ≤ U_lo := by
    have h1 := hNzst N hN_zst
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have h2 : Real.exp ((4 * L) ^ ((1 : ℝ) / 4)) ≤ (N : ℝ) ^ (2 * τ) := by
      have := (div_lt_iff₀ (Real.rpow_pos_of_pos hNpos _)).mp h1; linarith
    have h3 : (zStar D : ℝ) ≤ Real.exp ((4 * L) ^ ((1 : ℝ) / 4)) := by
      calc (zStar D : ℝ) ≤ Real.exp ((Real.log D) ^ ((1 : ℝ) / 4)) := Nat.floor_le (Real.exp_pos _).le
        _ ≤ Real.exp ((4 * L) ^ ((1 : ℝ) / 4)) :=
            Real.exp_le_exp.mpr (Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlogD_le_4L (by norm_num))
    have h4 : (N : ℝ) ^ (2 * τ) ≤ X ^ (2 * τ) := Real.rpow_le_rpow hNpos.le hX_ge_N (by positivity)
    exact_mod_cast le_trans h3 (le_trans h2 (le_trans h4 hUlo))
  have hU5 : 5 ≤ U_lo := by omega
  have hUpos : (0 : ℝ) < (U_lo : ℝ) := by exact_mod_cast (show 0 < U_lo by omega)
  -- `idealSurvivalProd` lower bound: `1 / (gamma0 * idealSurvivalProd (zStar D)) ≤ C_surv * L^16`.
  have hinv_surv : (1 : ℝ) / (gamma0 * idealSurvivalProd (zStar D)) ≤ C_surv * L ^ 16 := by
    have hs := hcsurv (zStar D) hz3
    have hlogz_le : Real.log (zStar D : ℝ) ≤ (4 * L) ^ ((1 : ℝ) / 4) := by
      have hz_pos : (0 : ℝ) < (zStar D : ℝ) := by exact_mod_cast (show 0 < zStar D by omega)
      have := Real.log_le_log hz_pos (Nat.floor_le (Real.exp_pos _).le)
      rw [Real.log_exp] at this
      exact le_trans this (Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlogD_le_4L (by norm_num))
    have hlogz_pos : 0 < Real.log (zStar D : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < zStar D by omega))
    have hpow64 : (Real.log (zStar D : ℝ)) ^ (64 : ℝ) ≤ 4 ^ 16 * L ^ 16 := by
      calc (Real.log (zStar D : ℝ)) ^ (64 : ℝ)
          ≤ ((4 * L) ^ ((1 : ℝ) / 4)) ^ (64 : ℝ) := Real.rpow_le_rpow hlogz_pos.le hlogz_le (by norm_num)
        _ = (4 * L) ^ (((1 : ℝ) / 4) * 64) := (Real.rpow_mul (by positivity) _ _).symm
        _ = (4 * L) ^ (16 : ℕ) := by rw [show ((1 : ℝ) / 4) * 64 = (16 : ℕ) by norm_num, Real.rpow_natCast]
        _ = 4 ^ 16 * L ^ 16 := by ring
    have hge : c_surv / (4 ^ 16 * L ^ 16) ≤ idealSurvivalProd (zStar D) :=
      le_trans (div_le_div_of_nonneg_left hcsurv_pos.le (Real.rpow_pos_of_pos hlogz_pos _) hpow64) hs
    have hmul := mul_le_mul_of_nonneg_left hge gamma0_pos.le
    calc (1 : ℝ) / (gamma0 * idealSurvivalProd (zStar D))
        ≤ 1 / (gamma0 * (c_surv / (4 ^ 16 * L ^ 16))) :=
          one_div_le_one_div_of_le (by have := gamma0_pos; positivity) hmul
      _ = C_surv * L ^ 16 := by
          dsimp only [C_surv]; field_simp [gamma0_pos.ne', hcsurv_pos.ne', hLpos.ne']
  -- Restrict `M_set` to `M_sub := M_set.filter (m ≤ X / D)` without changing either sum.
  set M_sub := M_set.filter (fun m : ℕ => (m : ℝ) ≤ X / D)
  have hMsub_spec : ∀ m ∈ M_sub, 1 ≤ m ∧ (m : ℝ) ≤ X / D ∧ Squarefree m ∧
      m.primeFactors.card ≤ r ∧ Nat.Coprime m (primorial Y) ∧
      ∀ p ∈ (Finset.Ico (Y + 1) (zStar D)).filter Nat.Prime, ¬ p ∣ m := by
    intro m hm
    have ⟨hmM, hmX⟩ := Finset.mem_filter.mp hm
    have ⟨hm1, _, hsqf, hcard, hpf⟩ := mem_primeProdSet_iff.mp hmM
    have hcopY : Nat.Coprime m (primorial Y) := by
      refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
      have ⟨hpIcc, hpr⟩ := Finset.mem_filter.mp hp
      have hpY := (Finset.mem_Icc.mp hpIcc).2
      exact ((Nat.Prime.coprime_iff_not_dvd hpr).mpr fun hdvd => by
        have hmem_pf : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by omega⟩
        have := (hpf p hmem_pf).1; omega).symm
    refine ⟨hm1, hmX, hsqf, by omega, hcopY, fun p hp hdvd => ?_⟩
    have ⟨hpIco, hpr⟩ := Finset.mem_filter.mp hp
    have hmem_pf : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by omega⟩
    have hpU := (hpf p hmem_pf).1
    have hpz := (Finset.mem_Ico.mp hpIco).2
    omega
  have hMsub_restrict : ∀ w : ℕ → ℝ,
      (∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D), w (m * d) * zStarModelNormWeight A0 D d) =
      (∑ m ∈ M_sub, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D), w (m * d) * zStarModelNormWeight A0 D d) := by
    intro w
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => ?_).symm
    have hgt : X / D < (m : ℝ) := by
      by_contra hle; push Not at hle; exact hnot (Finset.mem_filter.mpr ⟨hm, hle⟩)
    refine Finset.sum_eq_zero fun d hd => ?_
    exfalso
    have ⟨hd_s, hd_lo, _⟩ := Finset.mem_filter.mp hd
    have hd_le := (mem_harmanSiftSet_iff.mp hd_s).2.1
    have hmd_le : (m : ℝ) * (d : ℝ) ≤ X := by
      have hm1 := (mem_primeProdSet_iff.mp hm).1
      have : m * d ≤ 3 * N ^ 3 := le_trans (Nat.mul_le_mul_left m hd_le) (Nat.mul_div_le _ _)
      dsimp only [X]; exact_mod_cast this
    have hmd_gt : X < (m : ℝ) * (d : ℝ) := by
      have := mul_lt_mul'' hgt hd_lo (by positivity) hDpos.le
      rwa [div_mul_cancel₀ _ hDpos.ne'] at this
    linarith
  rw [hMsub_restrict (aIdealWeight N Y), hMsub_restrict (bIdealWeight N Y)]
  -- `typeIDensity` vs `idealTypeIDensityMul` sum bound `E_ρ ≤ 1 / L^20`.
  have hEρ_le : ∑ m ∈ M_sub, |typeIDensity m - idealTypeIDensityMul m| ≤ 1 / L ^ 20 := by
    have h1 := sum_abs_typeIDensity_sub_ideal_le (r := r) (U_lo := U_lo) (P_hi := P_hi) (M := 3 * N ^ 3)
      hU5 (by have : 1 ≤ N ^ 3 := one_le_pow₀ (by omega); omega) (M_sub := M_sub) fun m hm => by
        refine ⟨(Finset.mem_filter.mp hm).1, ?_⟩
        have hle : (m : ℝ) ≤ X := le_trans (Finset.mem_filter.mp hm).2
          (div_le_self hXpos.le (by linarith))
        dsimp only [X] at hle; exact_mod_cast hle
    have hU_ge : (N : ℝ) ^ (6 * τ) ≤ (U_lo : ℝ) := by
      have hN3 : (N : ℝ) ^ (3 : ℕ) ≤ X := by
        dsimp only [X]; exact_mod_cast Nat.le_mul_of_pos_left (N ^ 3) (by omega : 0 < 3)
      have h := Real.rpow_le_rpow (by positivity) hN3 (by positivity : (0 : ℝ) ≤ 2 * τ)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
        show ((3 : ℕ) : ℝ) * (2 * τ) = 6 * τ by push_cast; ring] at h
      exact le_trans h hUlo
    have hrho := hNrho N hN_rho
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hrho
    calc ∑ m ∈ M_sub, |typeIDensity m - idealTypeIDensityMul m|
        ≤ (r : ℝ) * (6 : ℝ) ^ r * (Real.log X + 2) / (U_lo : ℝ) := h1
      _ ≤ (r : ℝ) * (6 : ℝ) ^ r * (4 * L + 2) / (N : ℝ) ^ (6 * τ) :=
          div_le_div₀ (by positivity) (by gcongr) (Real.rpow_pos_of_pos hNpos _) hU_ge
      _ ≤ 1 / L ^ 20 := by
          rw [le_div_iff₀ (pow_pos hLpos 20)]
          have : (r : ℝ) * (6 : ℝ) ^ r * (4 * L + 2) / (N : ℝ) ^ (6 * τ) * L ^ 20 =
              ((r : ℝ) * (6 : ℝ) ^ r * (4 * L + 2)) * L ^ 20 / (N : ℝ) ^ (6 * τ) := by ring
          linarith
  have hMtot_bd : ∑ m ∈ M_set, idealTypeIDensityMul m ≤ B_tot :=
    hM_tot (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX_ge_need) hUlo hPhi
  have hMsub_id_L2 : ∀ S_m ⊆ M_sub, ∑ m ∈ S_m, idealTypeIDensityMul m ≤ L ^ 2 := fun S_m hSm =>
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Subset.trans hSm (Finset.filter_subset _ _))
      fun _ _ _ => Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp))
      (le_trans hMtot_bd (by nlinarith))
  have hMsub_td_L2 : ∀ S_m ⊆ M_sub, ∑ m ∈ S_m, typeIDensity m ≤ L ^ 2 := fun S_m hSm => by
    have hpt : ∀ m ∈ S_m, typeIDensity m ≤ idealTypeIDensityMul m + |typeIDensity m - idealTypeIDensityMul m| :=
      fun m _ => by linarith [le_abs_self (typeIDensity m - idealTypeIDensityMul m)]
    have hsum1 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib] at hsum1
    have h1 := hMsub_id_L2 S_m hSm
    have h2 : ∑ m ∈ S_m, |typeIDensity m - idealTypeIDensityMul m| ≤ 1 / L ^ 20 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSm fun _ _ _ => abs_nonneg _) hEρ_le
    have hinv_le : 1 / L ^ 20 ≤ 1 := by rw [div_le_one (pow_pos hLpos 20)]; exact one_le_pow₀ hL_ge1
    have hbt : B_tot + 1 ≤ L ^ 2 := by nlinarith
    have h3 : ∑ m ∈ S_m, idealTypeIDensityMul m ≤ B_tot :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Subset.trans hSm (Finset.filter_subset _ _))
        fun _ _ _ => Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp))
        hMtot_bd
    linarith
  -- Set tiling parameter `R := ⌈L^24⌉₊`.
  set R : ℕ := ⌈L ^ 24⌉₊
  have hR_ge : L ^ 24 ≤ (R : ℝ) := Nat.le_ceil _
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ (R : ℝ) := le_trans (one_le_pow₀ hL_ge1) hR_ge
    exact_mod_cast this
  have hR_le_2 : (R : ℝ) ≤ 2 * L ^ 24 := by
    have hlt : (R : ℝ) < L ^ 24 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ L ^ 24 := one_le_pow₀ hL_ge1
    linarith
  have hR_le_N : R ≤ N := by
    have h := hNRtile N hN_Rtile
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have h1 : L ^ 24 ≤ (N : ℝ) / 2 := by
      have := (div_lt_iff₀ hNpos).mp h; linarith
    have h2 : (R : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast h2
  -- Euler product ratio `ratio_P` and `|ratio_P - 1| ≤ 24 / Y`.
  set P := (Finset.Ico (Y + 1) (zStar D)).filter Nat.Prime
  set ratio_P : ℝ := (∏ p ∈ P, (1 - typeIDensity p)) / (∏ p ∈ P, (1 - idealTypeIDensity p))
  have hP_id_pos : 0 < ∏ p ∈ P, (1 - idealTypeIDensity p) := Finset.prod_pos fun p hp => by
    have h := idealLocalSurvival_pos (Finset.mem_filter.mp hp).2
    unfold idealTypeIDensity; linarith
  have hP_td_pos : 0 < ∏ p ∈ P, (1 - typeIDensity p) :=
    Finset.prod_pos fun p hp => one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2
  have hratio_diff : |ratio_P - 1| ≤ 24 / (Y : ℝ) := by
    have h := abs_prod_one_sub_typeIDensity_sub_ideal_le hY24 P fun p hp =>
      ⟨(Finset.mem_filter.mp hp).2, by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1; omega⟩
    have hrew : ratio_P - 1 = ((∏ p ∈ P, (1 - typeIDensity p)) - (∏ p ∈ P, (1 - idealTypeIDensity p))) /
        (∏ p ∈ P, (1 - idealTypeIDensity p)) := by
      dsimp only [ratio_P]; field_simp [hP_id_pos.ne']
    rw [hrew, abs_div, abs_of_pos hP_id_pos, div_le_iff₀ hP_id_pos]
    linarith
  have hratio_le2 : ratio_P ≤ 2 := by
    have hY24R : (24 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY24
    have h24 : 24 / (Y : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hY24R
    linarith [(abs_sub_le_iff.mp hratio_diff).1]
  have hratio_nn : 0 ≤ ratio_P := div_nonneg hP_td_pos.le hP_id_pos.le
  -- Bound on `roughMainH A0 M_set D X`: `0 ≤ roughMainH ≤ C_H * S_A0 / L^2`.
  have hSA0_nn : 0 ≤ S_A0 := Finset.sum_nonneg fun _ _ => by positivity
  have hHX_bd : 0 ≤ roughMainH A0 M_set D X ∧ roughMainH A0 M_set D X ≤ C_H * S_A0 / L ^ 2 := by
    have hconv_ub : ∀ x : ℝ, D ≤ x → 0 ≤ convDensitySum A0 x ∧ convDensitySum A0 x ≤ 3 * S_A0 / (2 * τ * L) := by
      intro x hx
      have h := convDensitySum_le_of_ge hτ0 hD16 hx hA0
      refine ⟨h.1, ?_⟩
      calc convDensitySum A0 x ≤ S_A0 / (2 * τ * Real.log D) := h.2
        _ ≤ S_A0 / (2 * τ * ((1 / 3) * L)) := div_le_div_of_nonneg_left hSA0_nn (by positivity) (by nlinarith)
        _ = 3 * S_A0 / (2 * τ * L) := by field_simp [hτ0.ne', hLpos.ne']
    have hnn : 0 ≤ roughMainH A0 M_set D X := Finset.sum_nonneg fun m hm => by
      have ⟨hmM, _, hmhi⟩ := Finset.mem_filter.mp hm
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (mem_primeProdSet_iff.mp hmM).1
      have hd_ge : D ≤ X / (m : ℝ) := (le_div_iff₀ hmpos).mpr (by have := (le_div_iff₀ hDpos).mp hmhi; linarith)
      exact mul_nonneg (Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp))
        (hconv_ub _ hd_ge).1
    refine ⟨hnn, ?_⟩
    have hbd_m := hM_band (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX_ge_need) hUlo hPhi
      (A := X / (2 * D)) (B := X / D) (K := 2) (by positivity) (by norm_num) (by ring_nf; exact le_rfl)
    calc roughMainH A0 M_set D X
        ≤ ∑ m ∈ M_set.filter (fun m : ℕ => X / (2 * D) < (m : ℝ) ∧ (m : ℝ) ≤ X / D),
            idealTypeIDensityMul m * (3 * S_A0 / (2 * τ * L)) := Finset.sum_le_sum fun m hm => by
          have ⟨hmM, _, hmhi⟩ := Finset.mem_filter.mp hm
          have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (mem_primeProdSet_iff.mp hmM).1
          have hd_ge : D ≤ X / (m : ℝ) := (le_div_iff₀ hmpos).mpr (by have := (le_div_iff₀ hDpos).mp hmhi; linarith)
          exact mul_le_mul_of_nonneg_left (hconv_ub _ hd_ge).2
            (Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp))
      _ = (∑ m ∈ M_set.filter (fun m : ℕ => X / (2 * D) < (m : ℝ) ∧ (m : ℝ) ≤ X / D),
            idealTypeIDensityMul m) * (3 * S_A0 / (2 * τ * L)) := (Finset.sum_mul _ _ _).symm
      _ ≤ ((64 / (2 * τ)) ^ (r - 1) * (32 * (Real.log 2 + 1) / (2 * τ * Real.log X))) *
            (3 * S_A0 / (2 * τ * L)) := mul_le_mul_of_nonneg_right hbd_m (by positivity)
      _ ≤ ((64 / (2 * τ)) ^ (r - 1) * (32 * (Real.log 2 + 1) / (2 * τ * L))) *
            (3 * S_A0 / (2 * τ * L)) := by
          have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          gcongr
      _ = C_H * S_A0 / L ^ 2 := by dsimp only [C_H]; ring
  -- Define the `a`-side and `b`-side target sums and evaluate each via `abstract_window_zStarModel_approx`.
  set SumA : ℝ := ∑ m ∈ M_sub, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
      (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
    aIdealWeight N Y (m * d) * zStarModelNormWeight A0 D d
  set SumB : ℝ := ∑ m ∈ M_sub, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
      (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
    bIdealWeight N Y (m * d) * zStarModelNormWeight A0 D d
  set V_cut : ℝ := X / (Real.log X) ^ 4
  set η_win : ℝ := 2000 / L ^ 20
  have hη_pos : 0 < η_win := by positivity
  have hη_le12 : η_win ≤ 1 / 2 := by
    dsimp only [η_win]
    rw [div_le_div_iff₀ (pow_pos hLpos 20) (by norm_num)]
    have hL2 : (100 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL_ge100 2
    have hL20 : L ^ 2 ≤ L ^ 20 := pow_le_pow_right₀ hL_ge1 (by norm_num)
    linarith
  have hsbd_η : ∀ A : ℝ, 0 < A →
      ∑ m ∈ M_set.filter (fun m : ℕ => A < (m : ℝ) ∧ (m : ℝ) ≤ (1 + η_win) * A),
        idealTypeIDensityMul m ≤ C_sbd * (2001 / L ^ 20) := fun A hA => by
    have h := hsbd (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX_ge_need) hUlo hPhi hA hη_pos.le hη_le12
    refine le_trans h (mul_le_mul_of_nonneg_left ?_ hCsbd_pos.le)
    have h1 : η_win / Real.log X ≤ 2000 / L ^ 20 := by
      calc η_win / Real.log X ≤ η_win / 1 := div_le_div_of_nonneg_left hη_pos.le zero_lt_one (by linarith)
        _ = 2000 / L ^ 20 := by dsimp only [η_win]; ring
    have h2 : 1 / (Real.log X) ^ 20 ≤ 1 / L ^ 20 :=
      one_div_le_one_div_of_le (pow_pos hLpos 20) (pow_le_pow_left₀ hLpos.le hlogX_ge_L 20)
    linarith [show (2000 : ℝ) / L ^ 20 + 1 / L ^ 20 = 2001 / L ^ 20 by ring]
  have hE_const : ∀ v : ℝ, V_cut ≤ v → v ≤ X →
      |roughMainH A0 M_set D v - roughMainH A0 M_set D X| ≤
        C_const * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) := by
    intro v hvlo hvhi
    have hc := hconst (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX_ge_need)
      hDlo hDhi hvlo hvhi hUlo hPhi
      (fun h1 => by
        have := hr1 h1
        exact ⟨le_trans this.1 (div_le_div_of_nonneg_right hvlo (by positivity)), this.2⟩) A0 hA0
    refine le_trans hc (mul_le_mul_of_nonneg_left ?_ (by positivity))
    -- `log(log X) + 1 ≤ 2 * (log L + 1)`? Wait: `log X ≤ 4 * L ⇒ log(log X) ≤ log L + log 4 ≤ log L + 2`,
    -- and `(Real.log X)^3 ≥ L^3`, wait: we just need `(log(log X) + 1)^2 / (log X)^3 ≤ 4 * (log L + 1)^2 / L^3`!
    -- Actually, wait: `log X ≥ L` and `log X ≤ 4 * L` ⇒ `log(log X) + 1 ≤ log L + log 4 + 1 ≤ log L + 3 ≤ 3 * (log L + 1)`!
    -- Even better: `log X ≥ 3 * L` (since `X = 3 * N^3 ≥ N^3`!), so `(Real.log X)^3 ≥ 27 * L^3`!!
    -- And `(log(log X) + 1)^2 ≤ (3 * (log L + 1))^2 = 9 * (log L + 1)^2 ≤ 27 * (log L + 1)^2`!!
    have hlogX_ge_3L : 3 * L ≤ Real.log X := by
      have hN3 : (N : ℝ) ^ (3 : ℕ) ≤ X := by
        dsimp only [X]; exact_mod_cast Nat.le_mul_of_pos_left (N ^ 3) (by omega : 0 < 3)
      have := Real.log_le_log (pow_pos hNpos 3) hN3
      rw [Real.log_pow] at this; push_cast at this; exact this
    have hll_le : Real.log (Real.log X) + 1 ≤ 3 * (Real.log L + 1) := by
      have h1 := Real.log_le_log hlogX_pos hlogX_le_4L
      rw [Real.log_mul (by norm_num) hLpos.ne'] at h1
      have hlog4 : Real.log 4 ≤ 2 := by
        have : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith [Real.log_two_lt_d9]
      linarith
    have hll_nn : 0 ≤ Real.log (Real.log X) + 1 := by
      linarith [Real.log_nonneg (show 1 ≤ Real.log X by linarith)]
    calc (Real.log (Real.log X) + 1) ^ 2 / (Real.log X) ^ 3
        ≤ (3 * (Real.log L + 1)) ^ 2 / (3 * L) ^ 3 :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ hll_nn hll_le 2) (by positivity)
            (pow_le_pow_left₀ (by positivity) hlogX_ge_3L 3)
      _ = (1 / 3) * ((Real.log L + 1) ^ 2 / L ^ 3) := by ring
      _ ≤ (Real.log L + 1) ^ 2 / L ^ 3 := by
          have : 0 ≤ (Real.log L + 1) ^ 2 / L ^ 3 := by positivity
          linarith
  -- ======================== PART A: `a`-side evaluation ========================
  have hSumA_eval : |SumA - idealMainTermConst Y * (N : ℝ) ^ 2 * ratio_P * roughMainH A0 M_set D X| ≤
      ((sigma0 + 1) * (2 * C_const + 5 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2 + 50 * C_H) +
        50 * C_surv / τ) * (S_A0 + 1) * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) :=
    roughMainTerm_aSide_eval hτ0 hτ1 hN16 hNpos hYz hideal_pos hideal_le
      (by dsimp only [B_tot]; positivity) hCsbd_pos hCconst_pos hCsurv_pos
      (by have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); dsimp only [C_H]; positivity)
      hL_ge100 hLpos hL_ge1 hlogL_nn hτL_ge hXpos hlogX_ge_L hlogX_le_4L hlogX_pos
      hD16 hlogD_ge_third hDlo hDhi hA0 hinv_surv hR1 hR_ge hR_le_2 hR_le_N
      hP_id_pos hP_td_pos hratio_le2 hMsub_spec hEρ_le hMtot_bd hMsub_td_L2 hHX_bd
      hsbd_η hE_const (fun a₁ a₂ b₁ b₂ ha12 haN hb12 hbN M_s hMs hMtd =>
        htile_sieve a₁ a₂ b₁ b₂ N ha12 haN hb12 hbN hN_tile hDlo hDhi M_s hMs hMtd)
  -- ======================== PART B: `b`-side evaluation ========================
  have hSumB_eval : |SumB - idealMainTermConst Y * (N : ℝ) ^ 2 * roughMainH A0 M_set D X| ≤
      ((sigma0 + 1) * (2 * C_const + 5 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2 + 50 * C_H) +
        50 * C_surv / τ) * (S_A0 + 1) * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) := by
    set IntSum : ℕ → ℝ := fun l =>
      ∑ m ∈ M_sub, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
          (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
        bIntervalWeight (intPt N R l) (intPt N R (l + 1)) N Y (m * d) * zStarModelNormWeight A0 D d
    set IntLen : ℝ := (N : ℝ) ^ 2 / (R : ℝ)
    have hIntLen_eq : ∀ l : ℕ, (intPt N R (l + 1) - intPt N R l) / (3 * (N : ℝ)) = IntLen := fun l => by
      dsimp only [intPt, IntLen]; push_cast
      field_simp [(show (R : ℝ) ≠ 0 by exact_mod_cast (show R ≠ 0 by omega)), hNpos.ne']; ring
    have hSumB_eq : SumB = ∑ l ∈ Finset.range R, IntSum l := by
      dsimp only [SumB, IntSum]
      have h1 : ∀ m ∈ M_sub, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
          bIdealWeight N Y (m * d) * zStarModelNormWeight A0 D d =
          ∑ l ∈ Finset.range R,
            ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
              (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
            bIntervalWeight (intPt N R l) (intPt N R (l + 1)) N Y (m * d) * zStarModelNormWeight A0 D d := by
        intro m hm
        have hm1 := (mem_primeProdSet_iff.mp (Finset.mem_filter.mp hm).1).1
        have hrew : ∀ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
              (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
            bIdealWeight N Y (m * d) * zStarModelNormWeight A0 D d =
            ∑ l ∈ Finset.range R,
              bIntervalWeight (intPt N R l) (intPt N R (l + 1)) N Y (m * d) * zStarModelNormWeight A0 D d := by
          intro d hd
          have ⟨hd1, hdle, _⟩ := mem_harmanSiftSet_iff.mp (Finset.mem_filter.mp hd).1
          rw [bIdealWeight_eq_sum_intervals N Y hR1 (Nat.mul_pos hm1 hd1)
            (le_trans (Nat.mul_le_mul_left m hdle) (Nat.mul_div_le _ _)), Finset.sum_mul]
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    set Idx_int := (Finset.range R).filter (fun l => V_cut ≤ intPt N R l)
    set Idx_cor := (Finset.range R).filter (fun l => ¬ V_cut ≤ intPt N R l)
    set V_cor : ℝ := min X (2 * X / L ^ 4)
    have hVcor_nn : 0 ≤ V_cor := le_min hXpos.le (by positivity)
    have hVcor_leX : V_cor ≤ 3 * (N : ℝ) ^ 3 := by
      have h1 : V_cor ≤ X := min_le_left _ _
      dsimp only [X] at h1; push_cast at h1; exact h1
    have hcor_pt_le : ∀ l ∈ Idx_cor, intPt N R (l + 1) ≤ V_cor := by
      intro l hl
      have ⟨hlR, hlt⟩ := Finset.mem_filter.mp hl
      push Not at hlt
      have hl_le : l + 1 ≤ R := Finset.mem_range.mp hlR
      have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
      refine le_min ?_ ?_
      · dsimp only [intPt, X]; push_cast
        rw [div_le_iff₀ hRpos]
        have : (l : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast hl_le
        nlinarith [pow_nonneg hNpos.le 3]
      · have hstep : intPt N R (l + 1) - intPt N R l = X / (R : ℝ) := by
          dsimp only [intPt, X]; push_cast; field_simp [hRpos.ne']; ring
        have h1 : V_cut ≤ X / L ^ 4 := div_le_div_of_nonneg_left hXpos.le (pow_pos hLpos 4)
          (pow_le_pow_left₀ hLpos.le hlogX_ge_L 4)
        have h2 : X / (R : ℝ) ≤ X / L ^ 4 := div_le_div_of_nonneg_left hXpos.le (pow_pos hLpos 4)
          (le_trans (pow_le_pow_right₀ hL_ge1 (by norm_num)) hR_ge)
        have h3 : X / L ^ 4 + X / L ^ 4 = 2 * X / L ^ 4 := by ring
        linarith
    have hcor_len : (Idx_cor.card : ℝ) * IntLen ≤ 2 * (N : ℝ) ^ 2 / L ^ 4 := by
      have hcard_le : (Idx_cor.card : ℝ) * IntLen ≤ V_cor / (3 * (N : ℝ)) := by
        by_cases hcor0 : Idx_cor = ∅
        · rw [hcor0, Finset.card_empty, Nat.cast_zero, zero_mul]; exact div_nonneg hVcor_nn (by positivity)
        have hne : Idx_cor.Nonempty := Finset.nonempty_iff_ne_empty.mpr hcor0
        set lmax := Idx_cor.max' hne
        have hlmax_mem : lmax ∈ Idx_cor := Finset.max'_mem _ hne
        have hsub : Idx_cor ⊆ Finset.range (lmax + 1) := fun l hl =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' _ _ hl))
        have hc : (Idx_cor.card : ℝ) ≤ ((lmax + 1 : ℕ) : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
        have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
        calc (Idx_cor.card : ℝ) * IntLen ≤ ((lmax + 1 : ℕ) : ℝ) * IntLen :=
              mul_le_mul_of_nonneg_right hc (by dsimp only [IntLen]; positivity)
          _ = intPt N R (lmax + 1) / (3 * (N : ℝ)) := by
              dsimp only [IntLen, intPt]; field_simp [hRpos.ne', hNpos.ne']
          _ ≤ V_cor / (3 * (N : ℝ)) := div_le_div_of_nonneg_right (hcor_pt_le lmax hlmax_mem) (by positivity)
      calc (Idx_cor.card : ℝ) * IntLen ≤ V_cor / (3 * (N : ℝ)) := hcard_le
        _ ≤ (2 * X / L ^ 4) / (3 * (N : ℝ)) := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = 2 * (N : ℝ) ^ 2 / L ^ 4 := by dsimp only [X]; push_cast; field_simp [hNpos.ne', hLpos.ne']
    -- Corner intervals sum bound via ONE call to `hint_sieve N 0 V_cor`.
    have hcorB_sum : 0 ≤ ∑ l ∈ Idx_cor, IntSum l ∧
        ∑ l ∈ Idx_cor, IntSum l ≤
          ((sigma0 + 1) * (100 * (B_tot + 1) / τ) + 3 * C_surv / τ) * S_A0 * ((N : ℝ) ^ 2 / L ^ 3) := by
      have hle_int : ∀ n : ℕ, 1 ≤ n →
          ∑ l ∈ Idx_cor, bIntervalWeight (intPt N R l) (intPt N R (l + 1)) N Y n ≤
          bIntervalWeight 0 V_cor N Y n := by
        intro n hn1
        have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
        have hmono : ∀ i j : ℕ, i ≤ j → intPt N R i ≤ intPt N R j := fun i j hij =>
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by positivity)) hRpos.le
        by_cases hex : ∃ l0 ∈ Idx_cor, intPt N R l0 < (n : ℝ) ∧ (n : ℝ) ≤ intPt N R (l0 + 1)
        · obtain ⟨l0, hl0, hlo, hhi⟩ := hex
          rw [Finset.sum_eq_single l0]
          · unfold bIntervalWeight
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
            have hn_le : (n : ℝ) ≤ V_cor := le_trans hhi (hcor_pt_le l0 hl0)
            simp [hlo, hhi, hn_pos, hn_le]
          · intro l _ hl_ne
            unfold bIntervalWeight
            split_ifs with hc
            · exfalso
              rcases lt_or_gt_of_ne hl_ne with hlt | hgt
              · have := hmono (l + 1) l0 (by omega); linarith
              · have := hmono (l0 + 1) l (by omega); linarith
            · rfl
          · intro hnot; exact absurd hl0 hnot
        · push Not at hex
          have h0 : ∑ l ∈ Idx_cor, bIntervalWeight (intPt N R l) (intPt N R (l + 1)) N Y n = 0 :=
            Finset.sum_eq_zero fun l hl => by
              unfold bIntervalWeight
              split_ifs with hc
              · exfalso; exact not_le.mpr (hex l hl hc.1) hc.2
              · rfl
          rw [h0]; exact bIntervalWeight_nonneg _ _ _ _ _
      have hsum_le_cor : ∑ l ∈ Idx_cor, IntSum l ≤
          ∑ m ∈ M_sub, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
            (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
          bIntervalWeight 0 V_cor N Y (m * d) * zStarModelNormWeight A0 D d := by
        dsimp only [IntSum]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun m hm => ?_
        have hm1 := (mem_primeProdSet_iff.mp (Finset.mem_filter.mp hm).1).1
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun d hd => ?_
        rw [← Finset.sum_mul]
        have hd1 := (mem_harmanSiftSet_iff.mp (Finset.mem_filter.mp hd).1).1
        have hd_lo : D < (d : ℝ) := (Finset.mem_filter.mp hd).2.1
        have hznn : 0 ≤ zStarModelNormWeight A0 D d := div_nonneg (convDensitySum_le_of_ge hτ0 hD16 hd_lo.le hA0).1
          (mul_pos gamma0_pos (idealSurvivalProd_pos _)).le
        exact mul_le_mul_of_nonneg_right (hle_int (m * d) (Nat.mul_pos hm1 hd1)) hznn
      have hsieve_cor := hint_sieve N 0 V_cor hN_int le_rfl hVcor_nn hVcor_leX hDlo hDhi M_sub hMsub_spec (hMsub_id_L2 M_sub le_rfl)
      have hsieve_cor' : ∑ m ∈ M_sub,
          |harmanSiftSum (3 * N ^ 3 / m) (fun d => bIntervalWeight 0 V_cor N Y (m * d)) (zStar D) -
            (coprimeLatticeDensity 1 * ((V_cor - 0) / (3 * (N : ℝ))) *
              (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * (∏ p ∈ P, (1 - idealTypeIDensity p))) *
            idealTypeIDensityMul m| ≤ (N : ℝ) ^ 2 / L ^ (100 : ℝ) :=
        le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => by dsimp only [P]; congr 1; ring)) hsieve_cor
      have hcor_abs := abstract_sifted_zStarModel_le (N := N) (S_m := M_sub)
        (w := bIntervalWeight 0 V_cor N Y) (ρ := idealTypeIDensityMul)
        (C_w := coprimeLatticeDensity 1 * ((V_cor - 0) / (3 * (N : ℝ))) *
          (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * (∏ p ∈ P, (1 - idealTypeIDensity p)))
        hτ0 hD16 hL_ge1 hlogD_ge_third hA0 rfl
        (fun n => bIntervalWeight_nonneg 0 V_cor N Y n) (by
          have h1 := coprimeLatticeDensity_one_pos.le
          have h2 : 0 ≤ ∏ p ∈ primeSet Y, (1 - typeIDensity p) :=
            Finset.prod_nonneg fun p hp => (one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2).le
          have h3 := hP_id_pos.le
          have h4 : 0 ≤ (V_cor - 0) / (3 * (N : ℝ)) := div_nonneg (by linarith) (by positivity)
          exact mul_nonneg (mul_nonneg (mul_nonneg h1 h4) h2) h3) hinv_surv hsieve_cor'
      have hcor_nn : 0 ≤ ∑ l ∈ Idx_cor, IntSum l := Finset.sum_nonneg fun l _ =>
        Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun d hd =>
          mul_nonneg (bIntervalWeight_nonneg _ _ _ _ _)
            (div_nonneg (convDensitySum_le_of_ge hτ0 hD16 (Finset.mem_filter.mp hd).2.1.le hA0).1
              (mul_pos gamma0_pos (idealSurvivalProd_pos _)).le)
      refine ⟨hcor_nn, le_trans hsum_le_cor (le_trans hcor_abs.2 ?_)⟩
      have hMeff_cor : coprimeLatticeDensity 1 * ((V_cor - 0) / (3 * (N : ℝ))) *
            (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * (∏ p ∈ P, (1 - idealTypeIDensity p)) /
            (gamma0 * idealSurvivalProd (zStar D)) =
          idealMainTermConst Y * (V_cor / (3 * (N : ℝ))) := by
        rw [sub_zero, idealSurvivalProd_split hYz, ← idealMainTermConst_eq_ratio Y]
        have hP_eq : ∏ p ∈ P, (1 - idealTypeIDensity p) = ∏ p ∈ P, idealLocalSurvival p :=
          Finset.prod_congr rfl fun p _ => by unfold idealTypeIDensity; ring
        have hP_s_ne : (∏ p ∈ P, idealLocalSurvival p) ≠ 0 := by rw [← hP_eq]; exact hP_id_pos.ne'
        rw [hP_eq]
        dsimp only [P] at hP_s_ne ⊢
        have h1 : (gamma0 * ∏ p ∈ primeSet Y, idealLocalSurvival p) ≠ 0 :=
          mul_ne_zero gamma0_pos.ne'
            (Finset.prod_pos fun p hp => idealLocalSurvival_pos (Finset.mem_filter.mp hp).2).ne'
        field_simp [h1, hP_s_ne]
      rw [hMeff_cor]
      have hV_div : V_cor / (3 * (N : ℝ)) ≤ 2 * (N : ℝ) ^ 2 / L ^ 4 := by
        calc V_cor / (3 * (N : ℝ)) ≤ (2 * X / L ^ 4) / (3 * (N : ℝ)) :=
              div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = 2 * (N : ℝ) ^ 2 / L ^ 4 := by dsimp only [X]; push_cast; field_simp [hNpos.ne', hLpos.ne']
      have hid_sum : ∑ m ∈ M_sub, idealTypeIDensityMul m ≤ B_tot + 1 := by
        have h2 : ∑ m ∈ M_sub, idealTypeIDensityMul m ≤ B_tot :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp)) hMtot_bd
        linarith
      have hL5_le : (N : ℝ) ^ 2 / L ^ 4 / L ≤ (N : ℝ) ^ 2 / L ^ 3 := by
        rw [div_div]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hLpos 3)
          (by rw [← pow_succ]; exact pow_le_pow_right₀ hL_ge1 (by norm_num))
      have hL85_le : (N : ℝ) ^ 2 / L ^ (84 : ℝ) / L ≤ (N : ℝ) ^ 2 / L ^ 3 := by
        rw [div_div]
        refine div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hLpos 3) ?_
        calc L ^ (3 : ℕ) = L ^ (3 : ℝ) := (Real.rpow_natCast L 3).symm
          _ ≤ L ^ ((84 : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
          _ = L ^ (84 : ℝ) * L := by rw [Real.rpow_add hLpos, Real.rpow_one]
      have hterm1 : (3 * S_A0 / (2 * τ * L)) * (idealMainTermConst Y * (V_cor / (3 * (N : ℝ))) * ∑ m ∈ M_sub, idealTypeIDensityMul m) ≤
          (sigma0 + 1) * (100 * (B_tot + 1) / τ) * S_A0 * ((N : ℝ) ^ 2 / L ^ 3) := by
        have hsig_pos : 0 < sigma0 := sigma0_pos
        calc (3 * S_A0 / (2 * τ * L)) * (idealMainTermConst Y * (V_cor / (3 * (N : ℝ))) * ∑ m ∈ M_sub, idealTypeIDensityMul m)
            ≤ (3 * S_A0 / (2 * τ * L)) * ((sigma0 + 1) * (2 * (N : ℝ) ^ 2 / L ^ 4) * (B_tot + 1)) := by
              have hnn_sum : 0 ≤ ∑ m ∈ M_sub, idealTypeIDensityMul m := Finset.sum_nonneg fun _ _ =>
                Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp)
              gcongr
          _ = (sigma0 + 1) * (3 * (B_tot + 1) / τ) * S_A0 * ((N : ℝ) ^ 2 / L ^ 4 / L) := by ring
          _ ≤ (sigma0 + 1) * (100 * (B_tot + 1) / τ) * S_A0 * ((N : ℝ) ^ 2 / L ^ 3) := by
              have h3 : (sigma0 + 1) * (3 * (B_tot + 1) / τ) * S_A0 ≤ (sigma0 + 1) * (100 * (B_tot + 1) / τ) * S_A0 := by
                have hnn : 0 ≤ (sigma0 + 1) * ((B_tot + 1) / τ) * S_A0 := by have := sigma0_pos; dsimp only [B_tot]; positivity
                linarith [show (sigma0 + 1) * (3 * (B_tot + 1) / τ) * S_A0 = 3 * ((sigma0 + 1) * ((B_tot + 1) / τ) * S_A0) by ring,
                  show (sigma0 + 1) * (100 * (B_tot + 1) / τ) * S_A0 = 100 * ((sigma0 + 1) * ((B_tot + 1) / τ) * S_A0) by ring]
              exact mul_le_mul h3 hL5_le (by positivity) (by have := sigma0_pos; dsimp only [B_tot]; positivity)
      have hterm2 : (3 * S_A0 / (2 * τ * L)) * (C_surv * ((N : ℝ) ^ 2 / L ^ (84 : ℝ))) ≤
          (3 * C_surv / τ) * S_A0 * ((N : ℝ) ^ 2 / L ^ 3) := by
        calc (3 * S_A0 / (2 * τ * L)) * (C_surv * ((N : ℝ) ^ 2 / L ^ (84 : ℝ)))
            = (3 * C_surv / (2 * τ)) * S_A0 * ((N : ℝ) ^ 2 / L ^ (84 : ℝ) / L) := by ring
          _ ≤ (3 * C_surv / τ) * S_A0 * ((N : ℝ) ^ 2 / L ^ 3) := by
              have hle : 3 * C_surv / (2 * τ) * S_A0 ≤ 3 * C_surv / τ * S_A0 := by
                have hnn : 0 ≤ C_surv / τ * S_A0 := by positivity
                linarith [show 3 * C_surv / (2 * τ) * S_A0 = (3 / 2) * (C_surv / τ * S_A0) by ring,
                  show 3 * C_surv / τ * S_A0 = 3 * (C_surv / τ * S_A0) by ring]
              exact mul_le_mul hle hL85_le (by positivity) (by positivity)
      linarith [show ((sigma0 + 1) * (100 * (B_tot + 1) / τ) + 3 * C_surv / τ) * S_A0 * ((N : ℝ) ^ 2 / L ^ 3) =
        (sigma0 + 1) * (100 * (B_tot + 1) / τ) * S_A0 * ((N : ℝ) ^ 2 / L ^ 3) +
        (3 * C_surv / τ) * S_A0 * ((N : ℝ) ^ 2 / L ^ 3) by ring]
    -- Interior intervals: apply `abstract_window_zStarModel_approx` + `hE_const` to each `l ∈ Idx_int`.
    have hint_int_bd : ∀ l ∈ Idx_int,
        |IntSum l - idealMainTermConst Y * IntLen * roughMainH A0 M_set D X| ≤
          idealMainTermConst Y * IntLen *
            (C_const * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) +
             (3 * S_A0 / (2 * τ * L)) *
               ((3 * η_win / (τ * L)) * (B_tot + 0) + 3 * (C_sbd * (2001 / L ^ 20)) + 2 * 0)) +
          (9 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ)) := by
      intro l hl
      have ⟨hlR, hvlo_ge⟩ := Finset.mem_filter.mp hl
      have hl_le : l + 1 ≤ R := Finset.mem_range.mp hlR
      have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
      set V₁ := intPt N R l; set V₂ := intPt N R (l + 1)
      have hV1_pos : 0 < V₁ := lt_of_lt_of_le (by positivity) hvlo_ge
      have hV12 : V₁ ≤ V₂ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ l) (by positivity)) hRpos.le
      have hV2_X : V₂ ≤ X := by
        dsimp only [V₂, intPt, X]; push_cast
        rw [div_le_iff₀ hRpos]
        have : (l : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast hl_le
        nlinarith [pow_nonneg hNpos.le 3]
      have hV2_3N3 : V₂ ≤ 3 * (N : ℝ) ^ 3 := by dsimp only [X] at hV2_X; push_cast at hV2_X; exact hV2_X
      have hV2_le : V₂ ≤ (1 + η_win) * V₁ := by
        have hstep : V₂ - V₁ = X / (R : ℝ) := by
          dsimp only [V₁, V₂, intPt, X]; push_cast; field_simp [hRpos.ne']; ring
        have hX_le_v : X ≤ 256 * L ^ 4 * V₁ := by
          have h1 : (Real.log X) ^ 4 ≤ 256 * L ^ 4 := by
            calc (Real.log X) ^ 4 ≤ (4 * L) ^ 4 := pow_le_pow_left₀ hlogX_pos.le hlogX_le_4L 4
              _ = 256 * L ^ 4 := by ring
          have h2 : X / (256 * L ^ 4) ≤ V_cut :=
            div_le_div_of_nonneg_left hXpos.le (by positivity) h1
          have h3 := (div_le_iff₀ (show 0 < 256 * L ^ 4 by positivity)).mp (le_trans h2 hvlo_ge)
          linarith
        have hmul : X / (R : ℝ) ≤ η_win * V₁ := by
          dsimp only [η_win]
          calc X / (R : ℝ) ≤ X / L ^ 24 := div_le_div_of_nonneg_left hXpos.le (pow_pos hLpos 24) hR_ge
            _ ≤ (256 * L ^ 4 * V₁) / L ^ 24 := div_le_div_of_nonneg_right hX_le_v (pow_nonneg hLpos.le 24)
            _ = (256 / L ^ 20) * V₁ := by field_simp [hLpos.ne']
            _ ≤ (2000 / L ^ 20) * V₁ :=
                mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by positivity)) hV1_pos.le
        linarith
      have hwin := abstract_window_zStarModel_approx (N := N) (r := r) (U_lo := U_lo) (P_hi := P_hi)
        (w := bIntervalWeight V₁ V₂ N Y) (ρ := idealTypeIDensityMul)
        (C_w := coprimeLatticeDensity 1 * ((V₂ - V₁) / (3 * (N : ℝ))) *
          (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * (∏ p ∈ P, (1 - idealTypeIDensity p)))
        (B_tot := B_tot) (E_bd := C_sbd * (2001 / L ^ 20)) (E_ρ := 0)
        hτ0 hD16 hL_ge1 hlogD_ge_third (by linarith) hA0 rfl
        hV1_pos hV12 hη_pos.le hη_le12 hV2_le hV2_X
        (fun n => bIntervalWeight_nonneg _ _ _ _ _)
        (fun n hne => by
          unfold bIntervalWeight at hne
          split_ifs at hne with hc
          · exact hc
          · exact absurd rfl hne)
        (by
          have h1 := coprimeLatticeDensity_one_pos.le
          have h2 : 0 ≤ ∏ p ∈ primeSet Y, (1 - typeIDensity p) :=
            Finset.prod_nonneg fun p hp => (one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2).le
          have h3 := hP_id_pos.le
          have h4 : 0 ≤ (V₂ - V₁) / (3 * (N : ℝ)) := div_nonneg (by linarith) (by positivity)
          exact mul_nonneg (mul_nonneg (mul_nonneg h1 h4) h2) h3)
        (fun m => Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp))
        hCsurv_pos.le hinv_surv
        (fun S_m hSm => by
          have hs := hint_sieve N V₁ V₂ hN_int hV1_pos.le hV12 hV2_3N3 hDlo hDhi S_m
            (fun m hm => hMsub_spec m (hSm hm)) (hMsub_id_L2 S_m hSm)
          refine le_trans (le_of_eq ?_) hs
          refine Finset.sum_congr rfl fun m _ => by dsimp only [P]; congr 1; ring)
        (by simp) hMtot_bd hsbd_η
      have hMeff_eq : coprimeLatticeDensity 1 * ((V₂ - V₁) / (3 * (N : ℝ))) *
            (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * (∏ p ∈ P, (1 - idealTypeIDensity p)) /
            (gamma0 * idealSurvivalProd (zStar D)) =
          idealMainTermConst Y * IntLen := by
        rw [hIntLen_eq l, idealSurvivalProd_split hYz, ← idealMainTermConst_eq_ratio Y]
        have hP_eq : ∏ p ∈ P, (1 - idealTypeIDensity p) = ∏ p ∈ P, idealLocalSurvival p :=
          Finset.prod_congr rfl fun p _ => by unfold idealTypeIDensity; ring
        have hP_s_ne : (∏ p ∈ P, idealLocalSurvival p) ≠ 0 := by rw [← hP_eq]; exact hP_id_pos.ne'
        rw [hP_eq]
        dsimp only [P] at hP_s_ne ⊢
        have h1 : (gamma0 * ∏ p ∈ primeSet Y, idealLocalSurvival p) ≠ 0 :=
          mul_ne_zero gamma0_pos.ne'
            (Finset.prod_pos fun p hp => idealLocalSurvival_pos (Finset.mem_filter.mp hp).2).ne'
        field_simp [h1, hP_s_ne]
      rw [hMeff_eq] at hwin
      have hcon := hE_const V₁ hvlo_ge (le_trans hV12 hV2_X)
      have hsplit_t : IntSum l - idealMainTermConst Y * IntLen * roughMainH A0 M_set D X =
          (IntSum l - idealMainTermConst Y * IntLen * roughMainH A0 M_set D V₁) +
          (idealMainTermConst Y * IntLen) * (roughMainH A0 M_set D V₁ - roughMainH A0 M_set D X) := by ring
      rw [hsplit_t]
      have htri := abs_add_le
        (IntSum l - idealMainTermConst Y * IntLen * roughMainH A0 M_set D V₁)
        ((idealMainTermConst Y * IntLen) * (roughMainH A0 M_set D V₁ - roughMainH A0 M_set D X))
      have hcoef_nn : 0 ≤ idealMainTermConst Y * IntLen := by dsimp only [IntLen]; positivity
      rw [abs_mul, abs_of_nonneg hcoef_nn] at htri
      have h2 := mul_le_mul_of_nonneg_left hcon hcoef_nn
      dsimp only [IntSum, V₁, V₂] at hwin ⊢
      linarith
    -- Assemble all intervals (interior + corner + length correction).
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
    have hlen_tot : (Idx_int.card : ℝ) * IntLen + (Idx_cor.card : ℝ) * IntLen = (N : ℝ) ^ 2 := by
      have hc : Idx_int.card + Idx_cor.card = R := by
        have := Finset.sum_filter_add_sum_filter_not (Finset.range R) (fun l => V_cut ≤ intPt N R l) (fun _ => (1 : ℕ))
        simpa [Idx_int, Idx_cor] using this
      calc (Idx_int.card : ℝ) * IntLen + (Idx_cor.card : ℝ) * IntLen
          = ((Idx_int.card + Idx_cor.card : ℕ) : ℝ) * IntLen := by push_cast; ring
        _ = (R : ℝ) * ((N : ℝ) ^ 2 / (R : ℝ)) := by rw [hc]
        _ = (N : ℝ) ^ 2 := mul_div_cancel₀ _ hRpos.ne'
    have hlen_int_le : (Idx_int.card : ℝ) * IntLen ≤ (N : ℝ) ^ 2 := by
      have : 0 ≤ (Idx_cor.card : ℝ) * IntLen := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sq_nonneg _) hRpos.le)
      linarith
    have hSumB_split : SumB - idealMainTermConst Y * (N : ℝ) ^ 2 * roughMainH A0 M_set D X =
        (∑ l ∈ Idx_int, (IntSum l - idealMainTermConst Y * IntLen * roughMainH A0 M_set D X)) +
        (∑ l ∈ Idx_cor, IntSum l) -
        (idealMainTermConst Y * ((Idx_cor.card : ℝ) * IntLen) * roughMainH A0 M_set D X) := by
      rw [hSumB_eq, ← Finset.sum_filter_add_sum_filter_not (Finset.range R) (fun l => V_cut ≤ intPt N R l) IntSum,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hlen' : ((Idx_int.card : ℝ) * IntLen) + ((Idx_cor.card : ℝ) * IntLen) = (N : ℝ) ^ 2 := hlen_tot
      dsimp only [Idx_int, Idx_cor] at hlen' ⊢
      have hfactor : idealMainTermConst Y * (N : ℝ) ^ 2 * roughMainH A0 M_set D X -
          ((Finset.filter (fun l => V_cut ≤ intPt N R l) (Finset.range R)).card : ℝ) *
            (idealMainTermConst Y * IntLen * roughMainH A0 M_set D X) =
          idealMainTermConst Y * (((Finset.filter (fun l => ¬ V_cut ≤ intPt N R l) (Finset.range R)).card : ℝ) * IntLen) *
            roughMainH A0 M_set D X := by
        rw [← hlen']; ring
      linarith
    rw [hSumB_split]
    have ht1 := abs_sub
      ((∑ l ∈ Idx_int, (IntSum l - idealMainTermConst Y * IntLen * roughMainH A0 M_set D X)) +
        (∑ l ∈ Idx_cor, IntSum l))
      (idealMainTermConst Y * ((Idx_cor.card : ℝ) * IntLen) * roughMainH A0 M_set D X)
    have ht2 := abs_add_le
      (∑ l ∈ Idx_int, (IntSum l - idealMainTermConst Y * IntLen * roughMainH A0 M_set D X))
      (∑ l ∈ Idx_cor, IntSum l)
    rw [abs_of_nonneg hcorB_sum.1] at ht2
    have hlogL1_ge1 : 1 ≤ (Real.log L + 1) ^ 2 := one_le_pow₀ (by linarith)
    have hL3_le : (N : ℝ) ^ 2 / L ^ 3 ≤ (N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3 := by
      have h1 : (N : ℝ) ^ 2 * 1 ≤ (N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 :=
        mul_le_mul_of_nonneg_left hlogL1_ge1 (sq_nonneg _)
      rw [mul_one] at h1; exact div_le_div_of_nonneg_right h1 (by positivity)
    have hPB1 : |∑ l ∈ Idx_int, (IntSum l - idealMainTermConst Y * IntLen * roughMainH A0 M_set D X)| ≤
        ((sigma0 + 1) * (2 * C_const + 4 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) + 40 * C_surv / τ) *
          S_A0 * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) := by
      set E_per_len : ℝ := C_const * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) +
        (3 * S_A0 / (2 * τ * L)) * ((3 * η_win / (τ * L)) * (B_tot + 0) + 3 * (C_sbd * (2001 / L ^ 20)) + 2 * 0)
      have hcard_int : (Idx_int.card : ℝ) ≤ 2 * L ^ 24 := by
        have h1 : Idx_int.card ≤ R := le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
        exact le_trans (by exact_mod_cast h1) hR_le_2
      have hrem_int : (Idx_int.card : ℝ) * ((9 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ))) ≤
          (40 * C_surv / τ) * S_A0 * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) := by
        have hL24_85 : L ^ 24 * ((N : ℝ) ^ 2 / L ^ (85 : ℝ)) ≤ (N : ℝ) ^ 2 / L ^ 3 := by
          have h24 : L ^ (24 : ℕ) = L ^ (24 : ℝ) := (Real.rpow_natCast L 24).symm
          have h85 : L ^ (85 : ℝ) = L ^ (24 : ℝ) * L ^ (61 : ℝ) := by
            rw [← Real.rpow_add hLpos]; congr 1; norm_num
          rw [h24, h85]
          have hrew : L ^ (24 : ℝ) * ((N : ℝ) ^ 2 / (L ^ (24 : ℝ) * L ^ (61 : ℝ))) = (N : ℝ) ^ 2 / L ^ (61 : ℝ) := by
            have h24ne : L ^ (24 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLpos 24).ne'
            rw [mul_div_assoc', mul_div_mul_left _ _ h24ne]
          rw [hrew]
          refine div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hLpos 3) ?_
          rw [← Real.rpow_natCast L 3]
          exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by norm_num)
        calc (Idx_int.card : ℝ) * ((9 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ)))
            ≤ (2 * L ^ 24) * ((9 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ))) :=
              mul_le_mul_of_nonneg_right hcard_int (by positivity)
          _ = (9 * C_surv / τ) * S_A0 * (L ^ 24 * ((N : ℝ) ^ 2 / L ^ (85 : ℝ))) := by ring
          _ ≤ (40 * C_surv / τ) * S_A0 * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) := by
              have h9 : (9 * C_surv / τ) * S_A0 ≤ (40 * C_surv / τ) * S_A0 := by
                have hnn : 0 ≤ C_surv / τ * S_A0 := by positivity
                linarith [show (9 * C_surv / τ) * S_A0 = 9 * (C_surv / τ * S_A0) by ring,
                  show (40 * C_surv / τ) * S_A0 = 40 * (C_surv / τ * S_A0) by ring]
              exact mul_le_mul h9 (le_trans hL24_85 hL3_le) (by positivity) (by positivity)
      have hEpl_le : E_per_len ≤
          (C_const + 2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) := by
        have hL20_le2 : 1 / L ^ 20 ≤ 1 / L ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hLpos) (pow_le_pow_right₀ hL_ge1 (by norm_num))
        have hbr : (3 * η_win / (τ * L)) * (B_tot + 0) + 3 * (C_sbd * (2001 / L ^ 20)) + 2 * 0 ≤
            (10 ^ 4 * (B_tot + C_sbd + 1) / τ) * (1 / L ^ 2) := by
          have ha : (3 * η_win / (τ * L)) * B_tot ≤ (6000 * (B_tot + 1) / τ) * (1 / L ^ 2) := by
            have h1 : 3 * η_win / (τ * L) = (6000 / τ) * (1 / L ^ 21) := by dsimp only [η_win]; ring
            have h2 : 1 / L ^ 21 ≤ 1 / L ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hLpos) (pow_le_pow_right₀ hL_ge1 (by norm_num))
            have hbt_nn : 0 ≤ B_tot := by dsimp only [B_tot]; positivity
            rw [h1]
            calc (6000 / τ) * (1 / L ^ 21) * B_tot
                ≤ (6000 / τ) * (1 / L ^ 2) * (B_tot + 1) := by gcongr; linarith
              _ = (6000 * (B_tot + 1) / τ) * (1 / L ^ 2) := by ring
          have hb : 3 * (C_sbd * (2001 / L ^ 20)) ≤ (6003 * C_sbd / τ) * (1 / L ^ 2) := by
            have h1τ : (1 : ℝ) ≤ 1 / τ := by rw [le_div_iff₀ hτ0]; linarith
            calc 3 * (C_sbd * (2001 / L ^ 20)) = (6003 * C_sbd) * (1 / L ^ 20) := by ring
              _ ≤ ((6003 * C_sbd) * (1 / τ)) * (1 / L ^ 2) := by
                  have h1 : 6003 * C_sbd ≤ (6003 * C_sbd) * (1 / τ) := by
                    calc 6003 * C_sbd = (6003 * C_sbd) * 1 := (mul_one _).symm
                      _ ≤ (6003 * C_sbd) * (1 / τ) := mul_le_mul_of_nonneg_left h1τ (by positivity)
                  exact mul_le_mul h1 hL20_le2 (by positivity) (by positivity)
              _ = (6003 * C_sbd / τ) * (1 / L ^ 2) := by ring
          have hc : 6000 * (B_tot + 1) / τ + 6003 * C_sbd / τ ≤ 10 ^ 4 * (B_tot + C_sbd + 1) / τ := by
            have hnn1 : 0 ≤ (B_tot + 1) / τ := by dsimp only [B_tot]; positivity
            have hnn2 : 0 ≤ C_sbd / τ := by positivity
            linarith [show 6000 * (B_tot + 1) / τ = 6000 * ((B_tot + 1) / τ) by ring,
              show 6003 * C_sbd / τ = 6003 * (C_sbd / τ) by ring,
              show 10 ^ 4 * (B_tot + C_sbd + 1) / τ = 10 ^ 4 * ((B_tot + 1) / τ) + 10 ^ 4 * (C_sbd / τ) by ring]
          have hmul := mul_le_mul_of_nonneg_right hc (show 0 ≤ 1 / L ^ 2 by positivity)
          linarith
        have hpart2 : (3 * S_A0 / (2 * τ * L)) *
              ((3 * η_win / (τ * L)) * (B_tot + 0) + 3 * (C_sbd * (2001 / L ^ 20)) + 2 * 0) ≤
            (2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) := by
          calc (3 * S_A0 / (2 * τ * L)) * ((3 * η_win / (τ * L)) * (B_tot + 0) + 3 * (C_sbd * (2001 / L ^ 20)) + 2 * 0)
              ≤ (3 * S_A0 / (2 * τ * L)) * ((10 ^ 4 * (B_tot + C_sbd + 1) / τ) * (1 / L ^ 2)) :=
                mul_le_mul_of_nonneg_left hbr (by positivity)
            _ = (3 / 2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) * S_A0 * (1 / L ^ 3) := by ring
            _ ≤ (2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) := by
                have h32 : (3 / 2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) * S_A0 ≤
                    (2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) * S_A0 := by
                  have hnn : 0 ≤ 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2 * S_A0 := by dsimp only [B_tot]; positivity
                  linarith [show (3 / 2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) * S_A0 = (3 / 2) * (10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2 * S_A0) by ring,
                    show (2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) * S_A0 = 2 * (10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2 * S_A0) by ring]
                exact mul_le_mul h32 (div_le_div_of_nonneg_right hlogL1_ge1 (by positivity)) (by positivity)
                  (by dsimp only [B_tot]; positivity)
        dsimp only [E_per_len]
        linarith [show (C_const + 2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) =
          C_const * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) +
          (2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) * S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3) by ring]
      calc |∑ l ∈ Idx_int, (IntSum l - idealMainTermConst Y * IntLen * roughMainH A0 M_set D X)|
          ≤ ∑ l ∈ Idx_int, |IntSum l - idealMainTermConst Y * IntLen * roughMainH A0 M_set D X| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l ∈ Idx_int, (idealMainTermConst Y * IntLen * E_per_len +
              (9 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ))) := Finset.sum_le_sum hint_int_bd
        _ = idealMainTermConst Y * ((Idx_int.card : ℝ) * IntLen) * E_per_len +
              (Idx_int.card : ℝ) * ((9 * C_surv * S_A0 / (2 * τ)) * ((N : ℝ) ^ 2 / L ^ (85 : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (sigma0 + 1) * (N : ℝ) ^ 2 * ((C_const + 2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) *
              S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3)) +
            (40 * C_surv / τ) * S_A0 * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) := by
            have hA_len : idealMainTermConst Y * ((Idx_int.card : ℝ) * IntLen) ≤ (sigma0 + 1) * (N : ℝ) ^ 2 :=
              mul_le_mul hideal_le hlen_int_le (by dsimp only [IntLen]; positivity) (by have := sigma0_pos; linarith)
            have hEpl_nn : 0 ≤ E_per_len := by dsimp only [E_per_len, B_tot]; positivity
            have h1 := mul_le_mul hA_len hEpl_le hEpl_nn (by have := sigma0_pos; positivity)
            linarith
        _ ≤ ((sigma0 + 1) * (2 * C_const + 4 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) + 40 * C_surv / τ) *
              S_A0 * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) := by
            have hnn : 0 ≤ (sigma0 + 1) * (C_const + 2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) * S_A0 *
                ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) := by
              have := sigma0_pos; dsimp only [B_tot]; positivity
            linarith [show (sigma0 + 1) * (N : ℝ) ^ 2 * ((C_const + 2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) *
                S_A0 * ((Real.log L + 1) ^ 2 / L ^ 3)) =
                (sigma0 + 1) * (C_const + 2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) * S_A0 *
                ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) by ring,
              show ((sigma0 + 1) * (2 * C_const + 4 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) + 40 * C_surv / τ) *
                S_A0 * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) =
                2 * ((sigma0 + 1) * (C_const + 2 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) * S_A0 *
                ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3)) +
                (40 * C_surv / τ) * S_A0 * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) by ring]
    have hPB3 : |idealMainTermConst Y * ((Idx_cor.card : ℝ) * IntLen) * roughMainH A0 M_set D X| ≤
        (sigma0 + 1) * (50 * C_H) * S_A0 * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) := by
      have hIntCor_nn : 0 ≤ (Idx_cor.card : ℝ) * IntLen :=
        mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sq_nonneg _) hRpos.le)
      have hnn : 0 ≤ idealMainTermConst Y * ((Idx_cor.card : ℝ) * IntLen) * roughMainH A0 M_set D X :=
        mul_nonneg (mul_nonneg hideal_pos.le hIntCor_nn) hHX_bd.1
      rw [abs_of_nonneg hnn]
      have hL6 : (N : ℝ) ^ 2 / L ^ 4 / L ^ 2 ≤ (N : ℝ) ^ 2 / L ^ 3 := by
        rw [div_div]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hLpos 3)
          (by rw [← pow_add]; exact pow_le_pow_right₀ hL_ge1 (by norm_num))
      have hsig_pos : 0 < sigma0 := sigma0_pos
      have hCH_nn : 0 ≤ C_H := by
        have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        dsimp only [C_H]; positivity
      calc idealMainTermConst Y * ((Idx_cor.card : ℝ) * IntLen) * roughMainH A0 M_set D X
          ≤ (sigma0 + 1) * (2 * (N : ℝ) ^ 2 / L ^ 4) * (C_H * S_A0 / L ^ 2) := by
            have h1 := mul_le_mul hideal_le hcor_len hIntCor_nn (by linarith)
            exact mul_le_mul h1 hHX_bd.2 hHX_bd.1 (mul_nonneg (by linarith) (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hLpos.le 4)))
        _ = (sigma0 + 1) * (2 * C_H) * S_A0 * ((N : ℝ) ^ 2 / L ^ 4 / L ^ 2) := by ring
        _ ≤ (sigma0 + 1) * (50 * C_H) * S_A0 * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) := by
            have h2 : (sigma0 + 1) * (2 * C_H) * S_A0 ≤ (sigma0 + 1) * (50 * C_H) * S_A0 := by
              have hnn' : 0 ≤ (sigma0 + 1) * C_H * S_A0 := mul_nonneg (mul_nonneg (by linarith) hCH_nn) hSA0_nn
              linarith [show (sigma0 + 1) * (2 * C_H) * S_A0 = 2 * ((sigma0 + 1) * C_H * S_A0) by ring,
                show (sigma0 + 1) * (50 * C_H) * S_A0 = 50 * ((sigma0 + 1) * C_H * S_A0) by ring]
            exact mul_le_mul h2 (le_trans hL6 hL3_le)
              (div_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg hLpos.le 4)) (sq_nonneg _))
              (mul_nonneg (mul_nonneg (by linarith) (mul_nonneg (by norm_num) hCH_nn)) hSA0_nn)
    have hcorB_le_all : ∑ l ∈ Idx_cor, IntSum l ≤
        ((sigma0 + 1) * (100 * (B_tot + 1) / τ ^ 2) + 3 * C_surv / τ) * S_A0 * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3) := by
      have h1τ : 1 / τ ≤ 1 / τ ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hτ0)
        (by rw [sq]; exact mul_le_of_le_one_right hτ0.le (by linarith))
      have h1 : (sigma0 + 1) * (100 * (B_tot + 1) / τ) + 3 * C_surv / τ ≤
          (sigma0 + 1) * (100 * (B_tot + 1) / τ ^ 2) + 3 * C_surv / τ := by
        have hnn : 0 ≤ (sigma0 + 1) * (100 * (B_tot + 1)) := by have := sigma0_pos; dsimp only [B_tot]; positivity
        have hmul := mul_le_mul_of_nonneg_left h1τ hnn
        linarith [show (sigma0 + 1) * (100 * (B_tot + 1) / τ) = (sigma0 + 1) * (100 * (B_tot + 1)) * (1 / τ) by ring,
          show (sigma0 + 1) * (100 * (B_tot + 1) / τ ^ 2) = (sigma0 + 1) * (100 * (B_tot + 1)) * (1 / τ ^ 2) by ring]
      exact le_trans hcorB_sum.2 (mul_le_mul (mul_le_mul_of_nonneg_right h1 hSA0_nn) hL3_le (by positivity)
        (by have := sigma0_pos; dsimp only [B_tot]; positivity))
    have hSA0_le : S_A0 ≤ S_A0 + 1 := by linarith
    have hcomb_S : ((sigma0 + 1) * (2 * C_const + 4 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) + 40 * C_surv / τ) * S_A0 +
        ((sigma0 + 1) * (100 * (B_tot + 1) / τ ^ 2) + 3 * C_surv / τ) * S_A0 +
        (sigma0 + 1) * (50 * C_H) * S_A0 ≤
        ((sigma0 + 1) * (2 * C_const + 5 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2 + 50 * C_H) + 50 * C_surv / τ) * (S_A0 + 1) := by
      have h1 : (sigma0 + 1) * (2 * C_const + 4 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) + 40 * C_surv / τ +
          ((sigma0 + 1) * (100 * (B_tot + 1) / τ ^ 2) + 3 * C_surv / τ) + (sigma0 + 1) * (50 * C_H) ≤
          (sigma0 + 1) * (2 * C_const + 5 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2 + 50 * C_H) + 50 * C_surv / τ := by
        have hnn1 : 0 ≤ (sigma0 + 1) * ((B_tot + 1) / τ ^ 2) := by have := sigma0_pos; dsimp only [B_tot]; positivity
        have hnn2 : 0 ≤ (sigma0 + 1) * (C_sbd / τ ^ 2) := by have := sigma0_pos; positivity
        have hnn3 : 0 ≤ C_surv / τ := by positivity
        have hdiff : ((sigma0 + 1) * (2 * C_const + 5 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2 + 50 * C_H) + 50 * C_surv / τ) -
            ((sigma0 + 1) * (2 * C_const + 4 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2) + 40 * C_surv / τ +
              ((sigma0 + 1) * (100 * (B_tot + 1) / τ ^ 2) + 3 * C_surv / τ) + (sigma0 + 1) * (50 * C_H)) =
            9900 * ((sigma0 + 1) * ((B_tot + 1) / τ ^ 2)) + 10000 * ((sigma0 + 1) * (C_sbd / τ ^ 2)) + 7 * (C_surv / τ) := by ring
        linarith
      have h2 := mul_le_mul h1 hSA0_le hSA0_nn (by
        have := sigma0_pos; have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        dsimp only [B_tot, C_H]; positivity)
      linarith
    have hmul_S := mul_le_mul_of_nonneg_right hcomb_S (show 0 ≤ (N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3 by positivity)
    linarith
  -- ======================== PART C: Final Triangle Inequality ========================
  have hmain_diff : |idealMainTermConst Y * (N : ℝ) ^ 2 * ratio_P * roughMainH A0 M_set D X -
        idealMainTermConst Y * (N : ℝ) ^ 2 * roughMainH A0 M_set D X| ≤
      C_Y * (1 / (Y : ℝ)) * S_A0 * ((N : ℝ) ^ 2 / L ^ 2) := by
    have hfac : idealMainTermConst Y * (N : ℝ) ^ 2 * ratio_P * roughMainH A0 M_set D X -
          idealMainTermConst Y * (N : ℝ) ^ 2 * roughMainH A0 M_set D X =
        (idealMainTermConst Y * (N : ℝ) ^ 2 * roughMainH A0 M_set D X) * (ratio_P - 1) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg hideal_pos.le (sq_nonneg _)) hHX_bd.1)]
    calc idealMainTermConst Y * (N : ℝ) ^ 2 * roughMainH A0 M_set D X * |ratio_P - 1|
        ≤ ((sigma0 + 1) * (N : ℝ) ^ 2 * (C_H * S_A0 / L ^ 2)) * (24 / (Y : ℝ)) := by
          have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hideal_le (sq_nonneg (N : ℝ))) hHX_bd.2 hHX_bd.1
            (by have := sigma0_pos; positivity)
          exact mul_le_mul h1 hratio_diff (abs_nonneg _) (by have := sigma0_pos; have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); dsimp only [C_H]; positivity)
      _ = C_Y * (1 / (Y : ℝ)) * S_A0 * ((N : ℝ) ^ 2 / L ^ 2) := by dsimp only [C_Y]; ring
  have hsplit_final : SumA - SumB =
      (SumA - idealMainTermConst Y * (N : ℝ) ^ 2 * ratio_P * roughMainH A0 M_set D X) -
      (SumB - idealMainTermConst Y * (N : ℝ) ^ 2 * roughMainH A0 M_set D X) +
      (idealMainTermConst Y * (N : ℝ) ^ 2 * ratio_P * roughMainH A0 M_set D X -
       idealMainTermConst Y * (N : ℝ) ^ 2 * roughMainH A0 M_set D X) := by ring
  change |SumA - SumB| ≤ _
  rw [hsplit_final]
  have ht1 := abs_add_le
    ((SumA - idealMainTermConst Y * (N : ℝ) ^ 2 * ratio_P * roughMainH A0 M_set D X) -
     (SumB - idealMainTermConst Y * (N : ℝ) ^ 2 * roughMainH A0 M_set D X))
    (idealMainTermConst Y * (N : ℝ) ^ 2 * ratio_P * roughMainH A0 M_set D X -
     idealMainTermConst Y * (N : ℝ) ^ 2 * roughMainH A0 M_set D X)
  have ht2 := abs_sub
    (SumA - idealMainTermConst Y * (N : ℝ) ^ 2 * ratio_P * roughMainH A0 M_set D X)
    (SumB - idealMainTermConst Y * (N : ℝ) ^ 2 * roughMainH A0 M_set D X)
  have hCN_ge : 2 * ((sigma0 + 1) * (2 * C_const + 5 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2 + 50 * C_H) +
      50 * C_surv / τ) ≤ C_N := by
    dsimp only [C_N]
    have h2 : 2 * ((sigma0 + 1) * (2 * C_const + 5 * 10 ^ 4 * (B_tot + C_sbd + 1) / τ ^ 2 + 50 * C_H) +
        50 * C_surv / τ) =
        (sigma0 + 1) * (4 * C_const + 10 ^ 5 * (B_tot + C_sbd + 1) / τ ^ 2 + 100 * C_H) +
        100 * C_surv / τ := by ring
    linarith
  have hCN_mul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCN_ge (show 0 ≤ S_A0 + 1 by linarith))
    (show 0 ≤ (N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3 by positivity)
  linarith

end

end HeathBrown2001
