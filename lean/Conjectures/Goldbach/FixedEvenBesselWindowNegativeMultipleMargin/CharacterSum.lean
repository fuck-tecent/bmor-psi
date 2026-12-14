import Mathlib
import Conjectures.Goldbach.FixedEvenBesselWindowNegativeMultipleMargin.CharacterBounds

/-!
# Character-Sum Dominance on Short × Long Windows under GRH (`CharacterSum`)

Combines `CharacterBounds` (smoothed explicit formula, character orthogonality, short-side
Parseval, and Chebyshev bounds) to prove `character_sum_lower_bound`.
-/

noncomputable section

namespace FixedEvenBesselMargin

open Filter Topology Real Complex ArithmeticFunction
open scoped BigOperators

private lemma exp_two_mul_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4) :
    Real.exp (2 * t) ≤ 1 + 4 * t := by
  have h1 : 1 - 2 * t ≤ (Real.exp (2 * t))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(2 * t))]
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * t)).le
  rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
  have hpos : 0 < 1 - 2 * t := by linarith
  have h2 : Real.exp (2 * t) * (1 - 2 * t) ≤ (1 + 4 * t) * (1 - 2 * t) := by
    have : 1 ≤ (1 + 4 * t) * (1 - 2 * t) := by nlinarith
    linarith
  exact le_of_mul_le_mul_right h2 hpos

private lemma tendsto_log_sq_div_sqrt :
    Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 2 / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  have hsq := (h0.pow 2).comp tendsto_natCast_atTop_atTop
  rw [zero_pow two_ne_zero] at hsq
  refine hsq.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  dsimp only [Function.comp_apply]
  rw [div_pow]
  congr 1
  rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)) 2,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ N),
    show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]

private lemma tendsto_log_pow4_div_rpow_qtr :
    Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 4 / (N : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 16 : ℝ)) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).tendsto_div_nhds_zero
  have h4 := (h0.pow 4).comp tendsto_natCast_atTop_atTop
  rw [zero_pow (by norm_num)] at h4
  refine h4.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  dsimp only [Function.comp_apply]
  rw [div_pow]
  congr 1
  rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 16 : ℝ)) 4,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ N),
    show (1 / 16 : ℝ) * (4 : ℕ) = 1 / 4 by norm_num]

private lemma tendsto_loglog_cube_div_log_rpow :
    Tendsto (fun N : ℕ =>
      (Real.log (Real.log (N : ℝ))) ^ 3 / (Real.log (N : ℝ)) ^ (1 / 200 : ℝ)) atTop (𝓝 0) := by
  have hL_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 600 : ℝ)) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 600)).tendsto_div_nhds_zero
  have h3 := (h0.pow 3).comp hL_top
  rw [zero_pow (by norm_num)] at h3
  refine h3.congr' ?_
  filter_upwards [hL_top.eventually_ge_atTop 1] with N hL
  dsimp only [Function.comp_apply]
  rw [div_pow]
  congr 1
  rw [← Real.rpow_natCast ((Real.log (N : ℝ)) ^ (1 / 600 : ℝ)) 3,
    ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ Real.log (N : ℝ)),
    show (1 / 600 : ℝ) * (3 : ℕ) = 1 / 200 by norm_num]

private structure Thresholds (u₁ u₂ c_len Cψ Cδ : ℝ) (N : ℕ) : Prop where
  hN16 : 16 ≤ N
  hL16 : 16 ≤ Real.log (N : ℝ)
  hl10 : 10 ≤ Real.log (Real.log (N : ℝ))
  hll2 : 2 ≤ Real.log (Real.log (Real.log (N : ℝ)))
  hK100 : 100 ≤ (Real.log (N : ℝ)) ^ (301 / 100 : ℝ)
  hM1_ge3 : 3 ≤ ⌈u₁ * (N : ℝ)⌉₊
  hM12 : ⌈u₁ * (N : ℝ)⌉₊ ≤ ⌊u₂ * (N : ℝ)⌋₊
  hpsiN : Cψ * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 ≤ (N : ℝ)
  hS1_err : 2 * Cψ * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 +
      2 * (Real.log (N : ℝ)) ^ 2 + 4 ≤ ((u₂ - u₁) / 2) * (N : ℝ)
  hKN : (Real.log (N : ℝ)) ^ (301 / 100 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ)
  hS2_err : 1000 * (Cψ + 1) * Real.sqrt (3 * (Real.log (N : ℝ)) ^ (301 / 100 : ℝ) * (N : ℝ)) *
      (Real.log (6 * (Real.log (N : ℝ)) ^ (301 / 100 : ℝ) * (N : ℝ))) ^ 2 +
      2 * Real.log (N : ℝ) * Real.log (3 * (Real.log (N : ℝ)) ^ (301 / 100 : ℝ) * (N : ℝ)) + 4 ≤
      (c_len / 10) * ((Real.log (N : ℝ)) ^ (301 / 100 : ℝ) / Real.log (Real.log (Real.log (N : ℝ)))) * (N : ℝ)
  hnp_aux : 16 * (Real.log ((N : ℝ) * (3 * (Real.log (N : ℝ)) ^ (301 / 100 : ℝ) * (N : ℝ)) *
        (Cδ * Real.log (Real.log (Real.log (N : ℝ))))) + 4) ^ 2 +
      2 * Real.log (N : ℝ) * Real.log (3 * (Real.log (N : ℝ)) ^ (301 / 100 : ℝ) * (N : ℝ)) ≤
      80 * Real.sqrt ((Real.log (N : ℝ)) ^ (301 / 100 : ℝ) * (N : ℝ)) * (Real.log (N : ℝ) + 8)
  hdom : 1500 * Cδ ^ 2 * (Real.log (Real.log (N : ℝ))) ^ 3 ≤
      ((u₂ - u₁) * c_len / 40) * (Real.log (N : ℝ)) ^ (1 / 200 : ℝ)

set_option maxHeartbeats 600000 in
private lemma eventually_thresholds {u₁ u₂ c_len Cψ Cδ : ℝ}
    (hu₁ : 0 < u₁) (hu₁₂ : u₁ < u₂) (hclen : 0 < c_len) (hCψ : 0 < Cψ) (hCδ : 1 ≤ Cδ) :
    ∀ᶠ N : ℕ in atTop, Thresholds u₁ u₂ c_len Cψ Cδ N := by
  have hL_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl_top : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL_top
  have hll_top : Tendsto (fun N : ℕ => Real.log (Real.log (Real.log (N : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp hl_top
  have hK_top : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (301 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 301 / 100)).comp hL_top
  have h1 := Filter.eventually_ge_atTop (16 : ℕ)
  have h2 := hL_top.eventually_ge_atTop 16
  have h3 := hl_top.eventually_ge_atTop 10
  have h4 := hll_top.eventually_ge_atTop 2
  have h5 := hK_top.eventually_ge_atTop 100
  have h6 : ∀ᶠ N : ℕ in atTop, 3 ≤ ⌈u₁ * (N : ℝ)⌉₊ ∧ ⌈u₁ * (N : ℝ)⌉₊ ≤ ⌊u₂ * (N : ℝ)⌋₊ := by
    have hN1 : ∀ᶠ N : ℕ in atTop, (3 / u₁ + 4 / (u₂ - u₁)) ≤ (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [hN1] with N hN
    have h1' : (3 : ℝ) ≤ u₁ * (N : ℝ) := by
      have hpos : 0 ≤ 4 / (u₂ - u₁) := by positivity
      have : 3 / u₁ ≤ (N : ℝ) := by linarith
      linarith [(div_le_iff₀ hu₁).mp this]
    have h2' : 2 ≤ (u₂ - u₁) * (N : ℝ) := by
      have hpos : 0 ≤ 3 / u₁ := by positivity
      have : 4 / (u₂ - u₁) ≤ (N : ℝ) := by linarith
      have := (div_le_iff₀ (show 0 < u₂ - u₁ by linarith)).mp this
      linarith
    constructor
    · have hc3 : (3 : ℝ) ≤ (⌈u₁ * (N : ℝ)⌉₊ : ℝ) := h1'.trans (Nat.le_ceil _)
      exact_mod_cast hc3
    · have hc : (⌈u₁ * (N : ℝ)⌉₊ : ℝ) < u₁ * (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hf : u₂ * (N : ℝ) - 1 < (⌊u₂ * (N : ℝ)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      have hlt : (⌈u₁ * (N : ℝ)⌉₊ : ℝ) < (⌊u₂ * (N : ℝ)⌋₊ : ℝ) := by linarith
      exact_mod_cast hlt.le
  have h7 : ∀ᶠ N : ℕ in atTop,
      Cψ * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 ≤ (N : ℝ) ∧
      2 * Cψ * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 +
        2 * (Real.log (N : ℝ)) ^ 2 + 4 ≤ ((u₂ - u₁) / 2) * (N : ℝ) := by
    let ε : ℝ := min (1 / (8 * (Cψ + 1))) ((u₂ - u₁) / (32 * (Cψ + 1)))
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    have hev1 : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ 2 / Real.sqrt (N : ℝ) < ε :=
      tendsto_log_sq_div_sqrt.eventually (gt_mem_nhds hε)
    have hev2 : ∀ᶠ N : ℕ in atTop, (64 / (u₂ - u₁) : ℝ) ≤ (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [h1, h2, hev1, hev2] with N hN16 hL16 hrat hNbig
    have hN16R : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    have hNpos : (0 : ℝ) < N := by linarith
    have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    have hlog2N : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
      rw [Real.log_mul two_ne_zero hNpos.ne']
      linarith [Real.log_two_lt_d9]
    have hlog2N_sq : (Real.log (2 * (N : ℝ))) ^ 2 ≤ 4 * (Real.log (N : ℝ)) ^ 2 := by
      have hnn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
      nlinarith
    have hrat' : (Real.log (N : ℝ)) ^ 2 ≤ ε * Real.sqrt (N : ℝ) :=
      (div_le_iff₀ (Real.sqrt_pos.mpr hNpos)).mp hrat.le
    have hε1 : ε ≤ 1 / (8 * (Cψ + 1)) := min_le_left _ _
    have hε2 : ε ≤ (u₂ - u₁) / (32 * (Cψ + 1)) := min_le_right _ _
    have hterm : Cψ * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 ≤
        4 * Cψ * ε * (N : ℝ) := by
      calc Cψ * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2
          ≤ Cψ * Real.sqrt (N : ℝ) * (4 * (Real.log (N : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hlog2N_sq (by positivity)
        _ ≤ Cψ * Real.sqrt (N : ℝ) * (4 * (ε * Real.sqrt (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrat' (by norm_num)) (by positivity)
        _ = 4 * Cψ * ε * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
        _ = 4 * Cψ * ε * (N : ℝ) := by rw [hsqN]
    have h4C1 : 4 * Cψ * ε ≤ 1 := by
      have : 4 * Cψ * ε ≤ 4 * (Cψ + 1) * (1 / (8 * (Cψ + 1))) :=
        mul_le_mul (by linarith) hε1 hε.le (by positivity)
      have hne : Cψ + 1 ≠ 0 := by positivity
      have heq : 4 * (Cψ + 1) * (1 / (8 * (Cψ + 1))) = 1 / 2 := by field_simp [hne]; ring
      linarith
    have h8C2 : 8 * Cψ * ε ≤ (u₂ - u₁) / 4 := by
      have : 8 * Cψ * ε ≤ 8 * (Cψ + 1) * ((u₂ - u₁) / (32 * (Cψ + 1))) :=
        mul_le_mul (by linarith) hε2 hε.le (by positivity)
      have hne : Cψ + 1 ≠ 0 := by positivity
      have heq : 8 * (Cψ + 1) * ((u₂ - u₁) / (32 * (Cψ + 1))) = (u₂ - u₁) / 4 := by
        field_simp [hne]; ring
      linarith
    have h2L2 : 2 * (Real.log (N : ℝ)) ^ 2 ≤ ((u₂ - u₁) / 8) * (N : ℝ) := by
      have hsqle : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
        rw [Real.sqrt_le_left hNpos.le]; nlinarith
      have h2e : 2 * ε ≤ (u₂ - u₁) / 8 := by
        have : (u₂ - u₁) / (32 * (Cψ + 1)) ≤ (u₂ - u₁) / 32 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
        linarith
      calc 2 * (Real.log (N : ℝ)) ^ 2 ≤ 2 * (ε * Real.sqrt (N : ℝ)) := by linarith
        _ ≤ 2 * ε * (N : ℝ) := by nlinarith
        _ ≤ ((u₂ - u₁) / 8) * (N : ℝ) := by nlinarith
    have h4le : (4 : ℝ) ≤ ((u₂ - u₁) / 8) * (N : ℝ) := by
      have := (div_le_iff₀ (show 0 < u₂ - u₁ by linarith)).mp hNbig
      linarith
    exact ⟨by nlinarith, by nlinarith⟩
  have h8 : ∀ᶠ N : ℕ in atTop,
      (Real.log (N : ℝ)) ^ (301 / 100 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hev1 : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ 4 / (N : ℝ) ^ (1 / 4 : ℝ) < 1 :=
      tendsto_log_pow4_div_rpow_qtr.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [h1, h2, hev1] with N hN16 hL16 hrat
    have hNpos : (0 : ℝ) < N := by positivity
    have h1' : (Real.log (N : ℝ)) ^ (301 / 100 : ℝ) ≤ (Real.log (N : ℝ)) ^ (4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2' : (Real.log (N : ℝ)) ^ (4 : ℝ) = (Real.log (N : ℝ)) ^ (4 : ℕ) := Real.rpow_natCast _ 4
    have h3' : (Real.log (N : ℝ)) ^ 4 ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
      ((div_lt_one (Real.rpow_pos_of_pos hNpos _)).mp hrat).le
    exact h1'.trans (h2'.le.trans h3')
  have h9 : ∀ᶠ N : ℕ in atTop,
      1000 * (Cψ + 1) * Real.sqrt (3 * (Real.log (N : ℝ)) ^ (301 / 100 : ℝ) * (N : ℝ)) *
        (Real.log (6 * (Real.log (N : ℝ)) ^ (301 / 100 : ℝ) * (N : ℝ))) ^ 2 +
        2 * Real.log (N : ℝ) * Real.log (3 * (Real.log (N : ℝ)) ^ (301 / 100 : ℝ) * (N : ℝ)) + 4 ≤
        (c_len / 10) * ((Real.log (N : ℝ)) ^ (301 / 100 : ℝ) / Real.log (Real.log (Real.log (N : ℝ)))) * (N : ℝ) := by
    let Aconst : ℝ := 40000 * (Cψ + 1) + 20
    have hA_pos : 0 < Aconst := by dsimp [Aconst]; positivity
    have hev1 : ∀ᶠ N : ℕ in atTop,
        (Real.log (N : ℝ)) ^ 4 / (N : ℝ) ^ (1 / 4 : ℝ) < c_len / (10 * Aconst) :=
      tendsto_log_pow4_div_rpow_qtr.eventually (gt_mem_nhds (by positivity))
    filter_upwards [h1, h2, h3, h4, h5, h8, hev1] with N hN16 hL16 hl10 hll2 hK100 hKN hrat
    have hN16R : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    have hNpos : (0 : ℝ) < N := by linarith
    set L := Real.log (N : ℝ)
    set K := L ^ (301 / 100 : ℝ)
    have hK_leN : K ≤ (N : ℝ) :=
      hKN.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N) (by norm_num)).trans_eq (Real.rpow_one _))
    have hlog6KN : Real.log (6 * K * (N : ℝ)) ≤ 3 * L := by
      have h6K : 6 * K * (N : ℝ) ≤ (N : ℝ) ^ 3 := by
        calc 6 * K * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) * (N : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hK_leN (by linarith) hNpos.le) hNpos.le
          _ = (N : ℝ) ^ 3 := by ring
      calc Real.log (6 * K * (N : ℝ)) ≤ Real.log ((N : ℝ) ^ 3) := Real.log_le_log (by positivity) h6K
        _ = 3 * L := by rw [Real.log_pow]; norm_num; rfl
    have hlog3KN : Real.log (3 * K * (N : ℝ)) ≤ 3 * L :=
      (Real.log_le_log (by positivity) (by nlinarith)).trans hlog6KN
    have hlog6KN_nn : 0 ≤ Real.log (6 * K * (N : ℝ)) := Real.log_nonneg (by nlinarith)
    have hsq_bound : Real.sqrt (3 * K * (N : ℝ)) ≤ 2 * (N : ℝ) ^ (3 / 4 : ℝ) := by
      have hN32 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
        calc (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ)
            = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ ((1 / 4 : ℝ) + 1) := (Real.rpow_add hNpos _ _).symm
          _ ≤ (N : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h3K : 3 * K * (N : ℝ) ≤ 4 * (N : ℝ) ^ (3 / 2 : ℝ) := by nlinarith [hKN, hN32]
      calc Real.sqrt (3 * K * (N : ℝ))
          ≤ Real.sqrt (4 * (N : ℝ) ^ (3 / 2 : ℝ)) := Real.sqrt_le_sqrt h3K
        _ = 2 * (N : ℝ) ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num, Real.sqrt_eq_rpow,
              ← Real.rpow_mul hNpos.le]
            norm_num
    have hN34_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hLHS : 1000 * (Cψ + 1) * Real.sqrt (3 * K * (N : ℝ)) * (Real.log (6 * K * (N : ℝ))) ^ 2 +
        2 * L * Real.log (3 * K * (N : ℝ)) + 4 ≤ Aconst * (N : ℝ) ^ (3 / 4 : ℝ) * L ^ 2 := by
      have hsq2 : (Real.log (6 * K * (N : ℝ))) ^ 2 ≤ 9 * L ^ 2 := by nlinarith
      have h1' : 1000 * (Cψ + 1) * Real.sqrt (3 * K * (N : ℝ)) * (Real.log (6 * K * (N : ℝ))) ^ 2 ≤
          18000 * (Cψ + 1) * (N : ℝ) ^ (3 / 4 : ℝ) * L ^ 2 := by
        have hm := mul_le_mul hsq_bound hsq2 (sq_nonneg _) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1000 * (Cψ + 1))
        linarith
      have h2' : 2 * L * Real.log (3 * K * (N : ℝ)) ≤ 6 * (N : ℝ) ^ (3 / 4 : ℝ) * L ^ 2 := by
        have : 2 * L * Real.log (3 * K * (N : ℝ)) ≤ 6 * L ^ 2 := by nlinarith
        nlinarith [sq_nonneg L]
      have h3' : (4 : ℝ) ≤ 4 * (N : ℝ) ^ (3 / 4 : ℝ) * L ^ 2 := by nlinarith [sq_nonneg L]
      have hsum : (18000 * (Cψ + 1) + 10) * (N : ℝ) ^ (3 / 4 : ℝ) * L ^ 2 ≤
          Aconst * (N : ℝ) ^ (3 / 4 : ℝ) * L ^ 2 := by
        dsimp [Aconst]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (sq_nonneg L)
      linarith
    have hll_leL : Real.log (Real.log L) ≤ L := by
      have h1' : Real.log (Real.log L) ≤ Real.log L :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h2' : Real.log L ≤ L :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      linarith
    have hRHS_lb : (c_len / 10) * ((N : ℝ) / L) ≤ (c_len / 10) * (K / Real.log (Real.log L)) * (N : ℝ) := by
      have h1' : (1 : ℝ) / L ≤ K / Real.log (Real.log L) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        calc 1 * Real.log (Real.log L) = Real.log (Real.log L) := one_mul _
          _ ≤ L := hll_leL
          _ ≤ K * L := le_mul_of_one_le_left (by linarith) (by linarith)
      calc (c_len / 10) * ((N : ℝ) / L) = (c_len / 10) * (1 / L) * (N : ℝ) := by ring
        _ ≤ (c_len / 10) * (K / Real.log (Real.log L)) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' (by positivity)) hNpos.le
    have hNsplit : (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
    have hrat' : Aconst * L ^ 4 ≤ (c_len / 10) * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h1' := (div_lt_iff₀ (Real.rpow_pos_of_pos hNpos _)).mp hrat
      have h2' := mul_le_mul_of_nonneg_left h1'.le hA_pos.le
      have heq : Aconst * (c_len / (10 * Aconst)) = c_len / 10 := by field_simp [hA_pos.ne']
      calc Aconst * L ^ 4 ≤ Aconst * (c_len / (10 * Aconst) * (N : ℝ) ^ (1 / 4 : ℝ)) := h2'
        _ = (Aconst * (c_len / (10 * Aconst))) * (N : ℝ) ^ (1 / 4 : ℝ) := by ring
        _ = (c_len / 10) * (N : ℝ) ^ (1 / 4 : ℝ) := by rw [heq]
    have hL1 : (1 : ℝ) ≤ L := by linarith [hL16]
    have hL34 : L ^ 3 ≤ L ^ 4 := by
      rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by linarith : (0 : ℝ) ≤ L) 3) hL1
    have hcomp : Aconst * (N : ℝ) ^ (3 / 4 : ℝ) * L ^ 2 ≤ (c_len / 10) * ((N : ℝ) / L) := by
      rw [mul_div_assoc', le_div_iff₀ (by linarith : 0 < L)]
      calc Aconst * (N : ℝ) ^ (3 / 4 : ℝ) * L ^ 2 * L
          = (N : ℝ) ^ (3 / 4 : ℝ) * (Aconst * L ^ 3) := by ring
        _ ≤ (N : ℝ) ^ (3 / 4 : ℝ) * (Aconst * L ^ 4) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL34 hA_pos.le) (by positivity)
        _ ≤ (N : ℝ) ^ (3 / 4 : ℝ) * ((c_len / 10) * (N : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrat' (by positivity)
        _ = (c_len / 10) * ((N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = (c_len / 10) * (N : ℝ) := by rw [hNsplit]
    exact hLHS.trans (hcomp.trans hRHS_lb)
  have h10 : ∀ᶠ N : ℕ in atTop,
      16 * (Real.log ((N : ℝ) * (3 * (Real.log (N : ℝ)) ^ (301 / 100 : ℝ) * (N : ℝ)) *
          (Cδ * Real.log (Real.log (Real.log (N : ℝ))))) + 4) ^ 2 +
        2 * Real.log (N : ℝ) * Real.log (3 * (Real.log (N : ℝ)) ^ (301 / 100 : ℝ) * (N : ℝ)) ≤
        80 * Real.sqrt ((Real.log (N : ℝ)) ^ (301 / 100 : ℝ) * (N : ℝ)) * (Real.log (N : ℝ) + 8) := by
    have hev1 : ∀ᶠ N : ℕ in atTop, 3 * Cδ ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    have hev2 : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ 2 / Real.sqrt (N : ℝ) < 1 / 20 :=
      tendsto_log_sq_div_sqrt.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [h1, h2, h3, h4, h5, h8, hev1, hev2] with N hN16 hL16 hl10 hll2 hK100 hKN hCδN hrat
    have hN16R : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    have hNpos : (0 : ℝ) < N := by linarith
    set L := Real.log (N : ℝ)
    set K := L ^ (301 / 100 : ℝ)
    have hK_leN : K ≤ (N : ℝ) :=
      hKN.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N) (by norm_num)).trans_eq (Real.rpow_one _))
    have hll_leL : Real.log (Real.log L) ≤ L := by
      have h1' : Real.log (Real.log L) ≤ Real.log L :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h2' : Real.log L ≤ L :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      linarith
    have hL_leN : L ≤ (N : ℝ) := (Real.log_le_sub_one_of_pos hNpos).trans (by linarith)
    have harg_le : (N : ℝ) * (3 * K * (N : ℝ)) * (Cδ * Real.log (Real.log L)) ≤ (N : ℝ) ^ 5 := by
      have hCδ_le : 3 * Cδ ≤ (N : ℝ) :=
        hCδN.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N) (by norm_num)).trans_eq (Real.rpow_one _))
      calc (N : ℝ) * (3 * K * (N : ℝ)) * (Cδ * Real.log (Real.log L))
          = (N : ℝ) ^ 2 * K * (3 * Cδ) * Real.log (Real.log L) := by ring
        _ ≤ (N : ℝ) ^ 2 * (N : ℝ) * (N : ℝ) * (N : ℝ) := by
            have h1' : (N : ℝ) ^ 2 * K ≤ (N : ℝ) ^ 2 * (N : ℝ) :=
              mul_le_mul_of_nonneg_left hK_leN (sq_nonneg _)
            have h2' : (N : ℝ) ^ 2 * K * (3 * Cδ) ≤ (N : ℝ) ^ 2 * (N : ℝ) * (N : ℝ) :=
              mul_le_mul h1' hCδ_le (by positivity) (by positivity)
            exact mul_le_mul h2' (hll_leL.trans hL_leN) (by linarith) (by positivity)
        _ = (N : ℝ) ^ 5 := by ring
    have hlog5 : Real.log ((N : ℝ) * (3 * K * (N : ℝ)) * (Cδ * Real.log (Real.log L))) + 4 ≤ 6 * L := by
      have h1' : Real.log ((N : ℝ) * (3 * K * (N : ℝ)) * (Cδ * Real.log (Real.log L))) ≤ 5 * L := by
        calc _ ≤ Real.log ((N : ℝ) ^ 5) := Real.log_le_log (by positivity) harg_le
          _ = 5 * L := by rw [Real.log_pow]; norm_num; rfl
      linarith
    have hlog3 : Real.log (3 * K * (N : ℝ)) ≤ 3 * L := by
      have h3K : 3 * K * (N : ℝ) ≤ (N : ℝ) ^ 3 := by
        calc 3 * K * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) * (N : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hK_leN (by linarith) hNpos.le) hNpos.le
          _ = (N : ℝ) ^ 3 := by ring
      calc Real.log (3 * K * (N : ℝ)) ≤ Real.log ((N : ℝ) ^ 3) := Real.log_le_log (by positivity) h3K
        _ = 3 * L := by rw [Real.log_pow]; norm_num; rfl
    have harg_ge1 : (1 : ℝ) ≤ (N : ℝ) * (3 * K * (N : ℝ)) * (Cδ * Real.log (Real.log L)) := by
      have h1' : (1 : ℝ) ≤ Cδ * Real.log (Real.log L) := one_le_mul_of_one_le_of_one_le hCδ (by linarith)
      have h2' : (1 : ℝ) ≤ 3 * K * (N : ℝ) := by
        calc (1 : ℝ) ≤ 3 * 100 * 16 := by norm_num
          _ ≤ 3 * K * (N : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hK100 (by norm_num)) hN16R (by norm_num) (by linarith)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) h2') h1'
    have hsq_le : (Real.log ((N : ℝ) * (3 * K * (N : ℝ)) * (Cδ * Real.log (Real.log L))) + 4) ^ 2 ≤
        36 * L ^ 2 := by
      have hnn : 0 ≤ Real.log ((N : ℝ) * (3 * K * (N : ℝ)) * (Cδ * Real.log (Real.log L))) + 4 := by
        linarith [Real.log_nonneg harg_ge1]
      exact (pow_le_pow_left₀ hnn hlog5 2).trans_eq (by ring)
    have hLHS : 16 * (Real.log ((N : ℝ) * (3 * K * (N : ℝ)) * (Cδ * Real.log (Real.log L))) + 4) ^ 2 +
        2 * L * Real.log (3 * K * (N : ℝ)) ≤ 600 * L ^ 2 := by
      have h2l : 2 * L * Real.log (3 * K * (N : ℝ)) ≤ 6 * L ^ 2 :=
        (mul_le_mul_of_nonneg_left hlog3 (by linarith)).trans_eq (by ring)
      linarith [sq_nonneg L]
    have hrat' : L ^ 2 ≤ (1 / 20 : ℝ) * Real.sqrt (N : ℝ) :=
      (div_le_iff₀ (Real.sqrt_pos.mpr hNpos)).mp hrat.le
    have hsqrtKN : 10 * Real.sqrt (N : ℝ) ≤ Real.sqrt (K * (N : ℝ)) := by
      rw [Real.sqrt_mul (by linarith)]
      have h10 : (10 : ℝ) ≤ Real.sqrt K := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      exact mul_le_mul_of_nonneg_right h10 (Real.sqrt_nonneg (N : ℝ))
    have hRHS : 600 * L ^ 2 ≤ 80 * Real.sqrt (K * (N : ℝ)) * (L + 8) := by
      have h1' : 600 * L ^ 2 ≤ 30 * Real.sqrt (N : ℝ) := by linarith
      have h2' : 30 * Real.sqrt (N : ℝ) ≤ 80 * Real.sqrt (K * (N : ℝ)) := by linarith [Real.sqrt_nonneg (N : ℝ)]
      have h3' : 80 * Real.sqrt (K * (N : ℝ)) ≤ 80 * Real.sqrt (K * (N : ℝ)) * (L + 8) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      linarith
    linarith
  have h11 : ∀ᶠ N : ℕ in atTop,
      1500 * Cδ ^ 2 * (Real.log (Real.log (N : ℝ))) ^ 3 ≤
        ((u₂ - u₁) * c_len / 40) * (Real.log (N : ℝ)) ^ (1 / 200 : ℝ) := by
    have hev1 : ∀ᶠ N : ℕ in atTop,
        (Real.log (Real.log (N : ℝ))) ^ 3 / (Real.log (N : ℝ)) ^ (1 / 200 : ℝ) <
          ((u₂ - u₁) * c_len / 40) / (1500 * Cδ ^ 2) :=
      tendsto_loglog_cube_div_log_rpow.eventually (gt_mem_nhds (by positivity))
    filter_upwards [h2, hev1] with N hL16 hrat
    have hLpow : 0 < (Real.log (N : ℝ)) ^ (1 / 200 : ℝ) :=
      Real.rpow_pos_of_pos (by linarith) _
    have h1' := (div_lt_iff₀ hLpow).mp hrat
    have h2' := mul_le_mul_of_nonneg_left h1'.le (by positivity : 0 ≤ 1500 * Cδ ^ 2)
    have hCδ_ne : Cδ ≠ 0 := by linarith
    have heq : (1500 * Cδ ^ 2) * (((u₂ - u₁) * c_len / 40) / (1500 * Cδ ^ 2)) =
        (u₂ - u₁) * c_len / 40 := by field_simp [hCδ_ne]
    rw [← mul_assoc, heq] at h2'
    exact h2'
  filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] with
    N h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  exact ⟨h1, h2, h3, h4, h5, h6.1, h6.2, h7.1, h7.2, h8, h9, h10, h11⟩

set_option maxHeartbeats 600000 in
theorem character_sum_lower_bound
    (hGRH : PrimitiveZeroLine)
    {u₁ u₂ c_len : ℝ} (hu₁ : 0 < u₁) (hu₁₂ : u₁ < u₂) (hu₂ : u₂ < 1) (hclen : 0 < c_len) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        let L := Real.log (N : ℝ)
        let K := L ^ (301 / 100 : ℝ)
        ∀ K₁ K₂ : ℝ, K ≤ K₁ → K₁ < K₂ → K₂ ≤ 3 * K →
          c_len * K / Real.log (Real.log K) ≤ K₂ - K₁ →
          c₃ * K / Real.log (Real.log L) ≤
            (N.totient : ℝ) / (N : ℝ) ^ 2 *
              (∑ m ∈ Finset.Icc ⌈u₁ * (N : ℝ)⌉₊ ⌊u₂ * (N : ℝ)⌋₊,
                ∑ n ∈ Finset.Icc ⌈K₁ * (N : ℝ)⌉₊ ⌊K₂ * (N : ℝ)⌋₊,
                  if (m * n).Coprime N ∧ N ∣ m + n then
                    vonMangoldt m * vonMangoldt n
                  else 0) := by
  obtain ⟨Cψ, hCψ, hψ⟩ := psi_bound_of_primitiveZeroLine hGRH
  let Cδ : ℝ := max 4 (60 / c_len)
  have hCδ_ge4 : 4 ≤ Cδ := le_max_left _ _
  have hCδ_pos : 0 < Cδ := by linarith
  let c₃ : ℝ := (u₂ - u₁) * c_len / 80
  have hc₃_pos : 0 < c₃ := by dsimp [c₃]; positivity
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (eventually_thresholds hu₁ hu₁₂ hclen hCψ (by linarith : 1 ≤ Cδ))
  refine ⟨c₃, hc₃_pos, max 16 N₀, le_max_left _ _, ?_⟩
  intro N hN L K K₁ K₂ hK₁ hK₁₂ hK₂ hlen
  have hT := hN₀ N ((le_max_right 16 N₀).trans hN)
  have hN16 := hT.hN16
  have hL16 : 16 ≤ L := hT.hL16
  have hl10 : 10 ≤ Real.log L := hT.hl10
  have hll2 : 2 ≤ Real.log (Real.log L) := hT.hll2
  have hK100 : 100 ≤ K := hT.hK100
  have hM1_ge3 := hT.hM1_ge3
  have hM12 := hT.hM12
  have hpsiN := hT.hpsiN
  have hS1_err := hT.hS1_err
  have hS2_err : 1000 * (Cψ + 1) * Real.sqrt (3 * K * (N : ℝ)) *
      (Real.log (6 * K * (N : ℝ))) ^ 2 + 2 * L * Real.log (3 * K * (N : ℝ)) + 4 ≤
      (c_len / 10) * (K / Real.log (Real.log L)) * (N : ℝ) := hT.hS2_err
  have hnp_aux : 16 * (Real.log ((N : ℝ) * (3 * K * (N : ℝ)) *
        (Cδ * Real.log (Real.log L))) + 4) ^ 2 +
      2 * L * Real.log (3 * K * (N : ℝ)) ≤
      80 * Real.sqrt (K * (N : ℝ)) * (L + 8) := hT.hnp_aux
  have hdom : 1500 * Cδ ^ 2 * (Real.log L) ^ 3 ≤
      ((u₂ - u₁) * c_len / 40) * L ^ (1 / 200 : ℝ) := hT.hdom
  have : NeZero N := ⟨by omega⟩
  have hN16R : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have hNpos : (0 : ℝ) < N := by linarith
  have hKpos : 0 < K := by linarith
  have hK₁_pos : 0 < K₁ := by linarith
  have hK₂_pos : 0 < K₂ := by linarith
  have hlogK_eq : Real.log K = (301 / 100 : ℝ) * Real.log L := by
    dsimp [K, L]; rw [Real.log_rpow (by linarith)]
  have hloglogK_pos : 0 < Real.log (Real.log K) := by
    rw [hlogK_eq]; exact Real.log_pos (by linarith)
  have hloglogK_le : Real.log (Real.log K) ≤ 2 * Real.log (Real.log L) := by
    rw [hlogK_eq, Real.log_mul (by norm_num) (by linarith)]
    have hlog301 : Real.log (301 / 100 : ℝ) ≤ 2 := by
      have : (301 / 100 : ℝ) ≤ Real.exp 2 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
    linarith
  have hlen_ll : (c_len / 2) * K / Real.log (Real.log L) ≤ K₂ - K₁ := by
    calc (c_len / 2) * K / Real.log (Real.log L)
        = c_len * K / (2 * Real.log (Real.log L)) := by ring
      _ ≤ c_len * K / Real.log (Real.log K) :=
          div_le_div_of_nonneg_left (by positivity) hloglogK_pos hloglogK_le
      _ ≤ K₂ - K₁ := hlen
  set δ : ℝ := min (1 / 4 : ℝ) ((K₂ - K₁) / (10 * K₂))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hδ_le_qtr : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := by linarith
  have hδ_le_ratio : δ ≤ (K₂ - K₁) / (10 * K₂) := min_le_right _ _
  have hδ_inv_le : 1 / δ ≤ Cδ * Real.log (Real.log L) := by
    rw [div_le_iff₀ hδ_pos]
    have h1 : 1 / Cδ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hCδ_ge4
    have h2 : 1 / (Cδ * Real.log (Real.log L)) ≤ 1 / 4 :=
      (one_div_le_one_div_of_le hCδ_pos (le_mul_of_one_le_right hCδ_pos.le (by linarith))).trans h1
    have h3 : 1 / (Cδ * Real.log (Real.log L)) ≤ (K₂ - K₁) / (10 * K₂) := by
      have hCδ2 : 60 / c_len ≤ Cδ := le_max_right _ _
      have hnum : (c_len / 2) * K / Real.log (Real.log L) / (30 * K) ≤ (K₂ - K₁) / (10 * K₂) := by
        calc (c_len / 2) * K / Real.log (Real.log L) / (30 * K)
            ≤ (K₂ - K₁) / (30 * K) := div_le_div_of_nonneg_right hlen_ll (by positivity)
          _ ≤ (K₂ - K₁) / (10 * K₂) :=
              div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
      have heq : (c_len / 2) * K / Real.log (Real.log L) / (30 * K) =
          c_len / (60 * Real.log (Real.log L)) := by
        field_simp [hKpos.ne', (show Real.log (Real.log L) ≠ 0 by linarith)]
        ring
      have hle : 1 / (Cδ * Real.log (Real.log L)) ≤ c_len / (60 * Real.log (Real.log L)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h60 : 60 ≤ Cδ * c_len := (div_le_iff₀ hclen).mp hCδ2
        have hmul := mul_le_mul_of_nonneg_right h60 (by linarith : 0 ≤ Real.log (Real.log L))
        linarith
      linarith
    have hmin : 1 / (Cδ * Real.log (Real.log L)) ≤ δ := le_min h2 h3
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < Cδ * Real.log (Real.log L))).mp hmin
  set x₁ : ℝ := K₁ * Real.exp δ * (N : ℝ)
  set x₂ : ℝ := K₂ * Real.exp (-δ) * (N : ℝ)
  have hx₁_ge2 : 2 ≤ x₁ := by
    have he : (1 : ℝ) ≤ Real.exp δ := Real.one_le_exp hδ_pos.le
    dsimp [x₁]
    calc (2 : ℝ) ≤ 100 * 1 * 16 := by norm_num
      _ ≤ K₁ * Real.exp δ * (N : ℝ) :=
        mul_le_mul (mul_le_mul (by linarith) he (by norm_num) hK₁_pos.le) hN16R (by norm_num) (by positivity)
  have hx₂_le : x₂ ≤ 3 * K * (N : ℝ) := by
    have he : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    dsimp [x₂]
    calc K₂ * Real.exp (-δ) * (N : ℝ)
        ≤ (3 * K) * 1 * (N : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hK₂ he (Real.exp_pos _).le (by positivity)) hNpos.le
      _ = 3 * K * (N : ℝ) := by ring
  have hflat_gap : (4 / 10 : ℝ) * (K₂ - K₁) ≤ K₂ * Real.exp (-2 * δ) - K₁ * Real.exp (2 * δ) := by
    have he1 : Real.exp (2 * δ) ≤ 1 + 4 * δ := exp_two_mul_le hδ_pos.le hδ_le_qtr
    have he2 : 1 - 2 * δ ≤ Real.exp (-2 * δ) := by linarith [Real.add_one_le_exp (-2 * δ)]
    have hδK : 10 * δ * K₂ ≤ K₂ - K₁ := by
      have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 10 * K₂)).mp hδ_le_ratio
      linarith
    have hm1 := mul_le_mul_of_nonneg_left he1 hK₁_pos.le
    have hm2 := mul_le_mul_of_nonneg_left he2 hK₂_pos.le
    have hK1_le_K2 : δ * K₁ ≤ δ * K₂ := mul_le_mul_of_nonneg_left hK₁₂.le hδ_pos.le
    linarith
  have hx₁₂ : x₁ ≤ x₂ := by
    have h1 : K₁ * Real.exp δ ≤ K₁ * Real.exp (2 * δ) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK₁_pos.le
    have h2 : K₂ * Real.exp (-2 * δ) ≤ K₂ * Real.exp (-δ) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK₂_pos.le
    have h3 : K₁ * Real.exp δ ≤ K₂ * Real.exp (-δ) := by linarith [hflat_gap]
    dsimp [x₁, x₂]
    exact mul_le_mul_of_nonneg_right h3 hNpos.le
  have hx₂_ge2 : 2 ≤ x₂ := hx₁_ge2.trans hx₁₂
  have hx₁_le : x₁ ≤ 3 * K * (N : ℝ) := hx₁₂.trans hx₂_le
  set M₁ : ℕ := ⌈u₁ * (N : ℝ)⌉₊
  set M₂ : ℕ := ⌊u₂ * (N : ℝ)⌋₊
  set N₁ : ℕ := ⌈K₁ * (N : ℝ)⌉₊
  set N₂ : ℕ := ⌊K₂ * (N : ℝ)⌋₊
  have hu₂_pos : 0 < u₂ := hu₁.trans hu₁₂
  have hM₂_ltN : M₂ < N := (Nat.floor_lt (by positivity)).mpr
    ((mul_lt_mul_of_pos_right hu₂ hNpos).trans_eq (one_mul _))
  have hN₁_ge1 : 1 ≤ N₁ := by
    have h1 : (1 : ℝ) ≤ K₁ * (N : ℝ) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have h2 : (1 : ℝ) ≤ (N₁ : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  let S₁ (χ : DirichletCharacter ℂ N) : ℂ :=
    ∑ m ∈ Finset.Icc M₁ M₂, (vonMangoldt m : ℂ) * χ (m : ZMod N)
  let S₂ (χ : DirichletCharacter ℂ N) : ℂ :=
    ∑ n ∈ Finset.Icc N₁ N₂, ((vonMangoldt n * smoothBump x₁ x₂ δ n : ℝ) : ℂ) * χ (n : ZMod N)
  -- Step 1: Unsmoothed sum ≥ smoothed sum
  have hsmooth_le :
      (∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
        if (m * n).Coprime N ∧ N ∣ m + n then
          vonMangoldt m * vonMangoldt n * smoothBump x₁ x₂ δ n
        else 0) ≤
      ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
        if (m * n).Coprime N ∧ N ∣ m + n then vonMangoldt m * vonMangoldt n else 0 := by
    apply Finset.sum_le_sum; intro m _
    apply Finset.sum_le_sum; intro n hn
    split_ifs
    · have hn1 : 1 ≤ n := le_trans hN₁_ge1 (Finset.mem_Icc.mp hn).1
      exact mul_le_of_le_one_right (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        ArithmeticFunction.vonMangoldt_nonneg)
        (smoothBump_mem_Icc (by linarith) hx₁₂ hδ_pos hn1).2
    · exact le_rfl
  -- Step 2: Character orthogonality identity
  have hortho : ((N.totient : ℝ) *
      ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
        if (m * n).Coprime N ∧ N ∣ m + n then
          vonMangoldt m * vonMangoldt n * smoothBump x₁ x₂ δ n
        else 0) =
      (∑ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) * star (S₁ χ) * S₂ χ).re := by
    have hC : ((N.totient : ℂ) *
        ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
          if (m * n).Coprime N ∧ N ∣ m + n then
            ((vonMangoldt m * vonMangoldt n * smoothBump x₁ x₂ δ n : ℝ) : ℂ)
          else 0) =
        ∑ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) * star (S₁ χ) * S₂ χ := by
      have hexp : ∀ χ : DirichletCharacter ℂ N,
          χ (-1 : ZMod N) * star (S₁ χ) * S₂ χ =
          ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
            ((vonMangoldt m * vonMangoldt n * smoothBump x₁ x₂ δ n : ℝ) : ℂ) *
              (χ (-1 : ZMod N) * star (χ (m : ZMod N)) * χ (n : ZMod N)) := by
        intro χ
        have hS1_mul : χ (-1 : ZMod N) * star (S₁ χ) =
            ∑ m ∈ Finset.Icc M₁ M₂, χ (-1 : ZMod N) * star ((vonMangoldt m : ℂ) * χ (m : ZMod N)) := by
          dsimp only [S₁]; rw [star_sum, Finset.mul_sum]
        rw [hS1_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        dsimp only [S₂]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
        ring
      simp_rw [hexp]
      symm
      rw [Finset.sum_comm]
      trans ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
          ((vonMangoldt m * vonMangoldt n * smoothBump x₁ x₂ δ n : ℝ) : ℂ) *
            (∑ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) * star (χ (m : ZMod N)) * χ (n : ZMod N))
      · refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← Finset.mul_sum]
      simp_rw [sum_char_detect_neg]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    have hre := congrArg Complex.re hC
    rw [← hre, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    congr 1
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  -- Step 3: Split off χ = 1
  have hsplit_chi : (∑ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) * star (S₁ χ) * S₂ χ) =
      star (S₁ 1) * S₂ 1 +
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ N),
          χ (-1 : ZMod N) * star (S₁ χ) * S₂ χ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ N))]
    have h1 : (1 : DirichletCharacter ℂ N) (-1 : ZMod N) = 1 :=
      MulChar.one_apply isUnit_one.neg
    rw [h1, one_mul]
  -- Step 4: Principal character lower bounds
  have hS1_real : S₁ 1 = ((∑ m ∈ (Finset.Icc M₁ M₂).filter (fun m => m.Coprime N), vonMangoldt m : ℝ) : ℂ) := by
    dsimp only [S₁]
    rw [Complex.ofReal_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hcop : m.Coprime N
    · simp [hcop, MulChar.one_apply ((ZMod.isUnit_iff_coprime m N).mpr hcop)]
    · simp [hcop, MulChar.map_nonunit _ (fun hu => hcop ((ZMod.isUnit_iff_coprime m N).mp hu))]
  have hS2_real : S₂ 1 = ((∑ n ∈ (Finset.Icc N₁ N₂).filter (fun n => n.Coprime N),
      vonMangoldt n * smoothBump x₁ x₂ δ n : ℝ) : ℂ) := by
    dsimp only [S₂]
    rw [Complex.ofReal_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hcop : n.Coprime N
    · simp [hcop, MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr hcop)]
    · simp [hcop, MulChar.map_nonunit _ (fun hu => hcop ((ZMod.isUnit_iff_coprime n N).mp hu))]
  have hS1_lb : ((u₂ - u₁) / 2) * (N : ℝ) ≤
      ∑ m ∈ (Finset.Icc M₁ M₂).filter (fun m => m.Coprime N), vonMangoldt m := by
    have hlb := coprime_vonMangoldt_interval_lb hψ (by omega : 1 ≤ N) hM1_ge3 hM12
    have hM2_leN : (M₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hM₂_ltN.le
    have hM1_leN : ((M₁ - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      have : M₁ - 1 ≤ N := by omega
      exact_mod_cast this
    have hM1_ge : (1 : ℝ) ≤ ((M₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ M₁ - 1 by omega)
    have hM2_ge : (1 : ℝ) ≤ (M₂ : ℝ) := by exact_mod_cast (show 1 ≤ M₂ by omega)
    have herr1 : Cψ * Real.sqrt (M₂ : ℝ) * (Real.log (2 * (M₂ : ℝ))) ^ 2 ≤
        Cψ * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 := by
      have hsq1 := Real.sqrt_le_sqrt hM2_leN
      have hlog := Real.log_le_log (by linarith) (by linarith : 2 * (M₂ : ℝ) ≤ 2 * (N : ℝ))
      have hsq2 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 2
      have hmul := mul_le_mul hsq1 hsq2 (sq_nonneg _) (Real.sqrt_nonneg _)
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hmul hCψ.le
    have herr2 : Cψ * Real.sqrt ((M₁ - 1 : ℕ) : ℝ) * (Real.log (2 * ((M₁ - 1 : ℕ) : ℝ))) ^ 2 ≤
        Cψ * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2 := by
      have hsq1 := Real.sqrt_le_sqrt hM1_leN
      have hlog := Real.log_le_log (by linarith) (by linarith : 2 * ((M₁ - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ))
      have hsq2 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 2
      have hmul := mul_le_mul hsq1 hsq2 (sq_nonneg _) (Real.sqrt_nonneg _)
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hmul hCψ.le
    have herr3 : 2 * Real.log (N : ℝ) * Real.log (M₂ : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ 2 := by
      have hlm : Real.log (M₂ : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by linarith) hM2_leN
      exact (mul_le_mul_of_nonneg_left hlm (by linarith)).trans_eq (by ring)
    have hM1_ub : (M₁ : ℝ) < u₁ * (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hM2_lb : u₂ * (N : ℝ) - 1 < (M₂ : ℝ) := Nat.sub_one_lt_floor _
    linarith [hlb, herr1, herr2, herr3, hM1_ub, hM2_lb, hS1_err]
  have hS2_lb : (c_len / 10) * (K / Real.log (Real.log L)) * (N : ℝ) ≤
      ∑ n ∈ (Finset.Icc N₁ N₂).filter (fun n => n.Coprime N),
        vonMangoldt n * smoothBump x₁ x₂ δ n := by
    set A : ℕ := ⌈K₁ * Real.exp (2 * δ) * (N : ℝ)⌉₊
    set B : ℕ := ⌊K₂ * Real.exp (-2 * δ) * (N : ℝ)⌋₊
    have hA_ge3 : 3 ≤ A := by
      have h1 : (3 : ℝ) ≤ K₁ * Real.exp (2 * δ) * (N : ℝ) := by
        have he : (1 : ℝ) ≤ Real.exp (2 * δ) := Real.one_le_exp (by positivity)
        calc (3 : ℝ) ≤ 100 * 1 * 16 := by norm_num
          _ ≤ K₁ * Real.exp (2 * δ) * (N : ℝ) :=
            mul_le_mul (mul_le_mul (by linarith) he (by norm_num) hK₁_pos.le) hN16R (by norm_num) (by positivity)
      have h2 : (3 : ℝ) ≤ (A : ℝ) := h1.trans (Nat.le_ceil _)
      exact_mod_cast h2
    have hAB_gap : (c_len / 5) * (K / Real.log (Real.log L)) * (N : ℝ) ≤
        K₂ * Real.exp (-2 * δ) * (N : ℝ) - K₁ * Real.exp (2 * δ) * (N : ℝ) := by
      calc (c_len / 5) * (K / Real.log (Real.log L)) * (N : ℝ)
          = (4 / 10 : ℝ) * ((c_len / 2) * K / Real.log (Real.log L)) * (N : ℝ) := by ring
        _ ≤ (4 / 10 : ℝ) * (K₂ - K₁) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen_ll (by norm_num)) hNpos.le
        _ ≤ (K₂ * Real.exp (-2 * δ) - K₁ * Real.exp (2 * δ)) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right hflat_gap hNpos.le
        _ = K₂ * Real.exp (-2 * δ) * (N : ℝ) - K₁ * Real.exp (2 * δ) * (N : ℝ) := by ring
    have hB_sub_A : (c_len / 5) * (K / Real.log (Real.log L)) * (N : ℝ) - 2 ≤ (B : ℝ) - (A : ℝ) := by
      have hA_ub : (A : ℝ) < K₁ * Real.exp (2 * δ) * (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hB_lb : K₂ * Real.exp (-2 * δ) * (N : ℝ) - 1 < (B : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have hAB : A ≤ B := by
      have hpos : (2 : ℝ) ≤ (c_len / 5) * (K / Real.log (Real.log L)) * (N : ℝ) := by
        have h0 : (0 : ℝ) ≤ 1000 * (Cψ + 1) * Real.sqrt (3 * K * (N : ℝ)) * (Real.log (6 * K * (N : ℝ))) ^ 2 +
            2 * L * Real.log (3 * K * (N : ℝ)) := by
          have h31 : (1 : ℝ) ≤ 3 * K * (N : ℝ) :=
            one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
          have : 0 ≤ Real.log (3 * K * (N : ℝ)) := Real.log_nonneg h31
          positivity
        linarith [hS2_err]
      have hlt : (A : ℝ) ≤ (B : ℝ) := by linarith
      exact_mod_cast hlt
    have hsub : (Finset.Icc A B).filter (fun n => n.Coprime N) ⊆
        (Finset.Icc N₁ N₂).filter (fun n => n.Coprime N) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      refine ⟨⟨?_, ?_⟩, hn.2⟩
      · have h1 : K₁ * (N : ℝ) ≤ K₁ * Real.exp (2 * δ) * (N : ℝ) := by
          have he : (1 : ℝ) ≤ Real.exp (2 * δ) := Real.one_le_exp (by positivity)
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK₁_pos.le he) hNpos.le
        exact le_trans (Nat.ceil_mono h1) hn.1.1
      · have h2 : K₂ * Real.exp (-2 * δ) * (N : ℝ) ≤ K₂ * (N : ℝ) := by
          have he : Real.exp (-2 * δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK₂_pos.le he) hNpos.le
        exact le_trans hn.1.2 (Nat.floor_mono h2)
    have hbump_one : ∀ n ∈ (Finset.Icc A B).filter (fun n => n.Coprime N),
        smoothBump x₁ x₂ δ n = 1 := by
      intro n hn
      have hn_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      have hlo : Real.exp δ * x₁ ≤ (n : ℝ) := by
        have h1 : K₁ * Real.exp (2 * δ) * (N : ℝ) ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hn_icc.1)
        dsimp [x₁]
        rw [show Real.exp δ * (K₁ * Real.exp δ * (N : ℝ)) = K₁ * (Real.exp δ * Real.exp δ) * (N : ℝ) by ring,
          ← Real.exp_add, show δ + δ = 2 * δ by ring]
        exact h1
      have hhi : (n : ℝ) ≤ Real.exp (-δ) * x₂ := by
        have h1 : (n : ℝ) ≤ K₂ * Real.exp (-2 * δ) * (N : ℝ) :=
          (by exact_mod_cast hn_icc.2 : (n : ℝ) ≤ B).trans (Nat.floor_le (by positivity))
        dsimp [x₂]
        rw [show Real.exp (-δ) * (K₂ * Real.exp (-δ) * (N : ℝ)) =
            K₂ * (Real.exp (-δ) * Real.exp (-δ)) * (N : ℝ) by ring,
          ← Real.exp_add, show -δ + -δ = -2 * δ by ring]
        exact h1
      exact smoothBump_eq_one_of_mem (by linarith) (by linarith) hδ_pos (by omega) hlo hhi
    have hsum_ge : (∑ n ∈ (Finset.Icc A B).filter (fun n => n.Coprime N), vonMangoldt n) ≤
        ∑ n ∈ (Finset.Icc N₁ N₂).filter (fun n => n.Coprime N),
          vonMangoldt n * smoothBump x₁ x₂ δ n := by
      calc (∑ n ∈ (Finset.Icc A B).filter (fun n => n.Coprime N), vonMangoldt n)
          = ∑ n ∈ (Finset.Icc A B).filter (fun n => n.Coprime N),
              vonMangoldt n * smoothBump x₁ x₂ δ n :=
            Finset.sum_congr rfl fun n hn => by rw [hbump_one n hn, mul_one]
        _ ≤ ∑ n ∈ (Finset.Icc N₁ N₂).filter (fun n => n.Coprime N),
              vonMangoldt n * smoothBump x₁ x₂ δ n := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro n hn _
            have hn_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
            exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
              (smoothBump_mem_Icc (by linarith) hx₁₂ hδ_pos (le_trans hN₁_ge1 hn_icc.1)).1
    have hlb := coprime_vonMangoldt_interval_lb hψ (by omega : 1 ≤ N) hA_ge3 hAB
    have hB_le : (B : ℝ) ≤ 3 * K * (N : ℝ) := by
      have h1 : (B : ℝ) ≤ K₂ * Real.exp (-2 * δ) * (N : ℝ) := Nat.floor_le (by positivity)
      have he : Real.exp (-2 * δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2 : K₂ * Real.exp (-2 * δ) * (N : ℝ) ≤ 3 * K * (N : ℝ) :=
        mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hK₂_pos.le he).trans hK₂) hNpos.le
      exact h1.trans h2
    have hA1_le : ((A - 1 : ℕ) : ℝ) ≤ 3 * K * (N : ℝ) :=
      (Nat.cast_le.mpr (by omega : A - 1 ≤ B)).trans hB_le
    have hA1_ge1 : (1 : ℝ) ≤ ((A - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ A - 1 by omega)
    have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
    have he1 : Cψ * Real.sqrt (B : ℝ) * (Real.log (2 * (B : ℝ))) ^ 2 ≤
        Cψ * Real.sqrt (3 * K * (N : ℝ)) * (Real.log (6 * K * (N : ℝ))) ^ 2 := by
      have hl := Real.log_le_log (by linarith) (by linarith : 2 * (B : ℝ) ≤ 6 * K * (N : ℝ))
      have hsq1 := Real.sqrt_le_sqrt hB_le
      have hsq2 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hl 2
      have hmul := mul_le_mul hsq1 hsq2 (sq_nonneg _) (Real.sqrt_nonneg _)
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hmul hCψ.le
    have he2 : Cψ * Real.sqrt ((A - 1 : ℕ) : ℝ) * (Real.log (2 * ((A - 1 : ℕ) : ℝ))) ^ 2 ≤
        Cψ * Real.sqrt (3 * K * (N : ℝ)) * (Real.log (6 * K * (N : ℝ))) ^ 2 := by
      have hl := Real.log_le_log (by linarith) (by linarith : 2 * ((A - 1 : ℕ) : ℝ) ≤ 6 * K * (N : ℝ))
      have hsq1 := Real.sqrt_le_sqrt hA1_le
      have hsq2 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hl 2
      have hmul := mul_le_mul hsq1 hsq2 (sq_nonneg _) (Real.sqrt_nonneg _)
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hmul hCψ.le
    have he3 : 2 * L * Real.log (B : ℝ) ≤ 2 * L * Real.log (3 * K * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hB_le) (by linarith)
    have hnn_term : 0 ≤ Real.sqrt (3 * K * (N : ℝ)) * (Real.log (6 * K * (N : ℝ))) ^ 2 := by positivity
    have h2C : 2 * Cψ * Real.sqrt (3 * K * (N : ℝ)) * (Real.log (6 * K * (N : ℝ))) ^ 2 ≤
        1000 * (Cψ + 1) * Real.sqrt (3 * K * (N : ℝ)) * (Real.log (6 * K * (N : ℝ))) ^ 2 := by
      rw [mul_assoc (2 * Cψ), mul_assoc (1000 * (Cψ + 1))]
      exact mul_le_mul_of_nonneg_right (by linarith) hnn_term
    have hlb' : ((B : ℝ) - (A : ℝ)) - 1 -
        Cψ * Real.sqrt (B : ℝ) * (Real.log (2 * (B : ℝ))) ^ 2 -
        Cψ * Real.sqrt ((A - 1 : ℕ) : ℝ) * (Real.log (2 * ((A - 1 : ℕ) : ℝ))) ^ 2 -
        2 * L * Real.log (B : ℝ) ≤
        ∑ n ∈ (Finset.Icc A B).filter (fun n => n.Coprime N), vonMangoldt n := hlb
    linarith [hsum_ge, hlb', hB_sub_A, he1, he2, he3, h2C, hS2_err]
  have hmain_re : ((u₂ - u₁) * c_len / 20) * (K / Real.log (Real.log L)) * (N : ℝ) ^ 2 ≤
      (star (S₁ 1) * S₂ 1).re := by
    rw [hS1_real, hS2_real, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    calc ((u₂ - u₁) * c_len / 20) * (K / Real.log (Real.log L)) * (N : ℝ) ^ 2
        = (((u₂ - u₁) / 2) * (N : ℝ)) * ((c_len / 10) * (K / Real.log (Real.log L)) * (N : ℝ)) := by ring
      _ ≤ _ := mul_le_mul hS1_lb hS2_lb (by positivity)
          (Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  -- Step 5: Non-principal bound on S₂(χ) for χ ≠ 1
  have hS2_np : ∀ χ : DirichletCharacter ℂ N, χ ≠ 1 →
      ‖S₂ χ‖ ≤ 640 * Cδ ^ 2 * Real.sqrt (K * (N : ℝ)) * L * (Real.log (Real.log L)) ^ 2 := by
    intro χ hχ
    have hN2_eq : ⌊Real.exp δ * x₂⌋₊ = N₂ := by
      dsimp [x₂, N₂]
      congr 1
      rw [show Real.exp δ * (K₂ * Real.exp (-δ) * (N : ℝ)) =
          K₂ * (Real.exp δ * Real.exp (-δ)) * (N : ℝ) by ring,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hx1_end_le : ⌊Real.exp δ * x₁⌋₊ ≤ N₂ := by
      rw [← hN2_eq]
      exact Nat.floor_mono (mul_le_mul_of_nonneg_left hx₁₂ (Real.exp_pos δ).le)
    have hS2_split : S₂ χ =
        (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x₂⌋₊,
          ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x₂)) : ℝ) : ℂ) * χ (n : ZMod N)) -
        (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x₁⌋₊,
          ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x₁)) : ℝ) : ℂ) * χ (n : ZMod N)) := by
      have hext1 : (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x₁⌋₊,
          ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x₁)) : ℝ) : ℂ) * χ (n : ZMod N)) =
          ∑ n ∈ Finset.Icc 1 N₂,
            ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x₁)) : ℝ) : ℂ) * χ (n : ZMod N) := by
        apply Finset.sum_subset
        · intro n hn; exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans hx1_end_le⟩
        · intro n hn hn'
          have hgt : ⌊Real.exp δ * x₁⌋₊ < n := by
            have := Finset.mem_Icc.mp hn
            simp only [Finset.mem_Icc, not_and, not_le] at hn'
            exact hn' this.1
          have hgtR : Real.exp δ * x₁ < (n : ℝ) := (Nat.floor_lt (by positivity)).mp hgt
          have hlog : δ ≤ Real.log ((n : ℝ) / x₁) := by
            have := Real.log_le_log (Real.exp_pos δ) ((le_div_iff₀ (by linarith)).mpr hgtR.le)
            rwa [Real.log_exp] at this
          rw [smoothPhi_eq_zero_of_ge hδ_pos hlog, mul_zero, Complex.ofReal_zero, zero_mul]
      rw [hN2_eq, hext1, ← Finset.sum_sub_distrib]
      symm
      dsimp only [S₂]
      have hsub_term : ∀ n : ℕ,
          ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x₂)) : ℝ) : ℂ) * χ (n : ZMod N) -
          ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x₁)) : ℝ) : ℂ) * χ (n : ZMod N) =
          ((vonMangoldt n * smoothBump x₁ x₂ δ n : ℝ) : ℂ) * χ (n : ZMod N) := fun n => by
        unfold smoothBump; push_cast; ring
      simp_rw [hsub_term]
      symm
      apply Finset.sum_subset
      · intro n hn
        exact Finset.mem_Icc.mpr ⟨le_trans hN₁_ge1 (Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2⟩
      · intro n hn hn'
        have hn_icc := Finset.mem_Icc.mp hn
        have hlt : n < N₁ := by
          by_contra hge
          exact hn' (Finset.mem_Icc.mpr ⟨not_lt.mp hge, hn_icc.2⟩)
        have hltR : (n : ℝ) < K₁ * (N : ℝ) := Nat.lt_ceil.mp hlt
        have hle_exp : (n : ℝ) ≤ Real.exp (-δ) * x₁ := by
          dsimp [x₁]
          rw [show Real.exp (-δ) * (K₁ * Real.exp δ * (N : ℝ)) =
              K₁ * (Real.exp (-δ) * Real.exp δ) * (N : ℝ) by ring,
            ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          exact hltR.le
        rw [smoothBump_eq_zero_of_lt (by linarith) hx₁₂ hn_icc.1 hle_exp, mul_zero,
          Complex.ofReal_zero, zero_mul]
    have hbd (x : ℝ) (hx2 : 2 ≤ x) (hx_ub : x ≤ 3 * K * (N : ℝ)) (hx_ex : Real.exp δ * x ≤ 3 * K * (N : ℝ)) :
        ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
          ((vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) * χ (n : ZMod N)‖ ≤
        320 * Cδ ^ 2 * Real.sqrt (K * (N : ℝ)) * L * (Real.log (Real.log L)) ^ 2 := by
      have h0 := nonprincipal_smooth_sum_bound hGRH (by omega : 2 ≤ N) χ hχ hx2 hδ_pos hδ_le_half
      have h1 : 80 * Real.sqrt x * (L + 8) / δ ^ 2 ≤
          80 * Real.sqrt (3 * K * (N : ℝ)) * (L + 8) * (Cδ * Real.log (Real.log L)) ^ 2 := by
        rw [div_eq_mul_inv, show (δ ^ 2)⁻¹ = (1 / δ) ^ 2 by rw [one_div, inv_pow]]
        have hsq : Real.sqrt x ≤ Real.sqrt (3 * K * (N : ℝ)) := Real.sqrt_le_sqrt hx_ub
        have hd2 : (1 / δ) ^ 2 ≤ (Cδ * Real.log (Real.log L)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hδ_inv_le 2
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num))
          (by linarith)) hd2 (by positivity) (by positivity)
      have h2 : 16 * (Real.log ((N : ℝ) * x / δ) + 4) ^ 2 +
          2 * L * Real.log (Real.exp δ * x) ≤
          80 * Real.sqrt (K * (N : ℝ)) * (L + 8) := by
        have harg : (N : ℝ) * x / δ ≤ (N : ℝ) * (3 * K * (N : ℝ)) * (Cδ * Real.log (Real.log L)) := by
          rw [div_eq_mul_inv, show δ⁻¹ = 1 / δ by rw [one_div]]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hx_ub hNpos.le) hδ_inv_le (by positivity) (by positivity)
        have hlog1 := Real.log_le_log (by positivity) harg
        have hlog1_nn : 0 ≤ Real.log ((N : ℝ) * x / δ) + 4 := by
          have h1 : (1 : ℝ) ≤ (N : ℝ) * x / δ := by
            rw [one_le_div hδ_pos]
            exact hδ_le_half.trans (by linarith [one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ N) (by linarith : (1 : ℝ) ≤ x)])
          linarith [Real.log_nonneg h1]
        have hsq1 := pow_le_pow_left₀ hlog1_nn (by linarith : Real.log ((N : ℝ) * x / δ) + 4 ≤
            Real.log ((N : ℝ) * (3 * K * (N : ℝ)) * (Cδ * Real.log (Real.log L))) + 4) 2
        have hlog2 := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hx_ex)
          (by linarith : (0 : ℝ) ≤ 2 * L)
        linarith [hnp_aux]
      have hsqrt3 : Real.sqrt (3 * K * (N : ℝ)) ≤ 2 * Real.sqrt (K * (N : ℝ)) := by
        rw [show 3 * K * (N : ℝ) = 3 * (K * (N : ℝ)) by ring, Real.sqrt_mul (by norm_num)]
        have h3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg (K * (N : ℝ)))
      have hL8 : L + 8 ≤ (3 / 2 : ℝ) * L := by linarith
      have hcomb1 : 80 * Real.sqrt (3 * K * (N : ℝ)) * (L + 8) * (Cδ * Real.log (Real.log L)) ^ 2 ≤
          240 * Cδ ^ 2 * Real.sqrt (K * (N : ℝ)) * L * (Real.log (Real.log L)) ^ 2 := by
        have ha : 80 * Real.sqrt (3 * K * (N : ℝ)) * (L + 8) ≤ 240 * Real.sqrt (K * (N : ℝ)) * L := by
          have hmul := mul_le_mul hsqrt3 hL8 (by linarith) (by positivity)
          have hm2 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 80)
          linarith
        have hb := mul_le_mul_of_nonneg_right ha (sq_nonneg (Cδ * Real.log (Real.log L)))
        linarith [show 240 * Real.sqrt (K * (N : ℝ)) * L * (Cδ * Real.log (Real.log L)) ^ 2 =
          240 * Cδ ^ 2 * Real.sqrt (K * (N : ℝ)) * L * (Real.log (Real.log L)) ^ 2 by ring]
      have hcomb2 : 80 * Real.sqrt (K * (N : ℝ)) * (L + 8) ≤
          80 * Cδ ^ 2 * Real.sqrt (K * (N : ℝ)) * L * (Real.log (Real.log L)) ^ 2 := by
        have hcd : (2 : ℝ) ≤ Cδ * Real.log (Real.log L) := by
          calc (2 : ℝ) ≤ 4 * 2 := by norm_num
            _ ≤ Cδ * Real.log (Real.log L) := mul_le_mul hCδ_ge4 hll2 (by norm_num) hCδ_pos.le
        have hsq_ge : (2 : ℝ) ≤ (Cδ * Real.log (Real.log L)) ^ 2 := by
          calc (2 : ℝ) ≤ 2 ^ 2 := by norm_num
            _ ≤ (Cδ * Real.log (Real.log L)) ^ 2 := pow_le_pow_left₀ (by norm_num) hcd 2
        have h1' : 80 * Real.sqrt (K * (N : ℝ)) * (L + 8) ≤ 120 * Real.sqrt (K * (N : ℝ)) * L :=
          (mul_le_mul_of_nonneg_left hL8 (by positivity)).trans_eq (by ring)
        have h2' : 120 * Real.sqrt (K * (N : ℝ)) * L ≤
            80 * Real.sqrt (K * (N : ℝ)) * L * (Cδ * Real.log (Real.log L)) ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hsq_ge (by positivity : 0 ≤ 80 * Real.sqrt (K * (N : ℝ)) * L)
          linarith [show 80 * Real.sqrt (K * (N : ℝ)) * L * 2 = 160 * Real.sqrt (K * (N : ℝ)) * L by ring,
            show (0 : ℝ) ≤ 40 * Real.sqrt (K * (N : ℝ)) * L by positivity]
        linarith [show 80 * Real.sqrt (K * (N : ℝ)) * L * (Cδ * Real.log (Real.log L)) ^ 2 =
          80 * Cδ ^ 2 * Real.sqrt (K * (N : ℝ)) * L * (Real.log (Real.log L)) ^ 2 by ring]
      linarith
    have hx2_ex : Real.exp δ * x₂ ≤ 3 * K * (N : ℝ) := by
      dsimp [x₂]
      rw [show Real.exp δ * (K₂ * Real.exp (-δ) * (N : ℝ)) =
          K₂ * (Real.exp δ * Real.exp (-δ)) * (N : ℝ) by ring,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      exact mul_le_mul_of_nonneg_right hK₂ hNpos.le
    have hx1_ex : Real.exp δ * x₁ ≤ 3 * K * (N : ℝ) :=
      (mul_le_mul_of_nonneg_left hx₁₂ (Real.exp_pos δ).le).trans hx2_ex
    rw [hS2_split]
    exact (norm_sub_le _ _).trans (by
      linarith [hbd x₂ hx₂_ge2 hx₂_le hx2_ex, hbd x₁ hx₁_ge2 hx₁_le hx1_ex])
  -- Step 6: Cauchy-Schwarz on non-principal sum
  have hpsi_ub : (∑ m ∈ Finset.Icc 1 N, vonMangoldt m) ≤ 2 * (N : ℝ) := by
    have h1 := (abs_sub_le_iff.mp (hψ N (by omega))).1
    linarith [hpsiN]
  have hpars : (∑ χ : DirichletCharacter ℂ N, ‖S₁ χ‖ ^ 2) ≤
      (N.totient : ℝ) * (2 * (N : ℝ) * L) := by
    have h0 := short_parseval_bound (by omega : 1 ≤ M₁) hM₂_ltN
    calc _ ≤ (N.totient : ℝ) * L * (∑ m ∈ Finset.Icc 1 N, vonMangoldt m) := h0
      _ ≤ (N.totient : ℝ) * L * (2 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hpsi_ub (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      _ = (N.totient : ℝ) * (2 * (N : ℝ) * L) := by ring
  have hS1_l1 : (∑ χ : DirichletCharacter ℂ N, ‖S₁ χ‖) ≤
      (N.totient : ℝ) * Real.sqrt (2 * (N : ℝ) * L) := by
    have hcard : (Finset.univ : Finset (DirichletCharacter ℂ N)).card = N.totient := by
      rw [Finset.card_univ]
      simpa only [Nat.card_eq_fintype_card] using
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ N
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (DirichletCharacter ℂ N))
      (fun _ => (1 : ℝ)) (fun χ => ‖S₁ χ‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hcs
    have hsq : (∑ χ : DirichletCharacter ℂ N, ‖S₁ χ‖) ^ 2 ≤
        ((N.totient : ℝ) * Real.sqrt (2 * (N : ℝ) * L)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc _ ≤ (N.totient : ℝ) * ∑ χ : DirichletCharacter ℂ N, ‖S₁ χ‖ ^ 2 := hcs
        _ ≤ (N.totient : ℝ) * ((N.totient : ℝ) * (2 * (N : ℝ) * L)) :=
            mul_le_mul_of_nonneg_left hpars (Nat.cast_nonneg _)
        _ = (N.totient : ℝ) ^ 2 * (2 * (N : ℝ) * L) := by ring
    exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).mp hsq
  have hnp_err : ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ N),
      χ (-1 : ZMod N) * star (S₁ χ) * S₂ χ‖ ≤
      ((u₂ - u₁) * c_len / 40) * (K / Real.log (Real.log L)) * (N : ℝ) ^ 2 := by
    set B₂ : ℝ := 640 * Cδ ^ 2 * Real.sqrt (K * (N : ℝ)) * L * (Real.log (Real.log L)) ^ 2
    have hB₂_nn : 0 ≤ B₂ := by dsimp [B₂]; positivity
    have h1 : ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ N),
        χ (-1 : ZMod N) * star (S₁ χ) * S₂ χ‖ ≤
        B₂ * ∑ χ : DirichletCharacter ℂ N, ‖S₁ χ‖ := by
      calc _ ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ N),
              ‖χ (-1 : ZMod N) * star (S₁ χ) * S₂ χ‖ := norm_sum_le _ _
        _ ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ N), B₂ * ‖S₁ χ‖ := by
            apply Finset.sum_le_sum; intro χ hχ
            have hne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
            rw [norm_mul, norm_mul, norm_star]
            have h1' : ‖χ (-1 : ZMod N)‖ ≤ 1 := norm_dirichletChar_le_one χ _
            have h2' : ‖S₂ χ‖ ≤ B₂ := hS2_np χ hne
            calc ‖χ (-1 : ZMod N)‖ * ‖S₁ χ‖ * ‖S₂ χ‖
                ≤ 1 * ‖S₁ χ‖ * B₂ :=
                  mul_le_mul (mul_le_mul_of_nonneg_right h1' (norm_nonneg _)) h2'
                    (norm_nonneg _) (by positivity)
              _ = B₂ * ‖S₁ χ‖ := by ring
        _ ≤ ∑ χ : DirichletCharacter ℂ N, B₂ * ‖S₁ χ‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
              mul_nonneg hB₂_nn (norm_nonneg _)
        _ = B₂ * ∑ χ : DirichletCharacter ℂ N, ‖S₁ χ‖ := (Finset.mul_sum _ _ _).symm
    have htot_leN : (N.totient : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.totient_le N
    have hsqrt_prod : Real.sqrt (K * (N : ℝ)) * Real.sqrt (2 * (N : ℝ) * L) =
        Real.sqrt 2 * Real.sqrt K * Real.sqrt L * (N : ℝ) := by
      rw [Real.sqrt_mul hKpos.le, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * N),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      calc Real.sqrt K * Real.sqrt (N : ℝ) * (Real.sqrt 2 * Real.sqrt (N : ℝ) * Real.sqrt L)
          = Real.sqrt 2 * Real.sqrt K * Real.sqrt L * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
        _ = Real.sqrt 2 * Real.sqrt K * Real.sqrt L * (N : ℝ) := by rw [Real.mul_self_sqrt hNpos.le]
    have h2 : B₂ * ((N.totient : ℝ) * Real.sqrt (2 * (N : ℝ) * L)) ≤
        1500 * Cδ ^ 2 * Real.sqrt K * L ^ (3 / 2 : ℝ) * (Real.log (Real.log L)) ^ 2 * (N : ℝ) ^ 2 := by
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hL32 : L * Real.sqrt L = L ^ (3 / 2 : ℝ) := by
        calc L * Real.sqrt L = L ^ (1 : ℝ) * L ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
          _ = L ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add (by linarith) _ _).symm
          _ = L ^ (3 / 2 : ℝ) := by norm_num
      calc B₂ * ((N.totient : ℝ) * Real.sqrt (2 * (N : ℝ) * L))
          ≤ B₂ * ((N : ℝ) * Real.sqrt (2 * (N : ℝ) * L)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htot_leN (Real.sqrt_nonneg _)) hB₂_nn
        _ = 640 * Cδ ^ 2 * (Real.sqrt (K * (N : ℝ)) * Real.sqrt (2 * (N : ℝ) * L)) *
              L * (Real.log (Real.log L)) ^ 2 * (N : ℝ) := by dsimp [B₂]; ring
        _ = 640 * Real.sqrt 2 * Cδ ^ 2 * Real.sqrt K * (L * Real.sqrt L) *
              (Real.log (Real.log L)) ^ 2 * (N : ℝ) ^ 2 := by rw [hsqrt_prod]; ring
        _ = 640 * Real.sqrt 2 * Cδ ^ 2 * Real.sqrt K * L ^ (3 / 2 : ℝ) *
              (Real.log (Real.log L)) ^ 2 * (N : ℝ) ^ 2 := by rw [hL32]
        _ ≤ 1500 * Cδ ^ 2 * Real.sqrt K * L ^ (3 / 2 : ℝ) *
              (Real.log (Real.log L)) ^ 2 * (N : ℝ) ^ 2 := by
            have h640 : 640 * Real.sqrt 2 ≤ 1500 := by linarith
            have hnn : 0 ≤ Cδ ^ 2 * Real.sqrt K * L ^ (3 / 2 : ℝ) *
                (Real.log (Real.log L)) ^ 2 * (N : ℝ) ^ 2 := by positivity
            have hm := mul_le_mul_of_nonneg_right h640 hnn
            linarith
    have hKL_id : Real.sqrt K * L ^ (3 / 2 : ℝ) * L ^ (1 / 200 : ℝ) = K := by
      dsimp [K]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith),
        ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
      norm_num
    have hll_le : Real.log (Real.log L) ≤ Real.log L :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hcube : (Real.log (Real.log L)) ^ 3 ≤ (Real.log L) ^ 3 :=
      pow_le_pow_left₀ (by linarith) hll_le 3
    have h3 : 1500 * Cδ ^ 2 * Real.sqrt K * L ^ (3 / 2 : ℝ) * (Real.log (Real.log L)) ^ 2 * (N : ℝ) ^ 2 ≤
        ((u₂ - u₁) * c_len / 40) * (K / Real.log (Real.log L)) * (N : ℝ) ^ 2 := by
      have hdom' : 1500 * Cδ ^ 2 * (Real.log (Real.log L)) ^ 3 ≤
          ((u₂ - u₁) * c_len / 40) * L ^ (1 / 200 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hcube (by positivity : 0 ≤ 1500 * Cδ ^ 2)
        linarith [hdom]
      have hmul := mul_le_mul_of_nonneg_right hdom'
        (by positivity : 0 ≤ Real.sqrt K * L ^ (3 / 2 : ℝ) * (N : ℝ) ^ 2)
      have hlhs : 1500 * Cδ ^ 2 * (Real.log (Real.log L)) ^ 3 *
          (Real.sqrt K * L ^ (3 / 2 : ℝ) * (N : ℝ) ^ 2) =
          (1500 * Cδ ^ 2 * Real.sqrt K * L ^ (3 / 2 : ℝ) * (Real.log (Real.log L)) ^ 2 * (N : ℝ) ^ 2) *
            Real.log (Real.log L) := by ring
      have hrhs : ((u₂ - u₁) * c_len / 40) * L ^ (1 / 200 : ℝ) *
          (Real.sqrt K * L ^ (3 / 2 : ℝ) * (N : ℝ) ^ 2) =
          ((u₂ - u₁) * c_len / 40) * K * (N : ℝ) ^ 2 := by
        calc _ = ((u₂ - u₁) * c_len / 40) * (Real.sqrt K * L ^ (3 / 2 : ℝ) * L ^ (1 / 200 : ℝ)) * (N : ℝ) ^ 2 := by ring
          _ = ((u₂ - u₁) * c_len / 40) * K * (N : ℝ) ^ 2 := by rw [hKL_id]
      rw [hlhs, hrhs] at hmul
      have := (le_div_iff₀ (by linarith : 0 < Real.log (Real.log L))).mpr hmul
      refine this.trans_eq ?_; ring
    calc _ ≤ B₂ * ∑ χ : DirichletCharacter ℂ N, ‖S₁ χ‖ := h1
      _ ≤ B₂ * ((N.totient : ℝ) * Real.sqrt (2 * (N : ℝ) * L)) :=
          mul_le_mul_of_nonneg_left hS1_l1 hB₂_nn
      _ ≤ _ := h2.trans h3
  -- Step 7: Combine main term minus error and divide by N^2
  have htot_lb : ((u₂ - u₁) * c_len / 40) * (K / Real.log (Real.log L)) * (N : ℝ) ^ 2 ≤
      (N.totient : ℝ) *
        ∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
          if (m * n).Coprime N ∧ N ∣ m + n then
            vonMangoldt m * vonMangoldt n * smoothBump x₁ x₂ δ n
          else 0 := by
    rw [hortho, hsplit_chi, Complex.add_re]
    have habs : |(∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ N),
        χ (-1 : ZMod N) * star (S₁ χ) * S₂ χ).re| ≤
        ((u₂ - u₁) * c_len / 40) * (K / Real.log (Real.log L)) * (N : ℝ) ^ 2 :=
      (Complex.abs_re_le_norm _).trans hnp_err
    linarith [hmain_re, (abs_le.mp habs).1]
  have hfinal : c₃ * K / Real.log (Real.log L) ≤
      (N.totient : ℝ) / (N : ℝ) ^ 2 *
        (∑ m ∈ Finset.Icc M₁ M₂, ∑ n ∈ Finset.Icc N₁ N₂,
          if (m * n).Coprime N ∧ N ∣ m + n then
            vonMangoldt m * vonMangoldt n * smoothBump x₁ x₂ δ n
          else 0) := by
    conv_rhs => rw [div_mul_eq_mul_div]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)]
    calc c₃ * K / Real.log (Real.log L) * (N : ℝ) ^ 2
        ≤ ((u₂ - u₁) * c_len / 40) * (K / Real.log (Real.log L)) * (N : ℝ) ^ 2 := by
          have : 0 ≤ (u₂ - u₁) * c_len * (K / Real.log (Real.log L)) * (N : ℝ) ^ 2 := by positivity
          linarith [show c₃ * K / Real.log (Real.log L) * (N : ℝ) ^ 2 =
            ((u₂ - u₁) * c_len / 80) * (K / Real.log (Real.log L)) * (N : ℝ) ^ 2 by dsimp [c₃]; ring]
      _ ≤ _ := htot_lb
  exact hfinal.trans (mul_le_mul_of_nonneg_left hsmooth_le (by positivity))

end FixedEvenBesselMargin
