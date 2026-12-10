import Conjectures.Goldbach.F2tExp2ApBdhChowla.Part30b3Step2TDualGramFq

-- Ported from Char2Chowla.Part30bUniformMovingShiftFq (§5-§7).

namespace GoldbachF2tExp2BdhAux.Part30b

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part1
open GoldbachF2tExp2CorrAux.Part27a1
open GoldbachF2tExp2CorrAux.Part27a2A
open GoldbachF2tExp2CorrAux.Part27a2B
open GoldbachF2tExp2CorrAux.Part27a3A
open GoldbachF2tExp2CorrAux.Part27a3B
open GoldbachF2tExp2CorrAux.Part27b1A
open GoldbachF2tExp2CorrAux.Part27b1
open GoldbachF2tExp2CorrAux.Part27b2A
open GoldbachF2tExp2CorrAux.Part27b2C
open GoldbachF2tExp2CorrAux.Part27b2CS
open GoldbachF2tExp2CorrAux.Part27b2D
open GoldbachF2tExp2CorrAux.Part29a
open GoldbachF2tExp2CorrAux.Part29b
open GoldbachF2tExp2CorrAux.Part29c1
open GoldbachF2tExp2CorrAux.Part29d
open GoldbachF2tExp2BdhAux.Part30a
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §5. Shift-Independent Large-`m` Parameters, Bad-Set Densities & Quadrant Assembly -/

private theorem one_le_log_of_three_le_30b {m : ℕ} (hm : 3 ≤ m) : (1 : ℝ) ≤ Real.log (m : ℝ) := by
  have hexp : Real.exp 1 ≤ (m : ℝ) := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h2 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have := Real.log_le_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at this

private theorem log_le_four_rpow_quarter_30b {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)).trans (by linarith)
  rw [Real.log_rpow hx] at h1; linarith

private theorem exists_pow_le_exp_linear_30b (a : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m → (m : ℝ) ^ a ≤ Real.exp (c * (m : ℝ)) := by
  set M₀ : ℕ := max 1 (Nat.ceil (((a + 1).factorial : ℝ) / c ^ (a + 1)))
  refine ⟨M₀, le_max_left _ _, fun m hm => ?_⟩
  have hexp : (c * (m : ℝ)) ^ (a + 1) / ((a + 1).factorial : ℝ) ≤ Real.exp (c * (m : ℝ)) :=
    Real.pow_div_factorial_le_exp (c * (m : ℝ)) (by positivity) (a + 1)
  have hm_ge : (((a + 1).factorial : ℝ) / c ^ (a + 1)) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
  have hm_ge' : ((a + 1).factorial : ℝ) ≤ c ^ (a + 1) * (m : ℝ) := by
    rwa [div_le_iff₀ (pow_pos hc (a + 1)), mul_comm] at hm_ge
  have hle : (m : ℝ) ^ a ≤ (c * (m : ℝ)) ^ (a + 1) / ((a + 1).factorial : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((a + 1).factorial : ℝ)), mul_pow, pow_succ]
    calc (m : ℝ) ^ a * ((a + 1).factorial : ℝ)
        ≤ (m : ℝ) ^ a * (c ^ (a + 1) * (m : ℝ)) := mul_le_mul_of_nonneg_left hm_ge' (by positivity)
      _ = c ^ (a + 1) * ((m : ℝ) ^ a * (m : ℝ)) := by ring
  exact hle.trans hexp

private theorem ceil_E_log_inv_le_30b {E m : ℕ} (hm : 1 ≤ m) :
    let j := Nat.ceil ((E : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))
    (qK K : ℝ) ^ (-(j : ℤ)) ≤ (m : ℝ) ^ (-(E : ℤ)) := by
  intro j
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  refine inv_anti₀ (pow_pos hm_pos E) ?_
  have hce : (E : ℝ) * Real.log (m : ℝ) ≤ (j : ℝ) * Real.log (qK K : ℝ) := by
    have := Nat.le_ceil ((E : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))
    rwa [div_le_iff₀ hlogq] at this
  rw [← Real.exp_log (pow_pos hm_pos E), ← Real.exp_log (pow_pos hqpos j), Real.log_pow, Real.log_pow]
  exact Real.exp_le_exp.mpr hce

/-- **Shift-independent** large-`m` parameter package depending ONLY on `(K, L, m)` (zero `h` dependence!). -/
structure UnifExp2LargeMParams (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (L m : ℕ) where
  κ₀ : ℕ
  j₁ : ℕ
  j₂ : ℕ
  hstar : ℕ
  D₀1 : ℕ
  D₀2 : ℕ
  hκ1 : 1 ≤ κ₀
  hj1_1 : 1 ≤ j₁
  hj2_1 : 1 ≤ j₂
  hm49 : 49 ≤ m
  hm_box48 : 48 + 2 * κ₀ ≤ m
  h2κ_le : 2 * κ₀ ≤ m / 2
  hK1_le : 2 * (2 * κ₀ + j₁) + 2 ≤ m
  hK2_le : 2 * (2 * κ₀ + j₂) + 2 ≤ m
  hR1 : 1 + L * hstar + L * D₀1 ≤ (m - 2 * κ₀) / 6
  hR2 : 1 + L ^ 2 * κ₀ + 2 * L * hstar + 2 * L * D₀2 ≤ (m - 2 * κ₀) / 6
  hpack1 : (2 * L + 1) * (2 * κ₀ + j₁) ≤ m
  hpack2 : (4 * L + 1) * (2 * κ₀ + j₂) ≤ m
  hqκ : (qK K : ℝ) ^ (-(κ₀ : ℤ)) ≤ 1 / (m : ℝ) ^ 4
  hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ))
  hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ))
  hqhst : (qK K : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2
  hrk1 : (qK K : ℝ) ^ (-(1 / (2 * (vdcExpThreshold (2 * L) 3 : ℝ))) * (D₀1 : ℝ)) *
    Real.exp ((j₁ : ℝ) * (qK K : ℝ) ^ ((1 / (2 * (vdcExpThreshold (2 * L) 3 : ℝ))) * (j₁ : ℝ))) ≤
    1 / (m : ℝ)
  hrk2 : (qK K : ℝ) ^ (-(1 / (2 * (vdcExpThreshold (4 * L) 4 : ℝ))) * (D₀2 : ℝ)) *
    Real.exp ((j₂ : ℝ) * (qK K : ℝ) ^ ((1 / (2 * (vdcExpThreshold (4 * L) 4 : ℝ))) * (j₂ : ℝ))) ≤
    1 / (m : ℝ)
  hW16_1 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁
  hW16_2 : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂
  hqmb16_1 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤
    (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ))
  hqmb16_2 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤
    (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ))
  hκ_log : (κ₀ : ℝ) ≤ (4 / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ)
  hj1_log : (j₁ : ℝ) ≤ ((vdcExpThreshold (2 * L) 3 : ℝ) / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ)
  hj2_log : (j₂ : ℝ) ≤ ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ)

/-- **Shift-independent asymptotic parameter existence**:
`M₀(K, L) ≥ 100` depends ONLY on `(K, L)`, completely independent of `h`! -/
theorem exists_unif_exp2_large_m_params {L : ℕ} (hL : 1 ≤ L) :
    ∃ M₀ : ℕ, 100 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m → Nonempty (UnifExp2LargeMParams K L m) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  set E₁ := vdcExpThreshold (2 * L) 3
  set E₂ := vdcExpThreshold (4 * L) 4
  have hE1_pos : 1 ≤ E₁ := by unfold E₁ vdcExpThreshold; omega
  have hE2_pos : 1 ≤ E₂ := by unfold E₂ vdcExpThreshold; omega
  have hE1_le_E2 : E₁ ≤ E₂ := by
    unfold E₁ E₂ vdcExpThreshold
    have hpow : 2 ^ (3 * (2 * L) + 1) ≤ 2 ^ (3 * (4 * L) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨Mrk1, _, hrk1_spec⟩ := exists_rankin_regime0_threshold_K K E₁ L hE1_pos hL
  obtain ⟨Mrk2, _, hrk2_spec⟩ := exists_rankin_regime0_threshold_K K E₂ (2 * L) hE2_pos (by omega)
  obtain ⟨Mexp, _, hexp_spec⟩ := exists_pow_le_exp_linear_30b E₂ (c := Real.log (qK K : ℝ) / 36) (by positivity)
  set Clog : ℝ := 4 * ((E₂ : ℝ) / Real.log (qK K : ℝ) + 1)
  set Ch : ℝ := 4 * (4 / Real.log (qK K : ℝ) + 2)
  set K_lin : ℝ := (48 * ((4 * L + 1 : ℕ) : ℝ) + 48 * ((L ^ 2 : ℕ) : ℝ) + 48 * ((2 * L : ℕ) : ℝ)) *
    (3 * Clog + Ch)
  set M_W : ℕ := Nat.ceil (((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16)
  set M_sq : ℕ := Nat.ceil (K_lin ^ 2)
  set M₀ : ℕ := max 248 (max Mrk1 (max Mrk2 (max Mexp (max M_W M_sq))))
  refine ⟨M₀, by omega, fun m hm => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_30b (by omega)
  have hlog_q4 : Real.log (m : ℝ) ≤ 4 * (m : ℝ) ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter_30b hm_pos
  set κ₀ := Nat.ceil (4 * Real.log (m : ℝ) / Real.log (qK K : ℝ))
  set j₁ := Nat.ceil ((E₁ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))
  set j₂ := Nat.ceil ((E₂ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))
  set hstar := 4 * (Nat.ceil (Real.log (m : ℝ) / Real.log (qK K : ℝ)) + 1)
  set D₀1 := (m - 2 * κ₀) / (12 * L)
  set D₀2 := (m - 2 * κ₀) / (12 * (2 * L))
  have hκ1 : 1 ≤ κ₀ := Nat.ceil_pos.mpr (by positivity)
  have hj1_1 : 1 ≤ j₁ := Nat.ceil_pos.mpr (by positivity)
  have hj2_1 : 1 ≤ j₂ := Nat.ceil_pos.mpr (by positivity)
  have hκ_log : (κ₀ : ℝ) ≤ (4 / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ) := by
    have h1 : (κ₀ : ℝ) ≤ 4 * Real.log (m : ℝ) / Real.log (qK K : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 4 * Real.log (m : ℝ) / Real.log (qK K : ℝ) = (4 / Real.log (qK K : ℝ)) * Real.log (m : ℝ) := by ring
    nlinarith
  have hj1_log : (j₁ : ℝ) ≤ ((E₁ : ℝ) / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ) := by
    have h1 : (j₁ : ℝ) ≤ (E₁ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (E₁ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) = ((E₁ : ℝ) / Real.log (qK K : ℝ)) * Real.log (m : ℝ) := by ring
    nlinarith
  have hj2_log : (j₂ : ℝ) ≤ ((E₂ : ℝ) / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ) := by
    have h1 : (j₂ : ℝ) ≤ (E₂ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (E₂ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) = ((E₂ : ℝ) / Real.log (qK K : ℝ)) * Real.log (m : ℝ) := by ring
    nlinarith
  have hκ_le_j2 : κ₀ ≤ j₂ := Nat.ceil_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 4 ≤ E₂ by unfold E₂ vdcExpThreshold; omega)) (by positivity)) hlogq.le)
  have hj1_le_j2 : j₁ ≤ j₂ := Nat.ceil_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hE1_le_E2) (by positivity)) hlogq.le)
  have hj2_m14 : (j₂ : ℝ) ≤ Clog * (m : ℝ) ^ (1 / 4 : ℝ) := by
    calc (j₂ : ℝ) ≤ ((E₂ : ℝ) / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ) := hj2_log
      _ ≤ ((E₂ : ℝ) / Real.log (qK K : ℝ) + 1) * (4 * (m : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_q4 (by positivity)
      _ = Clog * (m : ℝ) ^ (1 / 4 : ℝ) := by dsimp only [Clog]; ring
  have hst_m14 : (hstar : ℝ) ≤ Ch * (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (Nat.ceil (Real.log (m : ℝ) / Real.log (qK K : ℝ)) : ℝ) ≤ Real.log (m : ℝ) / Real.log (qK K : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : Real.log (m : ℝ) / Real.log (qK K : ℝ) ≤ (4 / Real.log (qK K : ℝ)) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlogq]; linarith
    have hm14_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
    dsimp only [hstar, Ch]; push_cast; nlinarith
  have hKlin_root : K_lin ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : K_lin ^ 2 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show M_sq ≤ m by omega))
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_sq (by dsimp only [K_lin, Clog, Ch]; positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hm34 : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) ≤ (m : ℝ) := by
    rw [← Real.rpow_add hm_pos]
    exact (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1 / 2 : ℝ) + 1 / 4 ≤ 1)).trans_eq (Real.rpow_one _)
  have hbig_bound : 48 * ((((4 * L + 1) * (2 * κ₀ + j₂) : ℕ) : ℝ) +
      ((L ^ 2 * κ₀ : ℕ) : ℝ) + ((2 * L * hstar : ℕ) : ℝ)) ≤ (m : ℝ) := by
    have h2κj : ((2 * κ₀ + j₂ : ℕ) : ℝ) ≤ (3 * Clog + Ch) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have hκ_r : (κ₀ : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hκ_le_j2
      have hCh_nn : 0 ≤ Ch * (m : ℝ) ^ (1 / 4 : ℝ) := by dsimp only [Ch]; positivity
      push_cast; linarith
    have hκ_r : (κ₀ : ℝ) ≤ (3 * Clog + Ch) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have : (κ₀ : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hκ_le_j2
      have hCh_nn : 0 ≤ Ch * (m : ℝ) ^ (1 / 4 : ℝ) := by dsimp only [Ch]; positivity
      have hCl_nn : 0 ≤ Clog * (m : ℝ) ^ (1 / 4 : ℝ) := by dsimp only [Clog]; positivity
      linarith
    have hst_r : (hstar : ℝ) ≤ (3 * Clog + Ch) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have hCl_nn : 0 ≤ Clog * (m : ℝ) ^ (1 / 4 : ℝ) := by dsimp only [Clog]; positivity
      linarith
    have hA : (((4 * L + 1) * (2 * κ₀ + j₂) : ℕ) : ℝ) ≤
        ((4 * L + 1 : ℕ) : ℝ) * ((3 * Clog + Ch) * (m : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h2κj (Nat.cast_nonneg _)
    have hB : ((L ^ 2 * κ₀ : ℕ) : ℝ) ≤ ((L ^ 2 : ℕ) : ℝ) * ((3 * Clog + Ch) * (m : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hκ_r (Nat.cast_nonneg _)
    have hC : ((2 * L * hstar : ℕ) : ℝ) ≤ ((2 * L : ℕ) : ℝ) * ((3 * Clog + Ch) * (m : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hst_r (Nat.cast_nonneg _)
    have hsum3 : 48 * ((((4 * L + 1) * (2 * κ₀ + j₂) : ℕ) : ℝ) + ((L ^ 2 * κ₀ : ℕ) : ℝ) +
        ((2 * L * hstar : ℕ) : ℝ)) ≤ K_lin * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have h3 := add_le_add (add_le_add hA hB) hC
      have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 48)
      refine h4.trans_eq ?_; dsimp only [K_lin]; ring
    exact hsum3.trans ((mul_le_mul_of_nonneg_right hKlin_root (by positivity)).trans hm34)
  have hbig_nat : 48 * ((4 * L + 1) * (2 * κ₀ + j₂) + L ^ 2 * κ₀ + 2 * L * hstar) ≤ m := by
    exact_mod_cast (by push_cast at hbig_bound ⊢; exact hbig_bound :
      ((48 * ((4 * L + 1) * (2 * κ₀ + j₂) + L ^ 2 * κ₀ + 2 * L * hstar) : ℕ) : ℝ) ≤ (m : ℝ))
  have h2κj2_48 : 48 * (2 * κ₀ + j₂) ≤ m := by
    have : 2 * κ₀ + j₂ ≤ (4 * L + 1) * (2 * κ₀ + j₂) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hmb_ge : m / 2 ≤ m - 2 * κ₀ := by omega
  have hD01_le : 12 * (L * D₀1) ≤ m - 2 * κ₀ := by rw [← mul_assoc]; exact Nat.mul_div_le (m - 2 * κ₀) (12 * L)
  have hD02_le : 12 * (2 * L * D₀2) ≤ m - 2 * κ₀ := by rw [← mul_assoc]; exact Nat.mul_div_le (m - 2 * κ₀) (12 * (2 * L))
  have hqκ : (qK K : ℝ) ^ (-(κ₀ : ℤ)) ≤ 1 / (m : ℝ) ^ 4 := by
    have h1 := ceil_E_log_inv_le_30b (K := K) (E := 4) (m := m) (by omega)
    rwa [show ((4 : ℕ) : ℤ) = 4 from rfl, zpow_neg, zpow_ofNat, ← one_div] at h1
  have hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E₁ : ℤ)) := ceil_E_log_inv_le_30b (K := K) (E := E₁) (m := m) (by omega)
  have hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) := ceil_E_log_inv_le_30b (K := K) (E := E₂) (m := m) (by omega)
  have hqhst : (qK K : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2 := by
    rw [neg_div, Real.rpow_neg hqpos.le, one_div]; refine inv_anti₀ (pow_pos hm_pos 2) ?_
    have hce : Real.log (m : ℝ) ≤ (Nat.ceil (Real.log (m : ℝ) / Real.log (qK K : ℝ)) : ℝ) * Real.log (qK K : ℝ) := by
      have := Nat.le_ceil (Real.log (m : ℝ) / Real.log (qK K : ℝ)); rwa [div_le_iff₀ hlogq] at this
    rw [← Real.exp_log (pow_pos hm_pos 2), Real.log_pow, Real.rpow_def_of_pos hqpos]
    refine Real.exp_le_exp.mpr ?_; dsimp only [hstar]; push_cast; nlinarith
  have hMW_le : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (show (M_W : ℝ) ≤ (m : ℝ) by exact_mod_cast (show M_W ≤ m by omega))
  have hW16_2 : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂ := by
    have h2 : (m : ℝ) ≤ (m : ℝ) ^ E₂ := le_self_pow₀ hm1 (by omega)
    have h3 : (m : ℝ) ^ E₂ ≤ (qK K : ℝ) ^ j₂ := by
      have hinv := hqj2; rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast] at hinv
      exact (inv_le_inv₀ (pow_pos hqpos j₂) (pow_pos hm_pos E₂)).mp hinv
    exact hMW_le.trans (h2.trans h3)
  have hW16_1 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁ := by
    have h0 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (Nat.cast_nonneg _)) 16
    have h2 : (m : ℝ) ≤ (m : ℝ) ^ E₁ := le_self_pow₀ hm1 (by omega)
    have h3 : (m : ℝ) ^ E₁ ≤ (qK K : ℝ) ^ j₁ := by
      have hinv := hqj1; rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast] at hinv
      exact (inv_le_inv₀ (pow_pos hqpos j₁) (pow_pos hm_pos E₁)).mp hinv
    exact h0.trans (hMW_le.trans (h2.trans h3))
  have hqmb16_2 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    refine inv_anti₀ (pow_pos hm_pos E₂) ?_
    have he := hexp_spec m (by omega)
    have hR : (m : ℝ) / 36 ≤ (((m - 2 * κ₀) / 16 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 36)]
      exact_mod_cast (by omega : m ≤ ((m - 2 * κ₀) / 16) * 36)
    refine he.trans ?_
    rw [← Real.exp_log (pow_pos hqpos _), Real.log_pow]
    exact Real.exp_le_exp.mpr (by
      have hrew : Real.log (qK K : ℝ) / 36 * (m : ℝ) = ((m : ℝ) / 36) * Real.log (qK K : ℝ) := by ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right hR hlogq.le)
  have hqmb16_1 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₁ : ℤ)) := by
    refine hqmb16_2.trans ?_
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hm_pos E₁) (pow_le_pow_right₀ hm1 hE1_le_E2)
  have hpack1 : (2 * L + 1) * (2 * κ₀ + j₁) ≤ m := by
    have h1 : (2 * L + 1) * (2 * κ₀ + j₁) ≤ (4 * L + 1) * (2 * κ₀ + j₂) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hR1 : 1 + L * hstar + L * D₀1 ≤ (m - 2 * κ₀) / 6 := by
    have hLh : L * hstar ≤ 2 * L * hstar := Nat.mul_le_mul_right hstar (by omega); omega
  have hR2 : 1 + L ^ 2 * κ₀ + 2 * L * hstar + 2 * L * D₀2 ≤ (m - 2 * κ₀) / 6 := by omega
  exact ⟨{
    κ₀ := κ₀, j₁ := j₁, j₂ := j₂, hstar := hstar, D₀1 := D₀1, D₀2 := D₀2,
    hκ1 := hκ1, hj1_1 := hj1_1, hj2_1 := hj2_1,
    hm49 := by omega, hm_box48 := by omega, h2κ_le := by omega,
    hK1_le := by omega, hK2_le := by omega,
    hR1 := hR1, hR2 := hR2, hpack1 := hpack1, hpack2 := by omega,
    hqκ := hqκ, hqj1 := hqj1, hqj2 := hqj2, hqhst := hqhst,
    hrk1 := hrk1_spec m (m - 2 * κ₀) (by omega) hmb_ge,
    hrk2 := hrk2_spec m (m - 2 * κ₀) (by omega) hmb_ge,
    hW16_1 := hW16_1, hW16_2 := hW16_2,
    hqmb16_1 := hqmb16_1, hqmb16_2 := hqmb16_2,
    hκ_log := hκ_log, hj1_log := hj1_log, hj2_log := hj2_log }⟩

/-- Shift-independent bad-set density constant depending ONLY on `(K, L)`. -/
private noncomputable def unifBadDensityConstK (K : Type*) [Field K] [Fintype K] [CharP K 2] (L : ℕ) : ℝ :=
  let Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
  let Cband : ℝ := 2 * (4 / Real.log (qK K : ℝ) + 1) +
    ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) + 4
  (L : ℝ) * (1 + Csqf + 1 + 10 * Cband) + (L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)

private theorem unifBadDensityConstK_pos {L : ℕ} (hL : 1 ≤ L) : 0 < unifBadDensityConstK K L := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  unfold unifBadDensityConstK; dsimp only; positivity

/-- Shift-independent `O_{K,L}((log m) / m)` density bounds for all four uniform bad sets. -/
private theorem unif_exp2_bad_densities_even_le {L m : ℕ} {h : Fin L → K[X]} (hL : 1 ≤ L)
    (P : UnifExp2LargeMParams K L m)
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree < m ∧ (split1K (h j)).natDegree < m) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let Cδ := unifBadDensityConstK K L
    ((((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun F₁ => isBadRowEvenUnifK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card : ℝ) /
        (qK K : ℝ) ^ m ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) ∧
    ((((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₀ => isBadColEvenUnifK h m P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card : ℝ) /
        (qK K : ℝ) ^ m ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  intro Cδ
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_30b (by have := P.hm49; omega)
  have h1m_le : 1 / (m : ℝ) ≤ Real.log (m : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right hlog1 hm_pos.le
  have h1m2_le : 1 / (m : ℝ) ^ 2 ≤ Real.log (m : ℝ) / (m : ℝ) :=
    (one_div_le_one_div_of_le hm_pos (by nlinarith)).trans h1m_le
  have h1m4_le : 1 / (m : ℝ) ^ 4 ≤ Real.log (m : ℝ) / (m : ℝ) :=
    (one_div_le_one_div_of_le hm_pos (le_self_pow₀ hm1R (by norm_num : 4 ≠ 0))).trans h1m_le
  have hm_mul_inv : ∀ E : ℕ, 2 ≤ E → (m : ℝ) * (m : ℝ) ^ (-(E : ℤ)) ≤ Real.log (m : ℝ) / (m : ℝ) := fun E hE => by
    rw [zpow_neg, zpow_natCast]
    have hpow : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ E := pow_le_pow_right₀ hm1R hE
    have h1 : (m : ℝ) * ((m : ℝ) ^ E)⁻¹ ≤ (m : ℝ) * ((m : ℝ) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hm_pos 2) hpow) hm_pos.le
    have h2 : (m : ℝ) * ((m : ℝ) ^ 2)⁻¹ = 1 / (m : ℝ) := by field_simp [hm_pos.ne']
    linarith
  have hE1_ge2 : 2 ≤ vdcExpThreshold (2 * L) 3 := by unfold vdcExpThreshold; omega
  have hE2_ge2 : 2 ≤ vdcExpThreshold (4 * L) 4 := by unfold vdcExpThreshold; omega
  have hE1_le_E2 : (vdcExpThreshold (2 * L) 3 : ℝ) ≤ (vdcExpThreshold (4 * L) 4 : ℝ) := by
    exact_mod_cast (show vdcExpThreshold (2 * L) 3 ≤ vdcExpThreshold (4 * L) 4 by
      unfold vdcExpThreshold
      have hpow : 2 ^ (3 * (2 * L) + 1) ≤ 2 ^ (3 * (4 * L) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
  set Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
  set Cband : ℝ := 2 * (4 / Real.log (qK K : ℝ) + 1) +
    ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) + 4
  have hCband_pos : 0 < Cband := by dsimp only [Cband]; positivity
  have h2κj1_le : (2 * P.κ₀ + P.j₁ + 4 : ℝ) ≤ Cband * Real.log (m : ℝ) := by
    have h1 := P.hκ_log; have h2 := P.hj1_log
    have h3 : ((vdcExpThreshold (2 * L) 3 : ℝ) / Real.log (qK K : ℝ) + 1) ≤
        ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) := add_le_add (div_le_div_of_nonneg_right hE1_le_E2 hlogq.le) le_rfl
    dsimp only [Cband]; nlinarith
  have h2κj2_le : (2 * P.κ₀ + P.j₂ + 4 : ℝ) ≤ Cband * Real.log (m : ℝ) := by
    have h1 := P.hκ_log; have h2 := P.hj2_log; dsimp only [Cband]; nlinarith
  have hα1_pos : (0 : ℝ) < 1 / (2 * (vdcExpThreshold (2 * L) 3 : ℝ)) := by
    have : 1 ≤ vdcExpThreshold (2 * L) 3 := by unfold vdcExpThreshold; omega
    positivity
  have hα2_pos : (0 : ℝ) < 1 / (2 * (vdcExpThreshold (4 * L) 4 : ℝ)) := by
    have : 1 ≤ vdcExpThreshold (4 * L) 4 := by unfold vdcExpThreshold; omega
    positivity
  have hband_div : ∀ (num den : ℕ), (num : ℝ) ≤ Cband * Real.log (m : ℝ) → m ≤ 5 * den → 1 ≤ den →
      (num : ℝ) / (den : ℝ) ≤ 5 * Cband * Real.log (m : ℝ) / (m : ℝ) := fun num den hnum hden hden1 => by
    have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast (by omega : 0 < den)
    rw [div_le_div_iff₀ hden_pos hm_pos]
    have hdenR : (m : ℝ) ≤ 5 * (den : ℝ) := by exact_mod_cast hden
    calc (num : ℝ) * (m : ℝ) ≤ (Cband * Real.log (m : ℝ)) * (5 * (den : ℝ)) :=
          mul_le_mul hnum hdenR hm_pos.le (by positivity)
      _ = 5 * Cband * Real.log (m : ℝ) * (den : ℝ) := by ring
  have hsqf_term : Csqf * (qK K : ℝ) ^ (-(P.hstar : ℝ) / 2) ≤ Csqf * Real.log (m : ℝ) / (m : ℝ) := by
    calc Csqf * (qK K : ℝ) ^ (-(P.hstar : ℝ) / 2) ≤ Csqf * (1 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left P.hqhst (sq_nonneg _)
      _ ≤ Csqf * (Real.log (m : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left h1m2_le (sq_nonneg _)
      _ = Csqf * Real.log (m : ℝ) / (m : ℝ) := by ring
  have hdeg_le : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree ≤ m :=
    fun j => ⟨le_of_lt (hdeg j).1, le_of_lt (hdeg j).2⟩
  have hE1 := P.hK1_le; have hE2 := P.hK2_le; have hm49 := P.hm49
  have hκ1 := P.hκ1; have hj1 := P.hj1_1; have hj2 := P.hj2_1
  constructor
  · -- Even Row
    have hsplit : (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun F₁ => isBadRowEvenUnifK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun F₁ => isBadShiftsDegLTK (fibreShiftsK h) m P.κ₀ P.j₁ P.hstar P.D₀1
            (m - (2 * P.κ₀ + P.j₁)) m ((m - (2 * P.κ₀ + P.j₁)) / 2) ((m + 1) / 2) F₁.1)).card : ℝ) / (qK K : ℝ) ^ m +
        (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card : ℝ) / (qK K : ℝ) ^ m := by
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hnat : ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun F₁ => isBadRowEvenUnifK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card ≤
          ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
            (fun F₁ => isBadShiftsDegLTK (fibreShiftsK h) m P.κ₀ P.j₁ P.hstar P.D₀1
              (m - (2 * P.κ₀ + P.j₁)) m ((m - (2 * P.κ₀ + P.j₁)) / 2) ((m + 1) / 2) F₁.1)).card +
          ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
            (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card := by
        refine (Finset.card_le_card (fun x hx => ?_)).trans (Finset.card_union_le _ _)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hx
      exact_mod_cast hnat
    have hpart1 : (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun F₁ => isBadShiftsDegLTK (fibreShiftsK h) m P.κ₀ P.j₁ P.hstar P.D₀1
          (m - (2 * P.κ₀ + P.j₁)) m ((m - (2 * P.κ₀ + P.j₁)) / 2) ((m + 1) / 2) F₁.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        (L : ℝ) * (1 + Csqf + 1 + 10 * Cband) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_isBadShiftsDegLTK (K := K) (D := m) (κ₀ := P.κ₀) (j₀ := P.j₁)
        (hstar := P.hstar) (D₀ := P.D₀1) (aTop := m - (2 * P.κ₀ + P.j₁)) (bTop := m)
        (aMid := (m - (2 * P.κ₀ + P.j₁)) / 2) (bMid := (m + 1) / 2) (U := fibreShiftsK h)
        (by omega) (fun v hv => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact (hdeg j).2)
        (by omega) (by omega) hα1_pos
      have htop_eq : (m + 1 - (m - (2 * P.κ₀ + P.j₁)) : ℕ) = 2 * P.κ₀ + P.j₁ + 1 := by omega
      rw [htop_eq] at hd
      have htop := hband_div (2 * P.κ₀ + P.j₁ + 1) (m - (2 * P.κ₀ + P.j₁)) (by push_cast; linarith) (by omega) (by omega)
      have hmid := hband_div ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₁)) / 2) ((m - (2 * P.κ₀ + P.j₁)) / 2)
        (by have : ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₁)) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₁ + 4 := by omega
            have hR : (((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₁)) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₁ + 4 : ℝ) := by exact_mod_cast this
            linarith) (by omega) (by omega)
      have hκt := P.hqκ.trans h1m4_le
      have hrkt := P.hrk1.trans h1m_le
      have hUle : ((fibreShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast fibreShiftsK_card_le h
      refine hd.trans ?_
      calc _ ≤ (L : ℝ) * (Real.log (m : ℝ) / (m : ℝ) + Csqf * Real.log (m : ℝ) / (m : ℝ) +
              Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
              5 * Cband * Real.log (m : ℝ) / (m : ℝ)) :=
            mul_le_mul hUle (by linarith [hsqf_term, hκt, hrkt, htop, hmid]) (by positivity) (by positivity)
        _ = _ := by ring
    have hpart2 : (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_exists_large_dvd_degreeLT (K := K) (D := m) (j₀ := P.j₁)
        (U := fibreShiftsK h) (B := badShiftPolyK h) (badShiftPolyK_monic h)
        (fun v hv => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact (hdeg j).2)
      have hUle : ((fibreShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast fibreShiftsK_card_le h
      have hBle : ((badShiftPolyK h).natDegree : ℝ) ≤ ((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ) := by
        exact_mod_cast badShiftPolyK_natDegree_le_of_deg_le hdeg_le
      have h1 : ((fibreShiftsK h).card : ℝ) * ((badShiftPolyK h).natDegree : ℝ) * (qK K : ℝ) ^ (-(P.j₁ : ℤ)) ≤
          (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ)) :=
        mul_le_mul (mul_le_mul hUle hBle (Nat.cast_nonneg _) (Nat.cast_nonneg _)) P.hqj1 (by positivity) (by positivity)
      have hcard_eq : ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card =
          ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
            (fun F => ∃ v ∈ fibreShiftsK h, ∃ P' ∈ irredSuppK (F.1 + v), P.j₁ < P'.natDegree ∧ P' ∣ badShiftPolyK h)).card := by
        congr 1; ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      rw [hcard_eq]
      refine hd.trans (h1.trans ?_)
      rw [show (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ)) =
          ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * ((m : ℝ) * (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ))) by ring]
      exact (mul_le_mul_of_nonneg_left (hm_mul_inv _ hE1_ge2) (by positivity)).trans_eq (by ring)
    exact hsplit.trans ((add_le_add hpart1 hpart2).trans_eq (by dsimp only [Cδ, unifBadDensityConstK, Csqf, Cband]; ring))
  · -- Even Col
    have hsplit : (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₀ => isBadColEvenUnifK h m P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        (((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₀ => isBadColEvenK h m P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card : ℝ) / (qK K : ℝ) ^ m +
        (((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card : ℝ) / (qK K : ℝ) ^ m := by
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hnat : ((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₀ => isBadColEvenUnifK h m P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card ≤
          ((Finset.univ : Finset (MonicDegK K m)).filter
            (fun F₀ => isBadColEvenK h m P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card +
          ((Finset.univ : Finset (MonicDegK K m)).filter
            (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card := by
        refine (Finset.card_le_card (fun x hx => ?_)).trans (Finset.card_union_le _ _)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hx
      exact_mod_cast hnat
    have hpart1 : (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₀ => isBadColEvenK h m P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        (L : ℝ) * (1 + Csqf + 1 + 10 * Cband) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_isBadPolyBandsK_monic (K := K) (d := m) (j₀ := P.j₂) (hstar := P.hstar) (D₀ := P.D₀2)
        (aTop := m - 1 - P.j₂) (bTop := m) (aMid := (m - 1 - P.j₂) / 2) (bMid := m / 2)
        (U := evenShiftsK h)
        (fun u hu => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; exact (hdeg j).1)
        (by omega) (by omega) hα2_pos
      have htop_eq : (m + 1 - (m - 1 - P.j₂) : ℕ) = P.j₂ + 2 := by omega
      rw [htop_eq] at hd
      have htop := hband_div (P.j₂ + 2) (m - 1 - P.j₂)
        (by push_cast; linarith [show (0 : ℝ) ≤ (P.κ₀ : ℝ) by positivity]) (by omega) (by omega)
      have hmid := hband_div (m / 2 + 1 - (m - 1 - P.j₂) / 2) ((m - 1 - P.j₂) / 2)
        (by have : (m / 2 + 1 - (m - 1 - P.j₂) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₂ + 4 := by omega
            have hR : ((m / 2 + 1 - (m - 1 - P.j₂) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₂ + 4 : ℝ) := by exact_mod_cast this
            linarith) (by omega) (by omega)
      have hrkt := P.hrk2.trans h1m_le
      have hUle : ((evenShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast evenShiftsK_card_le h
      refine hd.trans ?_
      calc _ ≤ (L : ℝ) * (0 + Csqf * Real.log (m : ℝ) / (m : ℝ) +
              Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
              5 * Cband * Real.log (m : ℝ) / (m : ℝ)) :=
            mul_le_mul hUle (by linarith [hsqf_term, hrkt, htop, hmid]) (by positivity) (by positivity)
        _ ≤ (L : ℝ) * (1 + Csqf + 1 + 10 * Cband) * Real.log (m : ℝ) / (m : ℝ) := by
            have hnn : 0 ≤ (L : ℝ) * Real.log (m : ℝ) / (m : ℝ) := by positivity
            have h_eq : (L : ℝ) * (0 + Csqf * Real.log (m : ℝ) / (m : ℝ) +
                Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
                5 * Cband * Real.log (m : ℝ) / (m : ℝ)) + (L : ℝ) * Real.log (m : ℝ) / (m : ℝ) =
                (L : ℝ) * (1 + Csqf + 1 + 10 * Cband) * Real.log (m : ℝ) / (m : ℝ) := by ring
            linarith
    have hpart2 : (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_exists_large_dvd_monic (K := K) (d := m) (j₀ := P.j₂)
        (U := uShiftsK h) (B := tdualBadShiftPolyK h) (tdualBadShiftPolyK_monic h)
        (fun u hu => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; exact (hdeg j).1)
      have hUle : ((uShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast uShiftsK_card_le h
      have hBle : ((tdualBadShiftPolyK h).natDegree : ℝ) ≤ ((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ) := by
        exact_mod_cast tdualBadShiftPolyK_natDegree_le_of_deg_le hdeg_le
      have h1 : ((uShiftsK h).card : ℝ) * ((tdualBadShiftPolyK h).natDegree : ℝ) * (qK K : ℝ) ^ (-(P.j₂ : ℤ)) ≤
          (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ)) :=
        mul_le_mul (mul_le_mul hUle hBle (Nat.cast_nonneg _) (Nat.cast_nonneg _)) P.hqj2 (by positivity) (by positivity)
      have hcard_eq : ((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card =
          ((Finset.univ : Finset (MonicDegK K m)).filter
            (fun M => ∃ v ∈ uShiftsK h, ∃ P' ∈ irredSuppK (M.1 + v), P.j₂ < P'.natDegree ∧ P' ∣ tdualBadShiftPolyK h)).card := by
        congr 1; ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      rw [hcard_eq]
      refine hd.trans (h1.trans ?_)
      rw [show (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ)) =
          ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * ((m : ℝ) * (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ))) by ring]
      exact (mul_le_mul_of_nonneg_left (hm_mul_inv _ hE2_ge2) (by positivity)).trans_eq (by ring)
    exact hsplit.trans ((add_le_add hpart1 hpart2).trans_eq (by dsimp only [Cδ, unifBadDensityConstK, Csqf, Cband]; ring))

private theorem unif_exp2_bad_densities_odd_le {L m : ℕ} {h : Fin L → K[X]} (hL : 1 ≤ L)
    (P : UnifExp2LargeMParams K L m)
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree < m) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    let Cδ := unifBadDensityConstK K L
    ((((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₁ => isBadRowOddUnifK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card : ℝ) /
        (qK K : ℝ) ^ m ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) ∧
    ((((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
        (fun F₀ => isBadColOddUnifK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card : ℝ) /
        (qK K : ℝ) ^ (m + 1) ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  intro Cδ
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_30b (by have := P.hm49; omega)
  have h1m_le : 1 / (m : ℝ) ≤ Real.log (m : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right hlog1 hm_pos.le
  have h1m2_le : 1 / (m : ℝ) ^ 2 ≤ Real.log (m : ℝ) / (m : ℝ) :=
    (one_div_le_one_div_of_le hm_pos (by nlinarith)).trans h1m_le
  have h1m4_le : 1 / (m : ℝ) ^ 4 ≤ Real.log (m : ℝ) / (m : ℝ) :=
    (one_div_le_one_div_of_le hm_pos (le_self_pow₀ hm1R (by norm_num : 4 ≠ 0))).trans h1m_le
  have hm_mul_inv : ∀ E : ℕ, 2 ≤ E → (m : ℝ) * (m : ℝ) ^ (-(E : ℤ)) ≤ Real.log (m : ℝ) / (m : ℝ) := fun E hE => by
    rw [zpow_neg, zpow_natCast]
    have hpow : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ E := pow_le_pow_right₀ hm1R hE
    have h1 : (m : ℝ) * ((m : ℝ) ^ E)⁻¹ ≤ (m : ℝ) * ((m : ℝ) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hm_pos 2) hpow) hm_pos.le
    have h2 : (m : ℝ) * ((m : ℝ) ^ 2)⁻¹ = 1 / (m : ℝ) := by field_simp [hm_pos.ne']
    linarith
  have hE1_ge2 : 2 ≤ vdcExpThreshold (2 * L) 3 := by unfold vdcExpThreshold; omega
  have hE2_ge2 : 2 ≤ vdcExpThreshold (4 * L) 4 := by unfold vdcExpThreshold; omega
  have hE1_le_E2 : (vdcExpThreshold (2 * L) 3 : ℝ) ≤ (vdcExpThreshold (4 * L) 4 : ℝ) := by
    exact_mod_cast (show vdcExpThreshold (2 * L) 3 ≤ vdcExpThreshold (4 * L) 4 by
      unfold vdcExpThreshold
      have hpow : 2 ^ (3 * (2 * L) + 1) ≤ 2 ^ (3 * (4 * L) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
  set Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
  set Cband : ℝ := 2 * (4 / Real.log (qK K : ℝ) + 1) +
    ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) + 4
  have hCband_pos : 0 < Cband := by dsimp only [Cband]; positivity
  have h2κj1_le : (2 * P.κ₀ + P.j₁ + 4 : ℝ) ≤ Cband * Real.log (m : ℝ) := by
    have h1 := P.hκ_log; have h2 := P.hj1_log
    have h3 : ((vdcExpThreshold (2 * L) 3 : ℝ) / Real.log (qK K : ℝ) + 1) ≤
        ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) := add_le_add (div_le_div_of_nonneg_right hE1_le_E2 hlogq.le) le_rfl
    dsimp only [Cband]; nlinarith
  have h2κj2_le : (2 * P.κ₀ + P.j₂ + 4 : ℝ) ≤ Cband * Real.log (m : ℝ) := by
    have h1 := P.hκ_log; have h2 := P.hj2_log; dsimp only [Cband]; nlinarith
  have hα1_pos : (0 : ℝ) < 1 / (2 * (vdcExpThreshold (2 * L) 3 : ℝ)) := by
    have : 1 ≤ vdcExpThreshold (2 * L) 3 := by unfold vdcExpThreshold; omega
    positivity
  have hα2_pos : (0 : ℝ) < 1 / (2 * (vdcExpThreshold (4 * L) 4 : ℝ)) := by
    have : 1 ≤ vdcExpThreshold (4 * L) 4 := by unfold vdcExpThreshold; omega
    positivity
  have hband_div : ∀ (num den : ℕ), (num : ℝ) ≤ Cband * Real.log (m : ℝ) → m ≤ 5 * den → 1 ≤ den →
      (num : ℝ) / (den : ℝ) ≤ 5 * Cband * Real.log (m : ℝ) / (m : ℝ) := fun num den hnum hden hden1 => by
    have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast (by omega : 0 < den)
    rw [div_le_div_iff₀ hden_pos hm_pos]
    have hdenR : (m : ℝ) ≤ 5 * (den : ℝ) := by exact_mod_cast hden
    calc (num : ℝ) * (m : ℝ) ≤ (Cband * Real.log (m : ℝ)) * (5 * (den : ℝ)) :=
          mul_le_mul hnum hdenR hm_pos.le (by positivity)
      _ = 5 * Cband * Real.log (m : ℝ) * (den : ℝ) := by ring
  have hsqf_term : Csqf * (qK K : ℝ) ^ (-(P.hstar : ℝ) / 2) ≤ Csqf * Real.log (m : ℝ) / (m : ℝ) := by
    calc Csqf * (qK K : ℝ) ^ (-(P.hstar : ℝ) / 2) ≤ Csqf * (1 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left P.hqhst (sq_nonneg _)
      _ ≤ Csqf * (Real.log (m : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left h1m2_le (sq_nonneg _)
      _ = Csqf * Real.log (m : ℝ) / (m : ℝ) := by ring
  have hdeg_le : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree ≤ m :=
    fun j => ⟨(hdeg j).1, le_of_lt (hdeg j).2⟩
  have hE1 := P.hK1_le; have hE2 := P.hK2_le; have hm49 := P.hm49
  have hκ1 := P.hκ1; have hj1 := P.hj1_1; have hj2 := P.hj2_1
  constructor
  · -- Odd Row
    have hsplit : (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₁ => isBadRowOddUnifK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        (((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₁ => isBadRowOddK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card : ℝ) / (qK K : ℝ) ^ m +
        (((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card : ℝ) / (qK K : ℝ) ^ m := by
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hnat : ((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₁ => isBadRowOddUnifK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card ≤
          ((Finset.univ : Finset (MonicDegK K m)).filter
            (fun F₁ => isBadRowOddK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card +
          ((Finset.univ : Finset (MonicDegK K m)).filter
            (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card := by
        refine (Finset.card_le_card (fun x hx => ?_)).trans (Finset.card_union_le _ _)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hx
      exact_mod_cast hnat
    have hpart1 : (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₁ => isBadRowOddK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        (L : ℝ) * (1 + Csqf + 1 + 10 * Cband) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_isBadPolyBandsK_monic (K := K) (d := m) (j₀ := P.j₁) (hstar := P.hstar) (D₀ := P.D₀1)
        (aTop := (m + 1) - P.j₁) (bTop := m) (aMid := ((m + 1) - P.j₁) / 2) (bMid := (m + 2) / 2)
        (U := fibreShiftsK h)
        (fun v hv => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact (hdeg j).2)
        (by omega) (by omega) hα1_pos
      have htop_eq : (m + 1 - ((m + 1) - P.j₁) : ℕ) = P.j₁ := by omega
      rw [htop_eq] at hd
      have htop := hband_div P.j₁ ((m + 1) - P.j₁)
        (by linarith [show (0 : ℝ) ≤ (P.κ₀ : ℝ) by positivity]) (by omega) (by omega)
      have hmid := hband_div ((m + 2) / 2 + 1 - ((m + 1) - P.j₁) / 2) (((m + 1) - P.j₁) / 2)
        (by have : ((m + 2) / 2 + 1 - ((m + 1) - P.j₁) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₁ + 4 := by omega
            have hR : (((m + 2) / 2 + 1 - ((m + 1) - P.j₁) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₁ + 4 : ℝ) := by exact_mod_cast this
            linarith) (by omega) (by omega)
      have hrkt := P.hrk1.trans h1m_le
      have hUle : ((fibreShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast fibreShiftsK_card_le h
      refine hd.trans ?_
      calc _ ≤ (L : ℝ) * (0 + Csqf * Real.log (m : ℝ) / (m : ℝ) +
              Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
              5 * Cband * Real.log (m : ℝ) / (m : ℝ)) :=
            mul_le_mul hUle (by linarith [hsqf_term, hrkt, htop, hmid]) (by positivity) (by positivity)
        _ ≤ (L : ℝ) * (1 + Csqf + 1 + 10 * Cband) * Real.log (m : ℝ) / (m : ℝ) := by
            have hnn : 0 ≤ (L : ℝ) * Real.log (m : ℝ) / (m : ℝ) := by positivity
            have h_eq : (L : ℝ) * (0 + Csqf * Real.log (m : ℝ) / (m : ℝ) +
                Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
                5 * Cband * Real.log (m : ℝ) / (m : ℝ)) + (L : ℝ) * Real.log (m : ℝ) / (m : ℝ) =
                (L : ℝ) * (1 + Csqf + 1 + 10 * Cband) * Real.log (m : ℝ) / (m : ℝ) := by ring
            linarith
    have hpart2 : (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_exists_large_dvd_monic (K := K) (d := m) (j₀ := P.j₁)
        (U := fibreShiftsK h) (B := badShiftPolyK h) (badShiftPolyK_monic h)
        (fun v hv => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact (hdeg j).2)
      have hUle : ((fibreShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast fibreShiftsK_card_le h
      have hBle : ((badShiftPolyK h).natDegree : ℝ) ≤ ((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ) := by
        exact_mod_cast badShiftPolyK_natDegree_le_of_deg_le hdeg_le
      have h1 : ((fibreShiftsK h).card : ℝ) * ((badShiftPolyK h).natDegree : ℝ) * (qK K : ℝ) ^ (-(P.j₁ : ℤ)) ≤
          (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ)) :=
        mul_le_mul (mul_le_mul hUle hBle (Nat.cast_nonneg _) (Nat.cast_nonneg _)) P.hqj1 (by positivity) (by positivity)
      have hcard_eq : ((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card =
          ((Finset.univ : Finset (MonicDegK K m)).filter
            (fun M => ∃ v ∈ fibreShiftsK h, ∃ P' ∈ irredSuppK (M.1 + v), P.j₁ < P'.natDegree ∧ P' ∣ badShiftPolyK h)).card := by
        congr 1; ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      rw [hcard_eq]
      refine hd.trans (h1.trans ?_)
      rw [show (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ)) =
          ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * ((m : ℝ) * (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ))) by ring]
      exact (mul_le_mul_of_nonneg_left (hm_mul_inv _ hE1_ge2) (by positivity)).trans_eq (by ring)
    exact hsplit.trans ((add_le_add hpart1 hpart2).trans_eq (by dsimp only [Cδ, unifBadDensityConstK, Csqf, Cband]; ring))
  · -- Odd Col
    have hsplit : (((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
        (fun F₀ => isBadColOddUnifK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card : ℝ) / (qK K : ℝ) ^ (m + 1) ≤
        (((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
          (fun F₀ => isBadShiftsDegLTK (uShiftsK h) (m + 1) P.κ₀ P.j₂ P.hstar P.D₀2
            (m - (2 * P.κ₀ + P.j₂)) (m + 1) ((m - (2 * P.κ₀ + P.j₂)) / 2) ((m + 1) / 2) F₀.1)).card : ℝ) / (qK K : ℝ) ^ (m + 1) +
        (((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
          (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card : ℝ) / (qK K : ℝ) ^ (m + 1) := by
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hnat : ((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
          (fun F₀ => isBadColOddUnifK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card ≤
          ((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
            (fun F₀ => isBadShiftsDegLTK (uShiftsK h) (m + 1) P.κ₀ P.j₂ P.hstar P.D₀2
              (m - (2 * P.κ₀ + P.j₂)) (m + 1) ((m - (2 * P.κ₀ + P.j₂)) / 2) ((m + 1) / 2) F₀.1)).card +
          ((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
            (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card := by
        refine (Finset.card_le_card (fun x hx => ?_)).trans (Finset.card_union_le _ _)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hx
      exact_mod_cast hnat
    have hpart1 : (((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
        (fun F₀ => isBadShiftsDegLTK (uShiftsK h) (m + 1) P.κ₀ P.j₂ P.hstar P.D₀2
          (m - (2 * P.κ₀ + P.j₂)) (m + 1) ((m - (2 * P.κ₀ + P.j₂)) / 2) ((m + 1) / 2) F₀.1)).card : ℝ) / (qK K : ℝ) ^ (m + 1) ≤
        (L : ℝ) * (1 + Csqf + 1 + 10 * Cband) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_isBadShiftsDegLTK (K := K) (D := m + 1) (κ₀ := P.κ₀) (j₀ := P.j₂)
        (hstar := P.hstar) (D₀ := P.D₀2) (aTop := m - (2 * P.κ₀ + P.j₂)) (bTop := m + 1)
        (aMid := (m - (2 * P.κ₀ + P.j₂)) / 2) (bMid := (m + 1) / 2) (U := uShiftsK h)
        (by omega) (fun u hu => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; have := (hdeg j).1; omega)
        (by omega) (by omega) hα2_pos
      have htop_eq : ((m + 1) + 1 - (m - (2 * P.κ₀ + P.j₂)) : ℕ) = 2 * P.κ₀ + P.j₂ + 2 := by omega
      rw [htop_eq] at hd
      have htop := hband_div (2 * P.κ₀ + P.j₂ + 2) (m - (2 * P.κ₀ + P.j₂)) (by push_cast; linarith) (by omega) (by omega)
      have hmid := hband_div ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2) ((m - (2 * P.κ₀ + P.j₂)) / 2)
        (by have : ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₂ + 4 := by omega
            have hR : (((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₂ + 4 : ℝ) := by exact_mod_cast this
            linarith) (by omega) (by omega)
      have hκt := P.hqκ.trans h1m4_le
      have hrkt := P.hrk2.trans h1m_le
      have hUle : ((uShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast uShiftsK_card_le h
      refine hd.trans ?_
      calc _ ≤ (L : ℝ) * (Real.log (m : ℝ) / (m : ℝ) + Csqf * Real.log (m : ℝ) / (m : ℝ) +
              Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
              5 * Cband * Real.log (m : ℝ) / (m : ℝ)) :=
            mul_le_mul hUle (by linarith [hsqf_term, hκt, hrkt, htop, hmid]) (by positivity) (by positivity)
        _ = _ := by ring
    have hpart2 : (((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
        (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card : ℝ) / (qK K : ℝ) ^ (m + 1) ≤
        ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_exists_large_dvd_degreeLT (K := K) (D := m + 1) (j₀ := P.j₂)
        (U := uShiftsK h) (B := tdualBadShiftPolyK h) (tdualBadShiftPolyK_monic h)
        (fun u hu => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; have := (hdeg j).1; omega)
      have hUle : ((uShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast uShiftsK_card_le h
      have hBle : ((tdualBadShiftPolyK h).natDegree : ℝ) ≤ ((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ) := by
        exact_mod_cast tdualBadShiftPolyK_natDegree_le_of_deg_le hdeg_le
      have h1 : ((uShiftsK h).card : ℝ) * ((tdualBadShiftPolyK h).natDegree : ℝ) * (qK K : ℝ) ^ (-(P.j₂ : ℤ)) ≤
          (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ)) :=
        mul_le_mul (mul_le_mul hUle hBle (Nat.cast_nonneg _) (Nat.cast_nonneg _)) P.hqj2 (by positivity) (by positivity)
      have hcard_eq : ((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
          (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card =
          ((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
            (fun F => ∃ v ∈ uShiftsK h, ∃ P' ∈ irredSuppK (F.1 + v), P.j₂ < P'.natDegree ∧ P' ∣ tdualBadShiftPolyK h)).card := by
        congr 1; ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      rw [hcard_eq]
      refine hd.trans (h1.trans ?_)
      rw [show (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ)) =
          ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * ((m : ℝ) * (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ))) by ring]
      exact (mul_le_mul_of_nonneg_left (hm_mul_inv _ hE2_ge2) (by positivity)).trans_eq (by ring)
    exact hsplit.trans ((add_le_add hpart1 hpart2).trans_eq (by dsimp only [Cδ, unifBadDensityConstK, Csqf, Cband]; ring))

/-- Shift-uniform even-degree (`n = 2m`) quadrant assembly for large `m`, uniform over ALL
injective `h` with `∀ j, (h j).natDegree < 2 * m` and ALL `HasANFDegLeTwoK Φ`. -/
theorem thm_exp2_unif_quad_anf_even_large_m_Fq {L : ℕ} (hL : 1 ≤ L) :
    ∃ M₀ : ℕ, 100 ≤ M₀ ∧ ∃ C > 0, ∀ m : ℕ, M₀ ≤ m →
      ∀ (h : Fin L → K[X]), Function.Injective h → (∀ j, (h j).natDegree < 2 * m) →
      ∀ (Φ : K[X] → ZMod 2), HasANFDegLeTwoK Φ →
        evenFullSpacePhaseFibreL1K h m Φ ≤ C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
  obtain ⟨M₀, hM0, hP_ex⟩ := exists_unif_exp2_large_m_params (K := K) hL
  set C₁ : ℝ := vdcPowConst (2 * L) L L
  set Cδ : ℝ := unifBadDensityConstK K L
  set CL2 : ℝ := 2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)
  set C : ℝ := C₁ + Cδ ^ 2 + Real.sqrt (Cδ * CL2)
  have hCδ_pos : 0 < Cδ := unifBadDensityConstK_pos hL
  have hC1_nn : 0 ≤ C₁ := by unfold C₁ vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hCL2_nn : 0 ≤ CL2 := by unfold CL2 vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hC_pos : 0 < C := by dsimp only [C]; have := Real.sqrt_nonneg (Cδ * CL2); nlinarith
  refine ⟨M₀, hM0, C, hC_pos, fun m hm h hh hdeg_h Φ hΦ => ?_⟩
  obtain ⟨P⟩ := hP_ex m hm
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_30b (by omega)
  have hdeg : ∀ j : Fin L, (split0K (h j)).natDegree < m ∧ (split1K (h j)).natDegree < m :=
    fun j => splitK_natDegree_lt_of_even (by omega) (hdeg_h j)
  set S₁ : Finset (Polynomial.degreeLT K m) := Finset.univ
  set S₀ : Finset (MonicDegK K m) := Finset.univ
  set E₁ := S₁.filter (fun F₁ => isBadRowEvenUnifK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)
  set E₀ := S₀.filter (fun F₀ => isBadColEvenUnifK h m P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)
  let M : Polynomial.degreeLT K m → MonicDegK K m → ℤ :=
    fun F₁ F₀ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
      signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by dsimp only [S₁]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ m := by dsimp only [S₀]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
  have hS₁ne : S₁.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_degreeLTK]; exact pow_pos (qK_pos (K := K)) m)
  have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_monicDegK]; exact pow_pos (qK_pos (K := K)) m)
  have hlhs_eq : evenFullSpacePhaseFibreL1K h m Φ =
      (∑ F₁ ∈ S₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) := by
    unfold evenFullSpacePhaseFibreL1K
    rw [hS₁card, hS₀card, ← Finset.sum_div, one_div_mul_eq_div, div_div]
    congr 1; refine Finset.sum_congr rfl (fun F₁ _ => ?_)
    unfold evenPhaseFibreSumK M; rw [Int.cast_sum]
  have hquad := quadrant_l1_le_of_good_and_l2 S₁ S₀ E₁ E₀ (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hS₁ne hS₀ne M (fun F₁ _ F₀ _ => abs_prod_muK_mul_signZ2_le_one_30b _ _)
  have hQ₁ : (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
      C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hpt : ∀ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| / (qK K : ℝ) ^ m ≤ C₁ / (m : ℝ) ^ 3 := fun F₁ hF₁ => by
      have hg : ¬ isBadRowEvenUnifK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1 := fun hb =>
        (Finset.mem_sdiff.mp hF₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have heq : |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| = (|evenPhaseFibreSumK h m Φ F₁.1| : ℝ) := by
        unfold evenPhaseFibreSumK M; rw [Int.cast_sum]
      rw [heq]
      exact good_row_even_unif_twisted_avg_le_pow (A := 3) (E_A := vdcExpThreshold (2 * L) 3) hh hL
        P.hκ1 P.hj1_1 P.hm_box48 hdeg P.hj1_1 le_rfl (by have := P.hK1_le; omega)
        (by unfold vdcExpThreshold; rw [show 3 * (2 * L) + 1 = 6 * L + 1 by ring]; omega)
        P.hR1 P.hpack1 P.hqj1 P.hqj1 P.hW16_1 P.hqmb16_1 hg hΦ
    have hcard : ((S₁ \ E₁).card : ℝ) ≤ (qK K : ℝ) ^ m := by
      have h1 := Finset.card_le_card (Finset.sdiff_subset (s := S₁) (t := E₁))
      rw [← hS₁card]; exact_mod_cast h1
    have hstep1 : (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
        C₁ / (m : ℝ) ^ 3 := by
      rw [hS₁card, hS₀card]
      calc _ = (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| / (qK K : ℝ) ^ m) / (qK K : ℝ) ^ m := by
            rw [← Finset.sum_div, div_div]
        _ ≤ (∑ _F₁ ∈ S₁ \ E₁, C₁ / (m : ℝ) ^ 3) / (qK K : ℝ) ^ m :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (by positivity)
        _ = (((S₁ \ E₁).card : ℝ) / (qK K : ℝ) ^ m) * (C₁ / (m : ℝ) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (C₁ / (m : ℝ) ^ 3) := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard) (by positivity)
        _ = C₁ / (m : ℝ) ^ 3 := one_mul _
    refine hstep1.trans ?_
    rw [div_le_div_iff₀ (pow_pos hm_pos 3) (pow_pos hm_pos 2)]
    have hm_le : (m : ℝ) ^ 2 ≤ (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by
      have h1 := mul_le_mul (one_le_pow₀ (n := 2) hlog1)
        (pow_le_pow_right₀ hm1R (by norm_num : 2 ≤ 3)) (sq_nonneg _) (by positivity)
      simpa only [one_mul] using h1
    calc C₁ * (m : ℝ) ^ 2 ≤ C₁ * ((Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hm_le hC1_nn
      _ = C₁ * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by ring
  obtain ⟨hδ1, hδ0⟩ := unif_exp2_bad_densities_even_le hL P hdeg
  rw [← hS₁card] at hδ1; rw [← hS₀card] at hδ0
  have hqmb16' : (qK K : ℝ) ^ (-(((m - 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ)) := by
    refine le_trans ?_ P.hqmb16_2
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.div_le_div_right (by have := P.hκ1; omega)))
  have hB_L2 : (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      CL2 / (m : ℝ) ^ 4 :=
    gram_l2_unif_twisted_even_le_pow (E₂ := vdcExpThreshold (4 * L) 4) hh hL P.hm49 P.hj2_1 hdeg P.hj2_1 le_rfl
      (by have := P.hK2_le; omega)
      (by unfold vdcExpThreshold; rw [show 3 * (4 * L) + 1 = 12 * L + 1 by ring]; omega)
      (P.hR2.trans (Nat.div_le_div_right (by have := P.hκ1; omega)))
      ((Nat.mul_le_mul_left (4 * L + 1) (by have := P.hκ1; omega)).trans P.hpack2)
      P.hqj2 P.hqj2 P.hqκ P.hW16_2 hqmb16' hΦ
  have hprod_le : ((E₁.card : ℝ) / (S₁.card : ℝ)) * ((E₀.card : ℝ) / (S₀.card : ℝ)) ≤
      Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    calc _ ≤ (Cδ * Real.log (m : ℝ) / (m : ℝ)) * (Cδ * Real.log (m : ℝ) / (m : ℝ)) :=
          mul_le_mul hδ1 hδ0 (by positivity) (by positivity)
      _ = Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  have hsqrt_le : Real.sqrt (((E₁.card : ℝ) / (S₁.card : ℝ)) *
      ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2))) ≤
      Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hinner : ((E₁.card : ℝ) / (S₁.card : ℝ)) *
        ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2)) ≤
        (Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2 := by
      have h1 := mul_le_mul hδ1 hB_L2
        (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)) (by positivity)
      refine h1.trans ?_
      rw [show (Cδ * Real.log (m : ℝ) / (m : ℝ)) * (CL2 / (m : ℝ) ^ 4) =
          (Cδ * CL2) * (Real.log (m : ℝ) / (m : ℝ) ^ 5) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_pow, ← pow_mul, ← pow_mul, div_le_div_iff₀ (pow_pos hm_pos 5) (pow_pos hm_pos 4)]
      exact mul_le_mul (le_self_pow₀ hlog1 (by norm_num : 4 ≠ 0))
        (pow_le_pow_right₀ hm1R (by norm_num : 4 ≤ 5)) (by positivity) (by positivity)
    calc _ ≤ Real.sqrt ((Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2) := Real.sqrt_le_sqrt hinner
      _ = Real.sqrt (Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  rw [hlhs_eq]
  calc _ ≤ C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by linarith
    _ = C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by dsimp only [C]; ring

/-- Shift-uniform odd-degree (`n = 2m + 1`) quadrant assembly for large `m`, uniform over ALL
injective `h` with `∀ j, (h j).natDegree < 2 * m + 1` and ALL `HasANFDegLeTwoK Φ`. -/
theorem thm_exp2_unif_quad_anf_odd_large_m_Fq {L : ℕ} (hL : 1 ≤ L) :
    ∃ M₀ : ℕ, 100 ≤ M₀ ∧ ∃ C > 0, ∀ m : ℕ, M₀ ≤ m →
      ∀ (h : Fin L → K[X]), Function.Injective h → (∀ j, (h j).natDegree < 2 * m + 1) →
      ∀ (Φ : K[X] → ZMod 2), HasANFDegLeTwoK Φ →
        oddFullSpacePhaseFibreL1K h m Φ ≤ C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
  obtain ⟨M₀, hM0, hP_ex⟩ := exists_unif_exp2_large_m_params (K := K) hL
  set C₁ : ℝ := vdcPowConst (2 * L) L L
  set Cδ : ℝ := unifBadDensityConstK K L
  set CL2 : ℝ := 2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)
  set C : ℝ := C₁ + Cδ ^ 2 + Real.sqrt (Cδ * CL2)
  have hCδ_pos : 0 < Cδ := unifBadDensityConstK_pos hL
  have hC1_nn : 0 ≤ C₁ := by unfold C₁ vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hCL2_nn : 0 ≤ CL2 := by unfold CL2 vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hC_pos : 0 < C := by dsimp only [C]; have := Real.sqrt_nonneg (Cδ * CL2); nlinarith
  refine ⟨M₀, hM0, C, hC_pos, fun m hm h hh hdeg_h Φ hΦ => ?_⟩
  obtain ⟨P⟩ := hP_ex m hm
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_30b (by omega)
  have hdeg : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree < m :=
    fun j => splitK_natDegree_of_odd (by omega) (hdeg_h j)
  set S₁ : Finset (MonicDegK K m) := Finset.univ
  set S₀ : Finset (Polynomial.degreeLT K (m + 1)) := Finset.univ
  set E₁ := S₁.filter (fun F₁ => isBadRowOddUnifK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)
  set E₀ := S₀.filter (fun F₀ => isBadColOddUnifK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)
  let M : MonicDegK K m → Polynomial.degreeLT K (m + 1) → ℤ :=
    fun F₁ F₀ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
      signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by dsimp only [S₁]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ (m + 1) := by dsimp only [S₀]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
  have hS₁ne : S₁.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_monicDegK]; exact pow_pos (qK_pos (K := K)) m)
  have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_degreeLTK]; exact pow_pos (qK_pos (K := K)) (m + 1))
  have hlhs_eq : oddFullSpacePhaseFibreL1K h m Φ =
      (∑ F₁ ∈ S₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) := by
    unfold oddFullSpacePhaseFibreL1K
    rw [hS₁card, hS₀card, ← Finset.sum_div, one_div_mul_eq_div, div_div, mul_comm ((qK K : ℝ) ^ (m + 1))]
    congr 1; refine Finset.sum_congr rfl (fun F₁ _ => ?_)
    unfold oddPhaseFibreSumK M; rw [Int.cast_sum]
  have hquad := quadrant_l1_le_of_good_and_l2 S₁ S₀ E₁ E₀ (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hS₁ne hS₀ne M (fun F₁ _ F₀ _ => abs_prod_muK_mul_signZ2_le_one_30b _ _)
  have hQ₁ : (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
      C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hpt : ∀ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| / (qK K : ℝ) ^ (m + 1) ≤ C₁ / (m : ℝ) ^ 3 :=
      fun F₁ hF₁ => by
        have hg : ¬ isBadRowOddUnifK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1 := fun hb =>
          (Finset.mem_sdiff.mp hF₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        have heq : |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| = (|oddPhaseFibreSumK h m Φ F₁.1| : ℝ) := by
          unfold oddPhaseFibreSumK M; rw [Int.cast_sum]
        rw [heq]
        have hqmb16' : (qK K : ℝ) ^ (-(((m + 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ)) := by
          refine le_trans ?_ P.hqmb16_1
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.div_le_div_right (by omega)))
        exact good_row_odd_unif_twisted_avg_le_pow (A := 3) (E_A := vdcExpThreshold (2 * L) 3) hh hL
          (by have := P.hm49; omega) hdeg P.hj1_1 le_rfl (by have := P.hK1_le; omega)
          (by unfold vdcExpThreshold; rw [show 3 * (2 * L) + 1 = 6 * L + 1 by ring]; omega)
          (le_trans (by omega : L * P.hstar + L * P.D₀1 ≤ 1 + L * P.hstar + L * P.D₀1)
            (P.hR1.trans (Nat.div_le_div_right (by omega))))
          ((Nat.mul_le_mul_left (2 * L + 1) (Nat.le_add_left P.j₁ (2 * P.κ₀))).trans P.hpack1)
          P.hqj1 P.hqj1 P.hW16_1 hqmb16' hg hΦ
    have hcard : ((S₁ \ E₁).card : ℝ) ≤ (qK K : ℝ) ^ m := by
      have h1 := Finset.card_le_card (Finset.sdiff_subset (s := S₁) (t := E₁))
      rw [← hS₁card]; exact_mod_cast h1
    have hstep1 : (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
        C₁ / (m : ℝ) ^ 3 := by
      rw [hS₁card, hS₀card]
      calc _ = (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| / (qK K : ℝ) ^ (m + 1)) / (qK K : ℝ) ^ m := by
            rw [← Finset.sum_div, div_div, mul_comm]
        _ ≤ (∑ _F₁ ∈ S₁ \ E₁, C₁ / (m : ℝ) ^ 3) / (qK K : ℝ) ^ m :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (by positivity)
        _ = (((S₁ \ E₁).card : ℝ) / (qK K : ℝ) ^ m) * (C₁ / (m : ℝ) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (C₁ / (m : ℝ) ^ 3) := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard) (by positivity)
        _ = C₁ / (m : ℝ) ^ 3 := one_mul _
    refine hstep1.trans ?_
    rw [div_le_div_iff₀ (pow_pos hm_pos 3) (pow_pos hm_pos 2)]
    have hm_le : (m : ℝ) ^ 2 ≤ (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by
      have h1 := mul_le_mul (one_le_pow₀ (n := 2) hlog1)
        (pow_le_pow_right₀ hm1R (by norm_num : 2 ≤ 3)) (sq_nonneg _) (by positivity)
      simpa only [one_mul] using h1
    calc C₁ * (m : ℝ) ^ 2 ≤ C₁ * ((Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hm_le hC1_nn
      _ = C₁ * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by ring
  obtain ⟨hδ1, hδ0⟩ := unif_exp2_bad_densities_odd_le hL P hdeg
  rw [← hS₁card] at hδ1; rw [← hS₀card] at hδ0
  have hB_L2 : (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      CL2 / (m : ℝ) ^ 4 :=
    gram_l2_unif_twisted_odd_le_pow (E₂ := vdcExpThreshold (4 * L) 4) hh hL P.hκ1 P.hj2_1 P.hm_box48 hdeg
      P.hj2_1 le_rfl (by have := P.hK2_le; omega)
      (by unfold vdcExpThreshold; rw [show 3 * (4 * L) + 1 = 12 * L + 1 by ring]; omega)
      P.hR2 P.hpack2 P.hqj2 P.hqj2 P.hqκ P.hW16_2 P.hqmb16_2 hΦ
  have hprod_le : ((E₁.card : ℝ) / (S₁.card : ℝ)) * ((E₀.card : ℝ) / (S₀.card : ℝ)) ≤
      Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    calc _ ≤ (Cδ * Real.log (m : ℝ) / (m : ℝ)) * (Cδ * Real.log (m : ℝ) / (m : ℝ)) :=
          mul_le_mul hδ1 hδ0 (by positivity) (by positivity)
      _ = Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  have hsqrt_le : Real.sqrt (((E₁.card : ℝ) / (S₁.card : ℝ)) *
      ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2))) ≤
      Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hinner : ((E₁.card : ℝ) / (S₁.card : ℝ)) *
        ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2)) ≤
        (Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2 := by
      have h1 := mul_le_mul hδ1 hB_L2
        (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)) (by positivity)
      refine h1.trans ?_
      rw [show (Cδ * Real.log (m : ℝ) / (m : ℝ)) * (CL2 / (m : ℝ) ^ 4) =
          (Cδ * CL2) * (Real.log (m : ℝ) / (m : ℝ) ^ 5) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_pow, ← pow_mul, ← pow_mul, div_le_div_iff₀ (pow_pos hm_pos 5) (pow_pos hm_pos 4)]
      exact mul_le_mul (le_self_pow₀ hlog1 (by norm_num : 4 ≠ 0))
        (pow_le_pow_right₀ hm1R (by norm_num : 4 ≤ 5)) (by positivity) (by positivity)
    calc _ ≤ Real.sqrt ((Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2) := Real.sqrt_le_sqrt hinner
      _ = Real.sqrt (Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  rw [hlhs_eq]
  calc _ ≤ C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by linarith
    _ = C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by dsimp only [C]; ring

/-! ## §6. Headline Uniform Moving-Shift Exponent-2 Theorems & Binary Goldbach Möbius Corollaries -/

/-- **HEADLINE THEOREM (Uniform Moving-Shift Quadratic ANF Fibrewise `L¹` Exponent-2 Bound)**:
For every finite char-2 field `K` and `L ≥ 1`, there exists `C = C(K, L) > 0` **completely independent
of `h` and `Φ`** such that for all `n ≥ 2`, all injective `h : Fin L → K[X]` with `∀ j, (h j).natDegree < n`,
and all quadratic-ANF `Φ : K[X] → ZMod 2` (`HasANFDegLeTwoK Φ`):
`fullSpacePhaseFibreL1K K h n Φ ≤ C * (Real.log n)^2 / n^2`. -/
theorem thm_exp2_uniform_moving_shift_quad_anf_fibreL1_Fq
    {L : ℕ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (h : Fin L → K[X]), Function.Injective h → (∀ j, (h j).natDegree < n) →
      ∀ (Φ : K[X] → ZMod 2), HasANFDegLeTwoK Φ →
        fullSpacePhaseFibreL1K K h n Φ ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨Me, hMe, Ce, hCe_pos, hCe⟩ := thm_exp2_unif_quad_anf_even_large_m_Fq (K := K) hL
  obtain ⟨Mo, hMo, Co, hCo_pos, hCo⟩ := thm_exp2_unif_quad_anf_odd_large_m_Fq (K := K) hL
  set M₀ := max Me Mo
  set N₀ := 2 * M₀ + 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_fin : ℝ := (N₀ : ℝ) ^ 2 / (Real.log 2) ^ 2
  set C : ℝ := 9 * (Ce + Co) + C_fin + 1
  have hC_pos : 0 < C := by dsimp only [C, C_fin]; positivity
  refine ⟨C, hC_pos, fun n hn h hh hdeg Φ hΦ => ?_⟩
  by_cases hn_small : n < N₀
  · have hle1 : fullSpacePhaseFibreL1K K h n Φ ≤ 1 := by
      unfold fullSpacePhaseFibreL1K; split_ifs
      · exact evenFullSpacePhaseFibreL1K_le_one h (n / 2) Φ
      · exact oddFullSpacePhaseFibreL1K_le_one h (n / 2) Φ
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_le : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_of_lt hn_small
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h1_le : 1 ≤ C_fin * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hn_pos 2), one_mul]
      have hsq_n : (n : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 := pow_le_pow_left₀ hn_pos.le hn_le 2
      have hsq_l : (Real.log 2) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ hlog2_pos.le hlog_ge 2
      dsimp only [C_fin]; rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hlog2_pos 2)]
      exact mul_le_mul hsq_n hsq_l (sq_nonneg _) (sq_nonneg _)
    have hCf_le : C_fin ≤ C := by dsimp only [C]; linarith
    exact hle1.trans (h1_le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCf_le (sq_nonneg _)) (sq_nonneg _)))
  · push Not at hn_small
    set m := n / 2
    have hm_ge_Me : Me ≤ m := by omega
    have hm_ge_Mo : Mo ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have hlog_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hm_pos (by exact_mod_cast (by omega : m ≤ n))
    have hratio : (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 ≤ 9 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hm_pos 2) (pow_pos hn_pos 2)]
      have h1 : (Real.log (m : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ hlogm_nn hlog_le 2
      have h2 : (n : ℝ) ^ 2 ≤ 9 * (m : ℝ) ^ 2 := by
        have hn3m : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * m)
        nlinarith
      calc (Real.log (m : ℝ)) ^ 2 * (n : ℝ) ^ 2
          ≤ (Real.log (n : ℝ)) ^ 2 * (9 * (m : ℝ) ^ 2) := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
        _ = 9 * (Real.log (n : ℝ)) ^ 2 * (m : ℝ) ^ 2 := by ring
    have hstep : fullSpacePhaseFibreL1K K h n Φ ≤ (Ce + Co) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) := by
      unfold fullSpacePhaseFibreL1K; split_ifs with hev
      · have h2m : 2 * m = n := by obtain ⟨k, hk⟩ := hev; dsimp only [m]; omega
        exact (hCe m hm_ge_Me h hh (fun j => by rw [h2m]; exact hdeg j) Φ hΦ).trans (by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      · have h2m1 : 2 * m + 1 = n := by
          rw [Nat.not_even_iff_odd] at hev; obtain ⟨k, hk⟩ := hev; dsimp only [m]; omega
        exact (hCo m hm_ge_Mo h hh (fun j => by rw [h2m1]; exact hdeg j) Φ hΦ).trans (by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    calc fullSpacePhaseFibreL1K K h n Φ
        ≤ (Ce + Co) * (9 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
          hstep.trans (mul_le_mul_of_nonneg_left hratio (by positivity))
      _ = 9 * (Ce + Co) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by ring
      _ ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by dsimp only [C, C_fin]; linarith [show (0 : ℝ) ≤ (N₀ : ℝ) ^ 2 / (Real.log 2) ^ 2 by positivity])
            (sq_nonneg _)) (sq_nonneg _)

/-- **HEADLINE THEOREM (Uniform Moving-Shift Quadratic ANF Sarnak Disjointness at Exponent 2)**:
Uniform over all `n ≥ 2`, all injective `h : Fin L → K[X]` with `∀ j, (h j).natDegree < n`, and
all `Φ : K[X] → ZMod 2` with `HasANFDegLeTwoK Φ`. -/
theorem thm_exp2_uniform_moving_shift_quad_anf_sarnak_Fq
    {L : ℕ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (h : Fin L → K[X]), Function.Injective h → (∀ j, (h j).natDegree < n) →
      ∀ (Φ : K[X] → ZMod 2), HasANFDegLeTwoK Φ →
        |fullSpacePhaseCorrK K h n Φ| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := thm_exp2_uniform_moving_shift_quad_anf_fibreL1_Fq (K := K) hL
  exact ⟨C, hCpos, fun n hn h hh hdeg Φ hΦ =>
    (abs_fullSpacePhaseCorrK_le_fullSpacePhaseFibreL1K h n Φ).trans (hC n hn h hh hdeg Φ hΦ)⟩

/-- **HEADLINE THEOREM (Uniform Moving-Shift Exponent-2 Walsh Fibrewise `L¹`)**:
For every finite char-2 field `K` and `L ≥ 1`, there exists `C = C(K, L) > 0` **completely independent
of `h` and `γ`** such that for all `n ≥ 2`, all injective `h : Fin L → K[X]` with `∀ j, (h j).natDegree < n`,
and all additive characters `γ : K[X] →+ ZMod 2`:
`fullSpaceWalshFibreL1K K h n γ ≤ C * (Real.log n)^2 / n^2`. -/
theorem thm_exp2_uniform_moving_shift_walsh_fibreL1_Fq
    {L : ℕ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (h : Fin L → K[X]), Function.Injective h → (∀ j, (h j).natDegree < n) →
      ∀ (γ : K[X] →+ ZMod 2),
        fullSpaceWalshFibreL1K K h n γ ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := thm_exp2_uniform_moving_shift_quad_anf_fibreL1_Fq (K := K) hL
  exact ⟨C, hCpos, fun n hn h hh hdeg γ => hC n hn h hh hdeg γ (hasANFDegLeTwoK_of_addMonoidHom γ)⟩

/-- **HEADLINE THEOREM (Uniform Moving-Shift Exponent-2 Walsh `L^∞`)**:
For every finite char-2 field `K` and `L ≥ 1`, there exists `C = C(K, L) > 0` **completely independent
of `h` and `γ`** such that for all `n ≥ 2`, all injective `h : Fin L → K[X]` with `∀ j, (h j).natDegree < n`,
and all additive characters `γ : K[X] →+ ZMod 2`:
`|fullSpaceWalshCorrK K h n γ| ≤ C * (Real.log n)^2 / n^2`. -/
theorem thm_exp2_uniform_moving_shift_walsh_linfty_Fq
    {L : ℕ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (h : Fin L → K[X]), Function.Injective h → (∀ j, (h j).natDegree < n) →
      ∀ (γ : K[X] →+ ZMod 2),
        |fullSpaceWalshCorrK K h n γ| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := thm_exp2_uniform_moving_shift_quad_anf_sarnak_Fq (K := K) hL
  exact ⟨C, hCpos, fun n hn h hh hdeg γ => hC n hn h hh hdeg γ (hasANFDegLeTwoK_of_addMonoidHom γ)⟩

/-- **COROLLARY (Uniform Binary Goldbach Möbius Fibrewise `L¹` at Exponent 2)**:
With `h_N = ![0, N]`, for every finite char-2 field `K` there exists `C = C(K) > 0` such that
for all `n ≥ 2` and all `N : K[X]` with `N ≠ 0` and `N.natDegree < n`:
`fullSpaceWalshFibreL1K K ![0, N] n 0 ≤ C * (Real.log n)^2 / n^2`. -/
theorem cor_exp2_binary_goldbach_mobius_fibreL1_Fq :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (N : K[X]), N ≠ 0 → N.natDegree < n →
        fullSpaceWalshFibreL1K K ![0, N] n 0 ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := thm_exp2_uniform_moving_shift_walsh_fibreL1_Fq (K := K) (L := 2) (by decide)
  refine ⟨C, hCpos, fun n hn N hN0 hNdeg => hC n hn ![0, N] ?_ ?_ 0⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (by simpa using hij : (0 : K[X]) = N).symm hN0
    · exact absurd (by simpa using hij : N = 0) hN0
    · rfl
  · intro j; fin_cases j
    · simp; omega
    · simpa using hNdeg

/-- **COROLLARY (Uniform Binary Goldbach Möbius Correlation at Exponent 2)**:
For every finite char-2 field `K`, there exists `C = C(K) > 0` **uniform over all `n ≥ 2` and all
`0 ≠ N ∈ K[X]` with `N.natDegree < n`** such that:
`|(1 / q^n) * ∑_{F ∈ MonicDegK K n} μ_K(F) * μ_K(N - F)| ≤ C * (Real.log n)^2 / n^2`. -/
theorem cor_exp2_binary_goldbach_mobius_Fq :
    letI : ∀ n, Fintype (MonicDegK K n) := fun n => fintypeMonicDegK K n
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (N : K[X]), N ≠ 0 → N.natDegree < n →
        |(1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (muK F.1 * muK (N - F.1) : ℝ)| ≤
          C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  let _ : ∀ n, Fintype (MonicDegK K n) := fun n => fintypeMonicDegK K n
  obtain ⟨C, hCpos, hC⟩ := thm_exp2_uniform_moving_shift_walsh_linfty_Fq (K := K) (L := 2) (by decide)
  refine ⟨C, hCpos, fun n hn N hN0 hNdeg => ?_⟩
  have hinj : Function.Injective (![0, N] : Fin 2 → K[X]) := by
    intro i j hij; fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (by simpa using hij : (0 : K[X]) = N).symm hN0
    · exact absurd (by simpa using hij : N = 0) hN0
    · rfl
  have hdeg : ∀ j : Fin 2, ((![0, N] : Fin 2 → K[X]) j).natDegree < n := fun j => by
    fin_cases j
    · simp; omega
    · simpa using hNdeg
  have hbound := hC n hn ![0, N] hinj hdeg 0
  have heq : (1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (muK F.1 * muK (N - F.1) : ℝ) =
      fullSpaceWalshCorrK K ![0, N] n 0 := by
    unfold fullSpaceWalshCorrK fullSpacePhaseCorrK
    congr 1; rw [Int.cast_sum]
    refine Finset.sum_congr rfl (fun F _ => ?_)
    have hsub : N - F.1 = F.1 + N := by
      have hneg : -F.1 = F.1 := (eq_neg_of_add_eq_zero_left (add_self_polyK F.1)).symm
      rw [sub_eq_add_neg, hneg, add_comm]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, AddMonoidHom.zero_apply, signZ2_zero, mul_one, hsub, Int.cast_mul]
  rwa [heq]

/-- **COROLLARY (Uniform Walsh-Twisted Binary Goldbach Möbius at Exponent 2)**:
Uniform over all `n ≥ 2`, all `0 ≠ N` with `N.natDegree < n`, and all `γ : K[X] →+ ZMod 2`. -/
theorem cor_exp2_binary_goldbach_mobius_walsh_Fq :
    letI : ∀ n, Fintype (MonicDegK K n) := fun n => fintypeMonicDegK K n
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (N : K[X]), N ≠ 0 → N.natDegree < n →
      ∀ (γ : K[X] →+ ZMod 2),
        |(1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n,
            ((muK F.1 * muK (N - F.1) * signZ2 (γ F.1) : ℤ) : ℝ)| ≤
          C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  let _ : ∀ n, Fintype (MonicDegK K n) := fun n => fintypeMonicDegK K n
  obtain ⟨C, hCpos, hC⟩ := thm_exp2_uniform_moving_shift_walsh_linfty_Fq (K := K) (L := 2) (by decide)
  refine ⟨C, hCpos, fun n hn N hN0 hNdeg γ => ?_⟩
  have hinj : Function.Injective (![0, N] : Fin 2 → K[X]) := by
    intro i j hij; fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (by simpa using hij : (0 : K[X]) = N).symm hN0
    · exact absurd (by simpa using hij : N = 0) hN0
    · rfl
  have hdeg : ∀ j : Fin 2, ((![0, N] : Fin 2 → K[X]) j).natDegree < n := fun j => by
    fin_cases j
    · simp; omega
    · simpa using hNdeg
  have hbound := hC n hn ![0, N] hinj hdeg γ
  have heq : (1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, ((muK F.1 * muK (N - F.1) * signZ2 (γ F.1) : ℤ) : ℝ) =
      fullSpaceWalshCorrK K ![0, N] n γ := by
    unfold fullSpaceWalshCorrK fullSpacePhaseCorrK
    congr 1; rw [Int.cast_sum]
    refine Finset.sum_congr rfl (fun F _ => ?_)
    have hsub : N - F.1 = F.1 + N := by
      have hneg : -F.1 = F.1 := (eq_neg_of_add_eq_zero_left (add_self_polyK F.1)).symm
      rw [sub_eq_add_neg, hneg, add_comm]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, hsub]
  rwa [heq]

end GeneralChar2Field

/-! ## §7. Explicit `ZMod 2` (`𝔽₂`) & `GaloisField 2 r` (`𝔽_{2^r}`, `r ≥ 1`) Instantiations -/

section ConcreteFields

theorem cor_exp2_uniform_moving_shift_walsh_fibreL1_ZMod2 {L : ℕ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (h : Fin L → (ZMod 2)[X]), Function.Injective h → (∀ j, (h j).natDegree < n) →
      ∀ (γ : (ZMod 2)[X] →+ ZMod 2),
        fullSpaceWalshFibreL1K (ZMod 2) h n γ ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
  thm_exp2_uniform_moving_shift_walsh_fibreL1_Fq (K := ZMod 2) hL

theorem cor_exp2_uniform_moving_shift_walsh_linfty_ZMod2 {L : ℕ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (h : Fin L → (ZMod 2)[X]), Function.Injective h → (∀ j, (h j).natDegree < n) →
      ∀ (γ : (ZMod 2)[X] →+ ZMod 2),
        |fullSpaceWalshCorrK (ZMod 2) h n γ| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
  thm_exp2_uniform_moving_shift_walsh_linfty_Fq (K := ZMod 2) hL

theorem cor_exp2_uniform_moving_shift_walsh_fibreL1_GaloisField (r : ℕ) (hr : 1 ≤ r)
    {L : ℕ} (hL : 1 ≤ L) :
    letI : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (h : Fin L → (GaloisField 2 r)[X]), Function.Injective h → (∀ j, (h j).natDegree < n) →
      ∀ (γ : (GaloisField 2 r)[X] →+ ZMod 2),
        fullSpaceWalshFibreL1K (GaloisField 2 r) h n γ ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  have _ : 1 ≤ r := hr
  exact thm_exp2_uniform_moving_shift_walsh_fibreL1_Fq (K := GaloisField 2 r) hL

theorem cor_exp2_uniform_moving_shift_walsh_linfty_GaloisField (r : ℕ) (hr : 1 ≤ r)
    {L : ℕ} (hL : 1 ≤ L) :
    letI : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (h : Fin L → (GaloisField 2 r)[X]), Function.Injective h → (∀ j, (h j).natDegree < n) →
      ∀ (γ : (GaloisField 2 r)[X] →+ ZMod 2),
        |fullSpaceWalshCorrK (GaloisField 2 r) h n γ| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  have _ : 1 ≤ r := hr
  exact thm_exp2_uniform_moving_shift_walsh_linfty_Fq (K := GaloisField 2 r) hL

theorem cor_exp2_binary_goldbach_mobius_ZMod2 :
    letI : ∀ n, Fintype (MonicDegK (ZMod 2) n) := fun n => fintypeMonicDegK (ZMod 2) n
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (N : (ZMod 2)[X]), N ≠ 0 → N.natDegree < n →
        |(1 / (qK (ZMod 2) : ℝ) ^ n) * ∑ F : MonicDegK (ZMod 2) n, (muK F.1 * muK (N - F.1) : ℝ)| ≤
          C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
  cor_exp2_binary_goldbach_mobius_Fq (K := ZMod 2)

theorem cor_exp2_binary_goldbach_mobius_GaloisField (r : ℕ) (hr : 1 ≤ r) :
    letI : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
    letI : ∀ n, Fintype (MonicDegK (GaloisField 2 r) n) := fun n => fintypeMonicDegK (GaloisField 2 r) n
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (N : (GaloisField 2 r)[X]), N ≠ 0 → N.natDegree < n →
        |(1 / (qK (GaloisField 2 r) : ℝ) ^ n) *
            ∑ F : MonicDegK (GaloisField 2 r) n, (muK F.1 * muK (N - F.1) : ℝ)| ≤
          C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  have _ : 1 ≤ r := hr
  exact cor_exp2_binary_goldbach_mobius_Fq (K := GaloisField 2 r)

end ConcreteFields


end GoldbachF2tExp2BdhAux.Part30b
