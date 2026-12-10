import Mathlib
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.Common
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.Range1
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.VaughanCombine
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.DispersionSetup
import Conjectures.TwinPrimes.SwitchThroughSquareRoot.RectDissection

open Finset BigOperators

namespace SwitchSqrt

/-- Parameters for the dissection and Range 1 / Range 2 cutoff as functions of A and X. -/
noncomputable def Kparam (A X : ℕ) : ℕ :=
  Nat.ceil ((Real.log (X : ℝ)) ^ (A + 6 : ℕ))

noncomputable def D0param (A X : ℕ) : ℕ :=
  Nat.floor (Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 20 : ℕ))

noncomputable def F0param (A X : ℕ) : ℕ :=
  Nat.floor ((Real.log (X : ℝ)) ^ (2 * A + 30 : ℕ))

noncomputable def Uparam (X : ℕ) : ℕ :=
  Nat.floor ((X : ℝ) ^ (9 / 100 : ℝ))

noncomputable def Zparam (X : ℕ) : ℕ :=
  Nat.floor ((X : ℝ) ^ (1 / 5 : ℝ))

/-- Eventually (log y)^n <= y^b for any n : Nat and b > 0. -/
private lemma eventually_log_pow_le_rpow (n : ℕ) (b : ℝ) (hb : 0 < b) :
    ∀ᶠ y : ℝ in Filter.atTop, (Real.log y) ^ n ≤ y ^ b := by
  let ε : ℝ := b / (2 * ((n : ℝ) + 1))
  have hε : 0 < ε := by positivity
  let K : ℝ := (1 / ε) ^ n
  have hK : 0 < K := by positivity
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    Filter.eventually_ge_atTop (K ^ (2 / b))] with y hy1 hyK
  have hy0 : 0 < y := by linarith
  have hlog_le : Real.log y ≤ y ^ ε / ε := Real.log_le_rpow_div hy0.le hε
  have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hpow1 : (Real.log y) ^ n ≤ K * y ^ ((n : ℝ) * ε) := by
    calc (Real.log y) ^ n ≤ (y ^ ε / ε) ^ n := pow_le_pow_left₀ hlog_nn hlog_le n
      _ = (1 / ε) ^ n * (y ^ ε) ^ n := by rw [div_eq_mul_inv, mul_pow, one_div]; ring
      _ = K * y ^ ((n : ℝ) * ε) := by
          rw [← Real.rpow_natCast (y ^ ε) n, ← Real.rpow_mul hy0.le, mul_comm ε (n : ℝ)]
  have hnε : (n : ℝ) * ε ≤ b / 2 := by
    dsimp only [ε]
    have hden : 0 < 2 * ((n : ℝ) + 1) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num)]
    nlinarith
  have hpow2 : y ^ ((n : ℝ) * ε) ≤ y ^ (b / 2) := Real.rpow_le_rpow_of_exponent_le hy1 hnε
  have hK_le : K ≤ y ^ (b / 2) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hK.le _) hyK (by positivity : 0 ≤ b / 2)
    rw [← Real.rpow_mul hK.le, show (2 / b) * (b / 2) = 1 by field_simp [hb.ne'], Real.rpow_one] at h1
    exact h1
  calc (Real.log y) ^ n ≤ K * y ^ ((n : ℝ) * ε) := hpow1
    _ ≤ y ^ (b / 2) * y ^ (b / 2) := mul_le_mul hK_le hpow2 (by positivity) (by positivity)
    _ = y ^ b := by rw [← Real.rpow_add hy0]; congr 1; ring

/-- Bundle of asymptotic inequalities valid for all sufficiently large X. -/
structure BigXData (A Y₀ X : ℕ) (M_sw C_R2 : ℝ) : Prop where
  hX64 : 64 ≤ X
  hlog16 : 16 ≤ Real.log (X : ℝ)
  hconst : max 1 (max M_sw C_R2) * 1000000 ≤ Real.log (X : ℝ)
  hpow2_log : (2 : ℝ) ^ (4 * A + 60 : ℕ) ≤ Real.log (X : ℝ)
  hlog_crush : (Real.log (X : ℝ)) ^ (20 * A + 200 : ℕ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ)
  hX_pow : (1000000 : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ)
  hK_ge : 20 ≤ Kparam A X
  hK_lo : (Real.log (X : ℝ)) ^ (A + 6 : ℕ) ≤ (Kparam A X : ℝ)
  hK_hi : (Kparam A X : ℝ) ≤ 2 * (Real.log (X : ℝ)) ^ (A + 6 : ℕ)
  hrMin_lo : (X : ℝ) ^ (47 / 100 : ℝ) ≤ (rMin X : ℝ)
  hrMin_sub_lo : (1 / 2 : ℝ) * (X : ℝ) ^ (47 / 100 : ℝ) ≤ ((rMin X - 1 : ℕ) : ℝ)
  hrMin_hi : (rMin X : ℝ) ≤ 2 * (X : ℝ) ^ (47 / 100 : ℝ)
  hrMax_lo : (1 / 2 : ℝ) * (X : ℝ) ^ (49 / 100 : ℝ) ≤ (rMax X : ℝ)
  hrMax_hi : (rMax X : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ)
  h24K_rMin : 24 * Kparam A X ≤ rMin X
  h4rMin_rMax : 4 * rMin X ≤ rMax X
  h4rMax_sq : 4 * rMax X * rMax X < X
  h64rMax : 64 * rMax X ≤ X
  hstrip_gap : X / 2 + 4 * X / Kparam A X < X - 4 * X / Kparam A X
  hD0_ge : 4 ≤ D0param A X
  hD0_lo : (1 / 2 : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 20 : ℕ)) ≤ (D0param A X : ℝ)
  hD0_hi : (D0param A X : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 20 : ℕ)
  hD0_lt_rMin_sq : D0param A X < (rMin X - 1) ^ 2
  hF0_ge : 2 ≤ F0param A X
  hF0_lo : (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (2 * A + 30 : ℕ) ≤ (F0param A X : ℝ)
  hF0_hi : (F0param A X : ℝ) ≤ (Real.log (X : ℝ)) ^ (2 * A + 30 : ℕ)
  h2F0_D0 : 2 * F0param A X ≤ D0param A X
  hF0_sw : (F0param A X : ℝ) ≤ ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ (2 * A + 35 : ℕ)
  hU_ge : 2 ≤ Uparam X
  hU_lo : (1 / 2 : ℝ) * (X : ℝ) ^ (9 / 100 : ℝ) ≤ (Uparam X : ℝ)
  hU_hi : (Uparam X : ℝ) ≤ (X : ℝ) ^ (9 / 100 : ℝ)
  hZ_ge : 1 ≤ Zparam X
  hZ_lo : (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) ≤ (Zparam X : ℝ)
  hZ_hi : (Zparam X : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ)
  hY0_le_qLo : Y₀ ≤ X / (2 * rMax X)
  hsqrt_le_qLo : (X : ℝ) ^ (1 / 2 : ℝ) ≤ ((X / (2 * rMax X) : ℕ) : ℝ)
  h4sqrt_lt_qLo : 4 * Nat.sqrt X < X / (2 * rMax X)
  hU2_lt_qLo : Uparam X * Uparam X < X / (2 * rMax X)
  h2Z_lt_qLo : 2 * Zparam X < X / (2 * rMax X)

/-- Helper: floor(y) >= y / 2 whenever y >= 2. -/
private lemma half_le_natFloor {y : ℝ} (hy : 2 ≤ y) : (1 / 2 : ℝ) * y ≤ (Nat.floor y : ℝ) := by
  have hlt := Nat.lt_floor_add_one y
  linarith

/-- Helper: ceil(y) <= 2 * y whenever y >= 1. -/
private lemma natCeil_le_two {y : ℝ} (hy : 1 ≤ y) : (Nat.ceil y : ℝ) ≤ 2 * y := by
  have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ y)
  linarith

/-- All inequalities in BigXData hold for all sufficiently large X. -/
lemma eventually_bigXData (A Y₀ : ℕ) (M_sw C_R2 : ℝ) :
    ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X ≥ X₀, BigXData A Y₀ X M_sw C_R2 := by
  have hevR : ∀ᶠ y : ℝ in Filter.atTop,
      64 ≤ y ∧
      16 ≤ Real.log y ∧
      max 1 (max M_sw C_R2) * 1000000 ≤ Real.log y ∧
      (2 : ℝ) ^ (4 * A + 60 : ℕ) ≤ Real.log y ∧
      (Real.log y) ^ (20 * A + 200 : ℕ) ≤ y ^ (1 / 1000 : ℝ) ∧
      (1000000 : ℝ) ≤ y ^ (1 / 1000 : ℝ) ∧
      ((Y₀ : ℝ) + 10) ≤ y ^ (1 / 2 : ℝ) := by
    have hlog_ge : ∀ᶠ y : ℝ in Filter.atTop,
        max 16 (max (max 1 (max M_sw C_R2) * 1000000) ((2 : ℝ) ^ (4 * A + 60 : ℕ))) ≤ Real.log y :=
      Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop _)
    have hrpow1 : ∀ᶠ y : ℝ in Filter.atTop, (1000000 : ℝ) ≤ y ^ (1 / 1000 : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop ((1000000 : ℝ) ^ (1000 : ℝ))] with y hy
      have h1 := Real.rpow_le_rpow (by positivity) hy (by norm_num : (0 : ℝ) ≤ 1 / 1000)
      rw [← Real.rpow_mul (by norm_num)] at h1; norm_num at h1; exact h1
    have hrpow2 : ∀ᶠ y : ℝ in Filter.atTop, ((Y₀ : ℝ) + 10) ≤ y ^ (1 / 2 : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (((Y₀ : ℝ) + 10) ^ (2 : ℝ))] with y hy
      have h1 := Real.rpow_le_rpow (by positivity) hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_mul (by positivity)] at h1; norm_num at h1; exact h1
    filter_upwards [Filter.eventually_ge_atTop (64 : ℝ), hlog_ge,
      eventually_log_pow_le_rpow (20 * A + 200) (1 / 1000 : ℝ) (by norm_num), hrpow1, hrpow2] with
      y hy64 hlg hcr hp1 hp2
    exact ⟨hy64, (le_max_left _ _).trans hlg, (le_max_left _ _).trans ((le_max_right _ _).trans hlg),
      (le_max_right _ _).trans ((le_max_right _ _).trans hlg), hcr, hp1, hp2⟩
  obtain ⟨y₀, hy₀⟩ := Filter.eventually_atTop.mp hevR
  refine ⟨max 64 (Nat.ceil y₀ + 1), by omega, ?_⟩
  intro X hX
  have hXy : y₀ ≤ (X : ℝ) := by
    have h1 : (Nat.ceil y₀ : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show Nat.ceil y₀ ≤ X by omega)
    exact (Nat.le_ceil y₀).trans h1
  obtain ⟨hX64R, hlog16, hconst, hpow2_log, hlog_crush, hX_pow, hY0_sqrt⟩ := hy₀ (X : ℝ) hXy
  have hX64 : 64 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hpow_mono : ∀ {a b : ℝ}, a ≤ b → (X : ℝ) ^ a ≤ (X : ℝ) ^ b :=
    fun hab => Real.rpow_le_rpow_of_exponent_le hX1 hab
  have hpow_ge1 : ∀ {a : ℝ}, 0 ≤ a → (1 : ℝ) ≤ (X : ℝ) ^ a :=
    fun ha => Real.one_le_rpow hX1 ha
  have hlog_pow_mono : ∀ {m n : ℕ}, m ≤ n → (Real.log (X : ℝ)) ^ m ≤ (Real.log (X : ℝ)) ^ n :=
    fun hmn => pow_le_pow_right₀ (by linarith) hmn
  -- Basic K bounds.
  have hlogA6_ge20 : (20 : ℝ) ≤ (Real.log (X : ℝ)) ^ (A + 6 : ℕ) := by
    have h1 : (16 : ℝ) ^ 6 ≤ (Real.log (X : ℝ)) ^ (A + 6 : ℕ) :=
      (pow_le_pow_left₀ (by norm_num) hlog16 6).trans (hlog_pow_mono (by omega))
    norm_num at h1; linarith
  have hK_lo : (Real.log (X : ℝ)) ^ (A + 6 : ℕ) ≤ (Kparam A X : ℝ) := Nat.le_ceil _
  have hK_hi : (Kparam A X : ℝ) ≤ 2 * (Real.log (X : ℝ)) ^ (A + 6 : ℕ) := natCeil_le_two (by linarith)
  have hK_ge : 20 ≤ Kparam A X := by exact_mod_cast (hlogA6_ge20.trans hK_lo)
  -- Basic rMin, rMax bounds.
  have hX47_ge : (1000000 : ℝ) ≤ (X : ℝ) ^ (47 / 100 : ℝ) := hX_pow.trans (hpow_mono (by norm_num))
  have hX49_ge : (1000000 : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ) := hX_pow.trans (hpow_mono (by norm_num))
  have hrMin_lo : (X : ℝ) ^ (47 / 100 : ℝ) ≤ (rMin X : ℝ) := Nat.le_ceil _
  have hrMin_hi : (rMin X : ℝ) ≤ 2 * (X : ℝ) ^ (47 / 100 : ℝ) := natCeil_le_two (by linarith)
  have hrMin_sub_lo : (1 / 2 : ℝ) * (X : ℝ) ^ (47 / 100 : ℝ) ≤ ((rMin X - 1 : ℕ) : ℝ) := by
    have hr1 : 1 ≤ rMin X := by exact_mod_cast (show (1 : ℝ) ≤ (rMin X : ℝ) by linarith)
    rw [Nat.cast_sub hr1, Nat.cast_one]; linarith
  have hrMax_lo : (1 / 2 : ℝ) * (X : ℝ) ^ (49 / 100 : ℝ) ≤ (rMax X : ℝ) := half_le_natFloor (by linarith)
  have hrMax_hi : (rMax X : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ) := Nat.floor_le (by positivity)
  have h24K_rMin : 24 * Kparam A X ≤ rMin X := by
    have hR : (24 * Kparam A X : ℝ) ≤ (rMin X : ℝ) := by
      have h1 : (Real.log (X : ℝ)) ^ (A + 6 : ℕ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) :=
        (hlog_pow_mono (by omega)).trans hlog_crush
      have h2 : (48 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) ≤ (X : ℝ) ^ (47 / 100 : ℝ) := by
        calc (48 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ)
            ≤ (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (X : ℝ) ^ (2 / 1000 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
          _ ≤ (X : ℝ) ^ (47 / 100 : ℝ) := hpow_mono (by norm_num)
      linarith
    exact_mod_cast hR
  have h4rMin_rMax : 4 * rMin X ≤ rMax X := by
    have hR : (4 * rMin X : ℝ) ≤ (rMax X : ℝ) := by
      have h1 : (16 : ℝ) ≤ (X : ℝ) ^ (2 / 100 : ℝ) := (by linarith : (16 : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ)).trans
        (hpow_mono (by norm_num))
      have h2 : 8 * (X : ℝ) ^ (47 / 100 : ℝ) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (49 / 100 : ℝ) := by
        calc 8 * (X : ℝ) ^ (47 / 100 : ℝ) = (1 / 2 : ℝ) * (16 * (X : ℝ) ^ (47 / 100 : ℝ)) := by ring
          _ ≤ (1 / 2 : ℝ) * ((X : ℝ) ^ (2 / 100 : ℝ) * (X : ℝ) ^ (47 / 100 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) (by norm_num)
          _ = (1 / 2 : ℝ) * (X : ℝ) ^ (49 / 100 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
      linarith
    exact_mod_cast hR
  have h4rMax_sq : 4 * rMax X * rMax X < X := by
    have hR : (4 * rMax X * rMax X : ℝ) < (X : ℝ) := by
      have h1 : (4 : ℝ) < (X : ℝ) ^ (2 / 100 : ℝ) :=
        lt_of_lt_of_le (by linarith : (4 : ℝ) < (X : ℝ) ^ (1 / 1000 : ℝ)) (hpow_mono (by norm_num))
      calc (4 * rMax X * rMax X : ℝ) ≤ 4 * (X : ℝ) ^ (49 / 100 : ℝ) * (X : ℝ) ^ (49 / 100 : ℝ) := by
            have := mul_le_mul hrMax_hi hrMax_hi (Nat.cast_nonneg _) (by positivity)
            linarith
        _ = 4 * (X : ℝ) ^ (98 / 100 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hXpos]; norm_num
        _ < (X : ℝ) ^ (2 / 100 : ℝ) * (X : ℝ) ^ (98 / 100 : ℝ) := mul_lt_mul_of_pos_right h1 (by positivity)
        _ = (X : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
    exact_mod_cast hR
  have h64rMax : 64 * rMax X ≤ X := by
    have hR : (64 * rMax X : ℝ) ≤ (X : ℝ) := by
      calc (64 * rMax X : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (49 / 100 : ℝ) :=
            mul_le_mul (by linarith) hrMax_hi (Nat.cast_nonneg _) (by positivity)
        _ = (X : ℝ) ^ (491 / 1000 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
        _ ≤ (X : ℝ) ^ (1 : ℝ) := hpow_mono (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    exact_mod_cast hR
  have hstrip_gap : X / 2 + 4 * X / Kparam A X < X - 4 * X / Kparam A X := by
    have h1 : (4 * X / Kparam A X) * 20 ≤ 4 * X :=
      (Nat.mul_le_mul_left _ hK_ge).trans (Nat.div_mul_le_self (4 * X) (Kparam A X))
    omega
  -- D0 bounds.
  have hsqrt_eq : Real.sqrt (X : ℝ) = (X : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (X : ℝ)
  have hD0_val_ge : (8 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 20 : ℕ) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (Real.log (X : ℝ)) ^ (2 * A + 20 : ℕ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) :=
      (hlog_pow_mono (by omega)).trans hlog_crush
    calc (8 : ℝ) * (Real.log (X : ℝ)) ^ (2 * A + 20 : ℕ)
        ≤ (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) :=
          mul_le_mul (by linarith) h1 (by positivity) (by positivity)
      _ = (X : ℝ) ^ (2 / 1000 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
      _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) := hpow_mono (by norm_num)
  have hD0_lo : (1 / 2 : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 20 : ℕ)) ≤ (D0param A X : ℝ) := by
    unfold D0param; rw [hsqrt_eq]; exact half_le_natFloor (by linarith)
  have hD0_hi : (D0param A X : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 20 : ℕ) := by
    unfold D0param; rw [hsqrt_eq]; exact Nat.floor_le (by positivity)
  have hD0_ge : 4 ≤ D0param A X := by exact_mod_cast (by linarith : (4 : ℝ) ≤ (D0param A X : ℝ))
  have hD0_lt_rMin_sq : D0param A X < (rMin X - 1) ^ 2 := by
    have hR : (D0param A X : ℝ) < ((rMin X - 1 : ℕ) : ℝ) ^ 2 := by
      have hD0_le_half : (D0param A X : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
        hD0_hi.trans (div_le_self (by positivity) (one_le_pow₀ (by linarith)))
      have hsq : (1 / 4 : ℝ) * (X : ℝ) ^ (94 / 100 : ℝ) ≤ ((rMin X - 1 : ℕ) : ℝ) ^ 2 := by
        calc (1 / 4 : ℝ) * (X : ℝ) ^ (94 / 100 : ℝ)
            = ((1 / 2 : ℝ) * (X : ℝ) ^ (47 / 100 : ℝ)) ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (47 / 100 : ℝ)) 2, ← Real.rpow_mul hXpos.le]; norm_num
          _ ≤ ((rMin X - 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hrMin_sub_lo 2
      have hlt : (X : ℝ) ^ (1 / 2 : ℝ) < (1 / 4 : ℝ) * (X : ℝ) ^ (94 / 100 : ℝ) := by
        have h4 : (4 : ℝ) < (X : ℝ) ^ (44 / 100 : ℝ) :=
          lt_of_lt_of_le (by linarith : (4 : ℝ) < (X : ℝ) ^ (1 / 1000 : ℝ)) (hpow_mono (by norm_num))
        have hmul := mul_lt_mul_of_pos_right h4 (Real.rpow_pos_of_pos hXpos (1 / 2 : ℝ))
        rw [← Real.rpow_add hXpos] at hmul; norm_num at hmul; linarith only [hmul]
      linarith only [hD0_le_half, hsq, hlt]
    exact_mod_cast hR
  -- F0 bounds.
  have hlogF_ge4 : (4 : ℝ) ≤ (Real.log (X : ℝ)) ^ (2 * A + 30 : ℕ) := by
    have h1 : (16 : ℝ) ^ 30 ≤ (Real.log (X : ℝ)) ^ (2 * A + 30 : ℕ) :=
      (pow_le_pow_left₀ (by norm_num) hlog16 30).trans (hlog_pow_mono (by omega))
    have h2 : (4 : ℝ) ≤ (16 : ℝ) ^ 30 := by norm_num
    linarith
  have hF0_lo : (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (2 * A + 30 : ℕ) ≤ (F0param A X : ℝ) :=
    half_le_natFloor (by linarith)
  have hF0_hi : (F0param A X : ℝ) ≤ (Real.log (X : ℝ)) ^ (2 * A + 30 : ℕ) := Nat.floor_le (by positivity)
  have hF0_ge : 2 ≤ F0param A X := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (F0param A X : ℝ))
  have h2F0_D0 : 2 * F0param A X ≤ D0param A X := by
    have hR : (2 * F0param A X : ℝ) ≤ (D0param A X : ℝ) := by
      have h1 : 4 * (Real.log (X : ℝ)) ^ (2 * A + 30 : ℕ) * (Real.log (X : ℝ)) ^ (2 * A + 20 : ℕ) ≤
          (X : ℝ) ^ (1 / 2 : ℝ) := by
        rw [mul_assoc, ← pow_add]
        have h2 : (Real.log (X : ℝ)) ^ (2 * A + 30 + (2 * A + 20)) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) :=
          (hlog_pow_mono (by omega)).trans hlog_crush
        calc 4 * (Real.log (X : ℝ)) ^ (2 * A + 30 + (2 * A + 20))
            ≤ (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) :=
              mul_le_mul (by linarith only [hX_pow]) h2 (by positivity) (by positivity)
          _ = (X : ℝ) ^ (2 / 1000 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
          _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) := hpow_mono (by norm_num)
      have h2 : 2 * (Real.log (X : ℝ)) ^ (2 * A + 30 : ℕ) ≤
          (1 / 2 : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 20 : ℕ)) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith only [h1]
      linarith only [hF0_hi, hD0_lo, h2]
    exact_mod_cast hR
  have hF0_sw : (F0param A X : ℝ) ≤ ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ (2 * A + 35 : ℕ) := by
    have h2le : (2 : ℝ) ^ (2 * A + 35 : ℕ) ≤ Real.log (X : ℝ) :=
      (pow_le_pow_right₀ (by norm_num) (by omega)).trans hpow2_log
    have hpow5 : (2 : ℝ) ^ (2 * A + 35 : ℕ) ≤ (Real.log (X : ℝ)) ^ 5 :=
      h2le.trans (by simpa only [pow_one] using hlog_pow_mono (show 1 ≤ 5 by norm_num))
    have hmul : (Real.log (X : ℝ)) ^ (2 * A + 30 : ℕ) * (2 : ℝ) ^ (2 * A + 35 : ℕ) ≤
        (Real.log (X : ℝ)) ^ (2 * A + 35 : ℕ) := by
      calc (Real.log (X : ℝ)) ^ (2 * A + 30 : ℕ) * (2 : ℝ) ^ (2 * A + 35 : ℕ)
          ≤ (Real.log (X : ℝ)) ^ (2 * A + 30 : ℕ) * (Real.log (X : ℝ)) ^ 5 :=
            mul_le_mul_of_nonneg_left hpow5 (by positivity)
        _ = (Real.log (X : ℝ)) ^ (2 * A + 35 : ℕ) := by rw [← pow_add]
    have hdiv : (Real.log (X : ℝ)) ^ (2 * A + 30 : ℕ) ≤ ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ (2 * A + 35 : ℕ) := by
      rw [mul_pow, one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      exact hmul
    exact hF0_hi.trans hdiv
  -- U, Z bounds.
  have hU_ge2 : (4 : ℝ) ≤ (X : ℝ) ^ (9 / 100 : ℝ) := (by linarith : (4 : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ)).trans
    (hpow_mono (by norm_num))
  have hU_lo : (1 / 2 : ℝ) * (X : ℝ) ^ (9 / 100 : ℝ) ≤ (Uparam X : ℝ) := half_le_natFloor (by linarith)
  have hU_hi : (Uparam X : ℝ) ≤ (X : ℝ) ^ (9 / 100 : ℝ) := Nat.floor_le (by positivity)
  have hU_ge : 2 ≤ Uparam X := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (Uparam X : ℝ))
  have hZ_ge2 : (4 : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) := (by linarith : (4 : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ)).trans
    (hpow_mono (by norm_num))
  have hZ_lo : (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) ≤ (Zparam X : ℝ) := half_le_natFloor (by linarith)
  have hZ_hi : (Zparam X : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) := Nat.floor_le (by positivity)
  have hZ_ge : 1 ≤ Zparam X := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (Zparam X : ℝ))
  -- Lower bound on X / (2 * rMax X) >= 4 * X^(1/2).
  have hqLo_ge_5sqrt : 5 * (X : ℝ) ^ (1 / 2 : ℝ) ≤ ((X / (2 * rMax X) : ℕ) : ℝ) := by
    have hrm_pos : 0 < 2 * rMax X := by omega
    have hdiv_ge : (X : ℝ) / (2 * (rMax X : ℝ)) - 1 ≤ ((X / (2 * rMax X) : ℕ) : ℝ) := by
      have hlt : X < (2 * rMax X) * (X / (2 * rMax X) + 1) := Nat.lt_mul_div_succ X hrm_pos
      have hltR : (X : ℝ) < (2 * (rMax X : ℝ)) * (((X / (2 * rMax X) : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
      have hden : 0 < 2 * (rMax X : ℝ) := by exact_mod_cast hrm_pos
      have h1 : (X : ℝ) / (2 * (rMax X : ℝ)) < ((X / (2 * rMax X) : ℕ) : ℝ) + 1 := (div_lt_iff₀' hden).mpr hltR
      linarith
    have hfrac : (1 / 2 : ℝ) * (X : ℝ) ^ (51 / 100 : ℝ) ≤ (X : ℝ) / (2 * (rMax X : ℝ)) := by
      have hrm_posR : (0 : ℝ) < (rMax X : ℝ) := by exact_mod_cast (show 0 < rMax X by omega)
      rw [le_div_iff₀ (by positivity)]
      calc (1 / 2 : ℝ) * (X : ℝ) ^ (51 / 100 : ℝ) * (2 * (rMax X : ℝ))
          = (X : ℝ) ^ (51 / 100 : ℝ) * (rMax X : ℝ) := by ring
        _ ≤ (X : ℝ) ^ (51 / 100 : ℝ) * (X : ℝ) ^ (49 / 100 : ℝ) := mul_le_mul_of_nonneg_left hrMax_hi (by positivity)
        _ = (X : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
    have h51 : 5 * (X : ℝ) ^ (1 / 2 : ℝ) + 1 ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (51 / 100 : ℝ) := by
      have h12 : (12 : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) := (by linarith : (12 : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ)).trans
        (hpow_mono (by norm_num))
      have h1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := hpow_ge1 (by norm_num)
      calc 5 * (X : ℝ) ^ (1 / 2 : ℝ) + 1 ≤ 6 * (X : ℝ) ^ (1 / 2 : ℝ) := by linarith
        _ = (1 / 2 : ℝ) * (12 * (X : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ ≤ (1 / 2 : ℝ) * ((X : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h12 (by positivity)) (by norm_num)
        _ = (1 / 2 : ℝ) * (X : ℝ) ^ (51 / 100 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
    linarith
  have hsqrt_le_qLo : (X : ℝ) ^ (1 / 2 : ℝ) ≤ ((X / (2 * rMax X) : ℕ) : ℝ) := by
    have hnn : (0 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by positivity
    linarith only [hqLo_ge_5sqrt, hnn]
  have hY0_le_qLo : Y₀ ≤ X / (2 * rMax X) := by
    have hR : (Y₀ : ℝ) ≤ ((X / (2 * rMax X) : ℕ) : ℝ) := by linarith only [hY0_sqrt, hsqrt_le_qLo]
    exact_mod_cast hR
  have h4sqrt_lt_qLo : 4 * Nat.sqrt X < X / (2 * rMax X) := by
    have hsq_le : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← hsqrt_eq, Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le X
    have h1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := hpow_ge1 (by norm_num)
    have hR : ((4 * Nat.sqrt X : ℕ) : ℝ) < ((X / (2 * rMax X) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith only [hsq_le, hqLo_ge_5sqrt, h1]
    exact_mod_cast hR
  have hU2_lt_qLo : Uparam X * Uparam X < X / (2 * rMax X) := by
    have h1 : (Uparam X : ℝ) * (Uparam X : ℝ) ≤ (X : ℝ) ^ (18 / 100 : ℝ) := by
      calc (Uparam X : ℝ) * (Uparam X : ℝ) ≤ (X : ℝ) ^ (9 / 100 : ℝ) * (X : ℝ) ^ (9 / 100 : ℝ) :=
            mul_le_mul hU_hi hU_hi (Nat.cast_nonneg _) (by positivity)
        _ = (X : ℝ) ^ (18 / 100 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
    have h2 : (X : ℝ) ^ (18 / 100 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := hpow_mono (by norm_num)
    have h3 : (0 : ℝ) < (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hXpos _
    have hR : ((Uparam X * Uparam X : ℕ) : ℝ) < ((X / (2 * rMax X) : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      linarith only [h1, h2, h3, hqLo_ge_5sqrt]
    exact_mod_cast hR
  have h2Z_lt_qLo : 2 * Zparam X < X / (2 * rMax X) := by
    have h1 : (X : ℝ) ^ (1 / 5 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := hpow_mono (by norm_num)
    have h2 : (0 : ℝ) < (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hXpos _
    have hR : ((2 * Zparam X : ℕ) : ℝ) < ((X / (2 * rMax X) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith only [hZ_hi, h1, h2, hqLo_ge_5sqrt]
    exact_mod_cast hR
  exact ⟨hX64, hlog16, hconst, hpow2_log, hlog_crush, hX_pow, hK_ge, hK_lo, hK_hi,
    hrMin_lo, hrMin_sub_lo, hrMin_hi, hrMax_lo, hrMax_hi, h24K_rMin, h4rMin_rMax,
    h4rMax_sq, h64rMax, hstrip_gap, hD0_ge, hD0_lo, hD0_hi, hD0_lt_rMin_sq,
    hF0_ge, hF0_lo, hF0_hi, h2F0_D0, hF0_sw, hU_ge, hU_lo, hU_hi, hZ_ge, hZ_lo, hZ_hi,
    hY0_le_qLo, hsqrt_le_qLo, h4sqrt_lt_qLo, hU2_lt_qLo, h2Z_lt_qLo⟩

/-- Asymptotic upper bound on all 8 terms of vaughanMainTerms Q2 Q2 D H U on a Range 2 block. -/
lemma vaughanMainTerms_asymp
    {X K R₁ Q₂ D H U : ℕ}
    (hX1 : (1 : ℝ) ≤ (X : ℝ)) (hK1 : (1 : ℝ) ≤ (K : ℝ))
    (hR1_lo : (1 / 2 : ℝ) * (X : ℝ) ^ (47 / 100 : ℝ) ≤ (R₁ : ℝ))
    (hQ2_le : (Q₂ : ℝ) ≤ (X : ℝ) / (R₁ : ℝ))
    (hD_le : (D : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ))
    (hH_le : (H : ℝ) ≤ 48 * (K : ℝ) * ((D : ℝ) / (R₁ : ℝ)) * (X : ℝ) ^ (1 / 500 : ℝ))
    (hU_lo : (1 / 2 : ℝ) * (X : ℝ) ^ (9 / 100 : ℝ) ≤ (U : ℝ))
    (hU_hi : (U : ℝ) ≤ (X : ℝ) ^ (9 / 100 : ℝ)) :
    vaughanMainTerms Q₂ Q₂ D H U ≤ 5000 * (K : ℝ) ^ 2 * (X : ℝ) ^ (987 / 1000 : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hR1_pos : (0 : ℝ) < (R₁ : ℝ) := lt_of_lt_of_le (by positivity) hR1_lo
  have hU_pos : (0 : ℝ) < (U : ℝ) := lt_of_lt_of_le (by positivity) hU_lo
  have hinv_R1 : (1 : ℝ) / (R₁ : ℝ) ≤ 2 * (X : ℝ) ^ (-(47 / 100 : ℝ)) := by
    rw [div_le_iff₀ hR1_pos]
    calc (1 : ℝ) = (X : ℝ) ^ (-(47 / 100 : ℝ)) * (X : ℝ) ^ (47 / 100 : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
      _ = 2 * (X : ℝ) ^ (-(47 / 100 : ℝ)) * ((1 / 2 : ℝ) * (X : ℝ) ^ (47 / 100 : ℝ)) := by ring
      _ ≤ 2 * (X : ℝ) ^ (-(47 / 100 : ℝ)) * (R₁ : ℝ) := mul_le_mul_of_nonneg_left hR1_lo (by positivity)
  have hinv_U : (1 : ℝ) / (U : ℝ) ≤ 2 * (X : ℝ) ^ (-(9 / 100 : ℝ)) := by
    rw [div_le_iff₀ hU_pos]
    calc (1 : ℝ) = (X : ℝ) ^ (-(9 / 100 : ℝ)) * (X : ℝ) ^ (9 / 100 : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
      _ = 2 * (X : ℝ) ^ (-(9 / 100 : ℝ)) * ((1 / 2 : ℝ) * (X : ℝ) ^ (9 / 100 : ℝ)) := by ring
      _ ≤ 2 * (X : ℝ) ^ (-(9 / 100 : ℝ)) * (U : ℝ) := mul_le_mul_of_nonneg_left hU_lo (by positivity)
  have hQ_rpow : (Q₂ : ℝ) ≤ 2 * (X : ℝ) ^ (53 / 100 : ℝ) := by
    calc (Q₂ : ℝ) ≤ (X : ℝ) * ((1 : ℝ) / (R₁ : ℝ)) := by rw [← div_eq_mul_one_div]; exact hQ2_le
      _ ≤ (X : ℝ) * (2 * (X : ℝ) ^ (-(47 / 100 : ℝ))) := mul_le_mul_of_nonneg_left hinv_R1 hXpos.le
      _ = 2 * ((X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-(47 / 100 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = 2 * (X : ℝ) ^ (53 / 100 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
  have hH_rpow : (H : ℝ) ≤ 96 * (K : ℝ) * (X : ℝ) ^ (32 / 1000 : ℝ) := by
    calc (H : ℝ) ≤ 48 * (K : ℝ) * ((D : ℝ) * ((1 : ℝ) / (R₁ : ℝ))) * (X : ℝ) ^ (1 / 500 : ℝ) := by
          rw [← div_eq_mul_one_div]; exact hH_le
      _ ≤ 48 * (K : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) * (2 * (X : ℝ) ^ (-(47 / 100 : ℝ)))) * (X : ℝ) ^ (1 / 500 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul hD_le hinv_R1 (by positivity) (by positivity)) (by positivity)
      _ = 96 * (K : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (-(47 / 100 : ℝ)) * (X : ℝ) ^ (1 / 500 : ℝ)) := by ring
      _ = 96 * (K : ℝ) * (X : ℝ) ^ (32 / 1000 : ℝ) := by
          rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
  have hQ_div_U : (Q₂ : ℝ) / (U : ℝ) ≤ 4 * (X : ℝ) ^ (44 / 100 : ℝ) := by
    calc (Q₂ : ℝ) / (U : ℝ) = (Q₂ : ℝ) * ((1 : ℝ) / (U : ℝ)) := div_eq_mul_one_div _ _
      _ ≤ (2 * (X : ℝ) ^ (53 / 100 : ℝ)) * (2 * (X : ℝ) ^ (-(9 / 100 : ℝ))) :=
          mul_le_mul hQ_rpow hinv_U (by positivity) (by positivity)
      _ = 4 * ((X : ℝ) ^ (53 / 100 : ℝ) * (X : ℝ) ^ (-(9 / 100 : ℝ))) := by ring
      _ = 4 * (X : ℝ) ^ (44 / 100 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
  have hsqrtQ : Real.sqrt (Q₂ : ℝ) ≤ 2 * (X : ℝ) ^ (265 / 1000 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc (Q₂ : ℝ) ^ (1 / 2 : ℝ) ≤ (2 * (X : ℝ) ^ (53 / 100 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hQ_rpow (by norm_num)
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (265 / 1000 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hXpos.le]; norm_num
      _ ≤ 2 * (X : ℝ) ^ (265 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2))
            (by positivity)
  have hK_le_K2 : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hpow_le : ∀ {a : ℝ}, a ≤ 987 / 1000 → (X : ℝ) ^ a ≤ (X : ℝ) ^ (987 / 1000 : ℝ) :=
    fun ha => Real.rpow_le_rpow_of_exponent_le hX1 ha
  -- Term 1 & Term 2: H * D * U^2 * sqrt Q2 and H * D * sqrt Q2.
  have ht1 : (H : ℝ) * (D : ℝ) * (U : ℝ) ^ 2 * Real.sqrt (Q₂ : ℝ) ≤ 200 * (K : ℝ) ^ 2 * (X : ℝ) ^ (987 / 1000 : ℝ) := by
    have hU2 : (U : ℝ) ^ 2 ≤ (X : ℝ) ^ (18 / 100 : ℝ) := by
      calc (U : ℝ) ^ 2 ≤ ((X : ℝ) ^ (9 / 100 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hU_hi 2
        _ = (X : ℝ) ^ (18 / 100 : ℝ) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ (9 / 100 : ℝ)) 2, ← Real.rpow_mul hXpos.le]; norm_num
    calc (H : ℝ) * (D : ℝ) * (U : ℝ) ^ 2 * Real.sqrt (Q₂ : ℝ)
        ≤ (96 * (K : ℝ) * (X : ℝ) ^ (32 / 1000 : ℝ)) * (X : ℝ) ^ (1 / 2 : ℝ) *
            (X : ℝ) ^ (18 / 100 : ℝ) * (2 * (X : ℝ) ^ (265 / 1000 : ℝ)) := by
          apply mul_le_mul _ hsqrtQ (Real.sqrt_nonneg _) (by positivity)
          apply mul_le_mul _ hU2 (sq_nonneg _) (by positivity)
          exact mul_le_mul hH_rpow hD_le (Nat.cast_nonneg _) (by positivity)
      _ = 192 * (K : ℝ) * ((X : ℝ) ^ (32 / 1000 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) *
            (X : ℝ) ^ (18 / 100 : ℝ) * (X : ℝ) ^ (265 / 1000 : ℝ)) := by ring
      _ = 192 * (K : ℝ) * (X : ℝ) ^ (977 / 1000 : ℝ) := by
          rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
      _ ≤ 200 * (K : ℝ) ^ 2 * (X : ℝ) ^ (987 / 1000 : ℝ) := by
          apply mul_le_mul _ (hpow_le (by norm_num)) (by positivity) (by positivity)
          linarith
  have ht2 : (H : ℝ) * (D : ℝ) * Real.sqrt (Q₂ : ℝ) ≤ 200 * (K : ℝ) ^ 2 * (X : ℝ) ^ (987 / 1000 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (U : ℝ) ^ 2 := by
      have hU_nat : 1 ≤ U := by exact_mod_cast hU_pos
      exact one_le_pow₀ (by exact_mod_cast hU_nat)
    calc (H : ℝ) * (D : ℝ) * Real.sqrt (Q₂ : ℝ)
        ≤ (H : ℝ) * (D : ℝ) * (U : ℝ) ^ 2 * Real.sqrt (Q₂ : ℝ) := by
          have : (H : ℝ) * (D : ℝ) * 1 * Real.sqrt (Q₂ : ℝ) ≤ (H : ℝ) * (D : ℝ) * (U : ℝ) ^ 2 * Real.sqrt (Q₂ : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (Real.sqrt_nonneg _)
          linarith
      _ ≤ 200 * (K : ℝ) ^ 2 * (X : ℝ) ^ (987 / 1000 : ℝ) := ht1
  -- Term 3: sqrt((Q2 / U) * D^3 * H)
  have ht3 : Real.sqrt ((Q₂ : ℝ) / (U : ℝ) * (D : ℝ) ^ 3 * (H : ℝ)) ≤
      200 * (K : ℝ) ^ 2 * (X : ℝ) ^ (987 / 1000 : ℝ) := by
    have hD3 : (D : ℝ) ^ 3 ≤ (X : ℝ) ^ (3 / 2 : ℝ) := by
      calc (D : ℝ) ^ 3 ≤ ((X : ℝ) ^ (1 / 2 : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le 3
        _ = (X : ℝ) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hXpos.le]; norm_num
    have hin : (Q₂ : ℝ) / (U : ℝ) * (D : ℝ) ^ 3 * (H : ℝ) ≤
        (200 * (K : ℝ) ^ 2 * (X : ℝ) ^ (987 / 1000 : ℝ)) ^ 2 := by
      have hsqR : (200 * (K : ℝ) ^ 2 * (X : ℝ) ^ (987 / 1000 : ℝ)) ^ 2 =
          40000 * (K : ℝ) ^ 4 * (X : ℝ) ^ (1974 / 1000 : ℝ) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (987 / 1000 : ℝ)) 2,
          ← Real.rpow_mul hXpos.le]; ring_nf
      rw [hsqR]
      calc (Q₂ : ℝ) / (U : ℝ) * (D : ℝ) ^ 3 * (H : ℝ)
          ≤ (4 * (X : ℝ) ^ (44 / 100 : ℝ)) * (X : ℝ) ^ (3 / 2 : ℝ) * (96 * (K : ℝ) * (X : ℝ) ^ (32 / 1000 : ℝ)) :=
            mul_le_mul (mul_le_mul hQ_div_U hD3 (by positivity) (by positivity)) hH_rpow (Nat.cast_nonneg _) (by positivity)
        _ = 384 * (K : ℝ) * ((X : ℝ) ^ (44 / 100 : ℝ) * (X : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (32 / 1000 : ℝ)) := by ring
        _ = 384 * (K : ℝ) * (X : ℝ) ^ (1972 / 1000 : ℝ) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
        _ ≤ 40000 * (K : ℝ) ^ 4 * (X : ℝ) ^ (1974 / 1000 : ℝ) := by
            have hK4 : (K : ℝ) ≤ (K : ℝ) ^ 4 := by
              have : (1 : ℝ) ≤ (K : ℝ) ^ 3 := one_le_pow₀ hK1
              calc (K : ℝ) = (K : ℝ) * 1 := (mul_one _).symm
                _ ≤ (K : ℝ) * (K : ℝ) ^ 3 := mul_le_mul_of_nonneg_left this (by linarith)
                _ = (K : ℝ) ^ 4 := by ring
            apply mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
              (by positivity) (by positivity)
    exact (Real.sqrt_le_sqrt hin).trans_eq (Real.sqrt_sq (by positivity))
  -- Term 4: (Q2 / U) * D * sqrt H
  have hsqrtH : Real.sqrt (H : ℝ) ≤ 10 * (K : ℝ) * (X : ℝ) ^ (16 / 1000 : ℝ) := by
    have hin : (H : ℝ) ≤ (10 * (K : ℝ) * (X : ℝ) ^ (16 / 1000 : ℝ)) ^ 2 := by
      have hsq : (10 * (K : ℝ) * (X : ℝ) ^ (16 / 1000 : ℝ)) ^ 2 = 100 * (K : ℝ) ^ 2 * (X : ℝ) ^ (32 / 1000 : ℝ) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (16 / 1000 : ℝ)) 2,
          ← Real.rpow_mul hXpos.le]; ring_nf
      rw [hsq]
      exact hH_rpow.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    exact (Real.sqrt_le_sqrt hin).trans_eq (Real.sqrt_sq (by positivity))
  have ht4 : (Q₂ : ℝ) / (U : ℝ) * (D : ℝ) * Real.sqrt (H : ℝ) ≤
      200 * (K : ℝ) ^ 2 * (X : ℝ) ^ (987 / 1000 : ℝ) := by
    calc (Q₂ : ℝ) / (U : ℝ) * (D : ℝ) * Real.sqrt (H : ℝ)
        ≤ (4 * (X : ℝ) ^ (44 / 100 : ℝ)) * (X : ℝ) ^ (1 / 2 : ℝ) * (10 * (K : ℝ) * (X : ℝ) ^ (16 / 1000 : ℝ)) :=
          mul_le_mul (mul_le_mul hQ_div_U hD_le (Nat.cast_nonneg _) (by positivity)) hsqrtH (Real.sqrt_nonneg _) (by positivity)
      _ = 40 * (K : ℝ) * ((X : ℝ) ^ (44 / 100 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (16 / 1000 : ℝ)) := by ring
      _ = 40 * (K : ℝ) * (X : ℝ) ^ (956 / 1000 : ℝ) := by
          rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
      _ ≤ 200 * (K : ℝ) ^ 2 * (X : ℝ) ^ (987 / 1000 : ℝ) :=
          mul_le_mul (by linarith) (hpow_le (by norm_num)) (by positivity) (by positivity)
  -- Helper: sqrt(H * Q2) <= 16 * K * X^(281/1000).
  have hsqrtHQ : Real.sqrt ((H : ℝ) * (Q₂ : ℝ)) ≤ 16 * (K : ℝ) * (X : ℝ) ^ (281 / 1000 : ℝ) := by
    have hin : (H : ℝ) * (Q₂ : ℝ) ≤ (16 * (K : ℝ) * (X : ℝ) ^ (281 / 1000 : ℝ)) ^ 2 := by
      have hsq : (16 * (K : ℝ) * (X : ℝ) ^ (281 / 1000 : ℝ)) ^ 2 = 256 * (K : ℝ) ^ 2 * (X : ℝ) ^ (562 / 1000 : ℝ) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (281 / 1000 : ℝ)) 2,
          ← Real.rpow_mul hXpos.le]; ring_nf
      rw [hsq]
      calc (H : ℝ) * (Q₂ : ℝ) ≤ (96 * (K : ℝ) * (X : ℝ) ^ (32 / 1000 : ℝ)) * (2 * (X : ℝ) ^ (53 / 100 : ℝ)) :=
            mul_le_mul hH_rpow hQ_rpow (Nat.cast_nonneg _) (by positivity)
        _ = 192 * (K : ℝ) * ((X : ℝ) ^ (32 / 1000 : ℝ) * (X : ℝ) ^ (53 / 100 : ℝ)) := by ring
        _ = 192 * (K : ℝ) * (X : ℝ) ^ (562 / 1000 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
        _ ≤ 256 * (K : ℝ) ^ 2 * (X : ℝ) ^ (562 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact (Real.sqrt_le_sqrt hin).trans_eq (Real.sqrt_sq (by positivity))
  -- Term 5: sqrt((Q2 / U) * D^2 * H^2 * sqrt(H * Q2))
  have ht5 : Real.sqrt ((Q₂ : ℝ) / (U : ℝ) * (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (Q₂ : ℝ))) ≤
      1000 * (K : ℝ) ^ 2 * (X : ℝ) ^ (987 / 1000 : ℝ) := by
    have hD2 : (D : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 : ℝ) := by
      calc (D : ℝ) ^ 2 ≤ ((X : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le 2
        _ = (X : ℝ) ^ (1 : ℝ) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hXpos.le]; norm_num
    have hH2 : (H : ℝ) ^ 2 ≤ 9216 * (K : ℝ) ^ 2 * (X : ℝ) ^ (64 / 1000 : ℝ) := by
      calc (H : ℝ) ^ 2 ≤ (96 * (K : ℝ) * (X : ℝ) ^ (32 / 1000 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hH_rpow 2
        _ = 9216 * (K : ℝ) ^ 2 * (X : ℝ) ^ (64 / 1000 : ℝ) := by
            rw [mul_pow, mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (32 / 1000 : ℝ)) 2,
              ← Real.rpow_mul hXpos.le]; ring_nf
    have hin : (Q₂ : ℝ) / (U : ℝ) * (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (Q₂ : ℝ)) ≤
        (1000 * (K : ℝ) ^ 2 * (X : ℝ) ^ (987 / 1000 : ℝ)) ^ 2 := by
      have hsq : (1000 * (K : ℝ) ^ 2 * (X : ℝ) ^ (987 / 1000 : ℝ)) ^ 2 =
          1000000 * (K : ℝ) ^ 4 * (X : ℝ) ^ (1974 / 1000 : ℝ) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (987 / 1000 : ℝ)) 2,
          ← Real.rpow_mul hXpos.le]; ring_nf
      rw [hsq]
      calc (Q₂ : ℝ) / (U : ℝ) * (D : ℝ) ^ 2 * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (Q₂ : ℝ))
          ≤ (4 * (X : ℝ) ^ (44 / 100 : ℝ)) * (X : ℝ) ^ (1 : ℝ) *
              (9216 * (K : ℝ) ^ 2 * (X : ℝ) ^ (64 / 1000 : ℝ)) * (16 * (K : ℝ) * (X : ℝ) ^ (281 / 1000 : ℝ)) := by
            apply mul_le_mul _ hsqrtHQ (Real.sqrt_nonneg _) (by positivity)
            apply mul_le_mul _ hH2 (sq_nonneg _) (by positivity)
            exact mul_le_mul hQ_div_U hD2 (sq_nonneg _) (by positivity)
        _ = 589824 * (K : ℝ) ^ 3 * ((X : ℝ) ^ (44 / 100 : ℝ) * (X : ℝ) ^ (1 : ℝ) *
              (X : ℝ) ^ (64 / 1000 : ℝ) * (X : ℝ) ^ (281 / 1000 : ℝ)) := by ring
        _ = 589824 * (K : ℝ) ^ 3 * (X : ℝ) ^ (1785 / 1000 : ℝ) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
        _ ≤ 1000000 * (K : ℝ) ^ 4 * (X : ℝ) ^ (1974 / 1000 : ℝ) := by
            have hK34 : (K : ℝ) ^ 3 ≤ (K : ℝ) ^ 4 := by
              calc (K : ℝ) ^ 3 = (K : ℝ) ^ 3 * 1 := (mul_one _).symm
                _ ≤ (K : ℝ) ^ 3 * (K : ℝ) := mul_le_mul_of_nonneg_left hK1 (by positivity)
                _ = (K : ℝ) ^ 4 := by ring
            have hcoef : 589824 * (K : ℝ) ^ 3 ≤ 1000000 * (K : ℝ) ^ 4 :=
              mul_le_mul (by norm_num) hK34 (by positivity) (by norm_num)
            exact mul_le_mul hcoef (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
              (by positivity) (by positivity)
    exact (Real.sqrt_le_sqrt hin).trans_eq (Real.sqrt_sq (by positivity))
  -- Term 6: (Q2 / U) * sqrt(D * H^2 * sqrt(H * Q2))
  have ht6 : (Q₂ : ℝ) / (U : ℝ) * Real.sqrt ((D : ℝ) * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (Q₂ : ℝ))) ≤
      2000 * (K : ℝ) ^ 2 * (X : ℝ) ^ (987 / 1000 : ℝ) := by
    have hH2 : (H : ℝ) ^ 2 ≤ 9216 * (K : ℝ) ^ 2 * (X : ℝ) ^ (64 / 1000 : ℝ) := by
      calc (H : ℝ) ^ 2 ≤ (96 * (K : ℝ) * (X : ℝ) ^ (32 / 1000 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hH_rpow 2
        _ = 9216 * (K : ℝ) ^ 2 * (X : ℝ) ^ (64 / 1000 : ℝ) := by
            rw [mul_pow, mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (32 / 1000 : ℝ)) 2,
              ← Real.rpow_mul hXpos.le]; ring_nf
    have hrad : Real.sqrt ((D : ℝ) * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (Q₂ : ℝ))) ≤
        500 * (K : ℝ) ^ 2 * (X : ℝ) ^ (423 / 1000 : ℝ) := by
      have hin : (D : ℝ) * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (Q₂ : ℝ)) ≤
          (500 * (K : ℝ) ^ 2 * (X : ℝ) ^ (423 / 1000 : ℝ)) ^ 2 := by
        have hsq : (500 * (K : ℝ) ^ 2 * (X : ℝ) ^ (423 / 1000 : ℝ)) ^ 2 =
            250000 * (K : ℝ) ^ 4 * (X : ℝ) ^ (846 / 1000 : ℝ) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (423 / 1000 : ℝ)) 2,
            ← Real.rpow_mul hXpos.le]; ring_nf
        rw [hsq]
        calc (D : ℝ) * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (Q₂ : ℝ))
            ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (9216 * (K : ℝ) ^ 2 * (X : ℝ) ^ (64 / 1000 : ℝ)) *
                (16 * (K : ℝ) * (X : ℝ) ^ (281 / 1000 : ℝ)) :=
              mul_le_mul (mul_le_mul hD_le hH2 (sq_nonneg _) (by positivity)) hsqrtHQ (Real.sqrt_nonneg _) (by positivity)
          _ = 147456 * (K : ℝ) ^ 3 * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (64 / 1000 : ℝ) * (X : ℝ) ^ (281 / 1000 : ℝ)) := by ring
          _ = 147456 * (K : ℝ) ^ 3 * (X : ℝ) ^ (845 / 1000 : ℝ) := by
              rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
          _ ≤ 250000 * (K : ℝ) ^ 4 * (X : ℝ) ^ (846 / 1000 : ℝ) := by
              have hK34 : (K : ℝ) ^ 3 ≤ (K : ℝ) ^ 4 := by
                calc (K : ℝ) ^ 3 = (K : ℝ) ^ 3 * 1 := (mul_one _).symm
                  _ ≤ (K : ℝ) ^ 3 * (K : ℝ) := mul_le_mul_of_nonneg_left hK1 (by positivity)
                  _ = (K : ℝ) ^ 4 := by ring
              have hcoef : 147456 * (K : ℝ) ^ 3 ≤ 250000 * (K : ℝ) ^ 4 :=
                mul_le_mul (by norm_num) hK34 (by positivity) (by norm_num)
              exact mul_le_mul hcoef (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
                (by positivity) (by positivity)
      exact (Real.sqrt_le_sqrt hin).trans_eq (Real.sqrt_sq (by positivity))
    calc (Q₂ : ℝ) / (U : ℝ) * Real.sqrt ((D : ℝ) * (H : ℝ) ^ 2 * Real.sqrt ((H : ℝ) * (Q₂ : ℝ)))
        ≤ (4 * (X : ℝ) ^ (44 / 100 : ℝ)) * (500 * (K : ℝ) ^ 2 * (X : ℝ) ^ (423 / 1000 : ℝ)) :=
          mul_le_mul hQ_div_U hrad (Real.sqrt_nonneg _) (by positivity)
      _ = 2000 * (K : ℝ) ^ 2 * ((X : ℝ) ^ (44 / 100 : ℝ) * (X : ℝ) ^ (423 / 1000 : ℝ)) := by ring
      _ = 2000 * (K : ℝ) ^ 2 * (X : ℝ) ^ (863 / 1000 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
      _ ≤ 2000 * (K : ℝ) ^ 2 * (X : ℝ) ^ (987 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_left (hpow_le (by norm_num)) (by positivity)
  -- Helper: sqrt(Q2 * sqrt Q2) <= 2 * X^(398/1000).
  have hQ34 : Real.sqrt ((Q₂ : ℝ) * Real.sqrt (Q₂ : ℝ)) ≤ 2 * (X : ℝ) ^ (398 / 1000 : ℝ) := by
    have hin : (Q₂ : ℝ) * Real.sqrt (Q₂ : ℝ) ≤ (2 * (X : ℝ) ^ (398 / 1000 : ℝ)) ^ 2 := by
      have hsq : (2 * (X : ℝ) ^ (398 / 1000 : ℝ)) ^ 2 = 4 * (X : ℝ) ^ (796 / 1000 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (398 / 1000 : ℝ)) 2, ← Real.rpow_mul hXpos.le]; ring_nf
      rw [hsq]
      calc (Q₂ : ℝ) * Real.sqrt (Q₂ : ℝ)
          ≤ (2 * (X : ℝ) ^ (53 / 100 : ℝ)) * (2 * (X : ℝ) ^ (265 / 1000 : ℝ)) :=
            mul_le_mul hQ_rpow hsqrtQ (Real.sqrt_nonneg _) (by positivity)
        _ = 4 * ((X : ℝ) ^ (53 / 100 : ℝ) * (X : ℝ) ^ (265 / 1000 : ℝ)) := by ring
        _ = 4 * (X : ℝ) ^ (795 / 1000 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
        _ ≤ 4 * (X : ℝ) ^ (796 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)) (by norm_num)
    exact (Real.sqrt_le_sqrt hin).trans_eq (Real.sqrt_sq (by positivity))
  -- Term 7: sqrt(D^3 * H^2 * sqrt(Q2 * sqrt Q2))
  have ht7 : Real.sqrt ((D : ℝ) ^ 3 * (H : ℝ) ^ 2 * Real.sqrt ((Q₂ : ℝ) * Real.sqrt (Q₂ : ℝ))) ≤
      200 * (K : ℝ) ^ 2 * (X : ℝ) ^ (987 / 1000 : ℝ) := by
    have hD3 : (D : ℝ) ^ 3 ≤ (X : ℝ) ^ (3 / 2 : ℝ) := by
      calc (D : ℝ) ^ 3 ≤ ((X : ℝ) ^ (1 / 2 : ℝ)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le 3
        _ = (X : ℝ) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hXpos.le]; norm_num
    have hH2 : (H : ℝ) ^ 2 ≤ 9216 * (K : ℝ) ^ 2 * (X : ℝ) ^ (64 / 1000 : ℝ) := by
      calc (H : ℝ) ^ 2 ≤ (96 * (K : ℝ) * (X : ℝ) ^ (32 / 1000 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hH_rpow 2
        _ = 9216 * (K : ℝ) ^ 2 * (X : ℝ) ^ (64 / 1000 : ℝ) := by
            rw [mul_pow, mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (32 / 1000 : ℝ)) 2,
              ← Real.rpow_mul hXpos.le]; ring_nf
    have hin : (D : ℝ) ^ 3 * (H : ℝ) ^ 2 * Real.sqrt ((Q₂ : ℝ) * Real.sqrt (Q₂ : ℝ)) ≤
        (200 * (K : ℝ) ^ 2 * (X : ℝ) ^ (987 / 1000 : ℝ)) ^ 2 := by
      have hsq : (200 * (K : ℝ) ^ 2 * (X : ℝ) ^ (987 / 1000 : ℝ)) ^ 2 =
          40000 * (K : ℝ) ^ 4 * (X : ℝ) ^ (1974 / 1000 : ℝ) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ (987 / 1000 : ℝ)) 2,
          ← Real.rpow_mul hXpos.le]; ring_nf
      rw [hsq]
      calc (D : ℝ) ^ 3 * (H : ℝ) ^ 2 * Real.sqrt ((Q₂ : ℝ) * Real.sqrt (Q₂ : ℝ))
          ≤ (X : ℝ) ^ (3 / 2 : ℝ) * (9216 * (K : ℝ) ^ 2 * (X : ℝ) ^ (64 / 1000 : ℝ)) *
              (2 * (X : ℝ) ^ (398 / 1000 : ℝ)) :=
            mul_le_mul (mul_le_mul hD3 hH2 (sq_nonneg _) (by positivity)) hQ34 (Real.sqrt_nonneg _) (by positivity)
        _ = 18432 * (K : ℝ) ^ 2 * ((X : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (64 / 1000 : ℝ) * (X : ℝ) ^ (398 / 1000 : ℝ)) := by ring
        _ = 18432 * (K : ℝ) ^ 2 * (X : ℝ) ^ (1962 / 1000 : ℝ) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
        _ ≤ 40000 * (K : ℝ) ^ 4 * (X : ℝ) ^ (1974 / 1000 : ℝ) := by
            have hK24 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 4 := by
              calc (K : ℝ) ^ 2 = (K : ℝ) ^ 2 * 1 := (mul_one _).symm
                _ ≤ (K : ℝ) ^ 2 * (K : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hK1) (sq_nonneg _)
                _ = (K : ℝ) ^ 4 := by ring
            apply mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
              (by positivity) (by positivity)
    exact (Real.sqrt_le_sqrt hin).trans_eq (Real.sqrt_sq (by positivity))
  -- Term 8: D * H * sqrt(Q2 * sqrt Q2)
  have ht8 : (D : ℝ) * (H : ℝ) * Real.sqrt ((Q₂ : ℝ) * Real.sqrt (Q₂ : ℝ)) ≤
      200 * (K : ℝ) ^ 2 * (X : ℝ) ^ (987 / 1000 : ℝ) := by
    calc (D : ℝ) * (H : ℝ) * Real.sqrt ((Q₂ : ℝ) * Real.sqrt (Q₂ : ℝ))
        ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (96 * (K : ℝ) * (X : ℝ) ^ (32 / 1000 : ℝ)) * (2 * (X : ℝ) ^ (398 / 1000 : ℝ)) :=
          mul_le_mul (mul_le_mul hD_le hH_rpow (Nat.cast_nonneg _) (by positivity)) hQ34 (Real.sqrt_nonneg _) (by positivity)
      _ = 192 * (K : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (32 / 1000 : ℝ) * (X : ℝ) ^ (398 / 1000 : ℝ)) := by ring
      _ = 192 * (K : ℝ) * (X : ℝ) ^ (930 / 1000 : ℝ) := by
          rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
      _ ≤ 200 * (K : ℝ) ^ 2 * (X : ℝ) ^ (987 / 1000 : ℝ) :=
          mul_le_mul (by linarith) (hpow_le (by norm_num)) (by positivity) (by positivity)
  unfold vaughanMainTerms
  have hnn : 0 ≤ (K : ℝ) ^ 2 * (X : ℝ) ^ (987 / 1000 : ℝ) := by positivity
  linarith

/-- Per-rectangle Range 1 bound for large X. -/
lemma rect_range1_asymp {A Y₀ X R₁ R₂ Q₁ Q₂ : ℕ} {M_sw C_R2 : ℝ}
    (h : BigXData A Y₀ X M_sw C_R2) (hMsw_pos : 0 < M_sw)
    (hsw_global : ∀ (Y₁ Y₂ q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      Y₀ ≤ Y₁ → Y₁ ≤ Y₂ → Y₂ ≤ 2 * Y₁ →
      2 ≤ q → (q : ℝ) ≤ (Real.log (Y₂ : ℝ)) ^ ((2 * A + 35 : ℕ) : ℝ) → χ.IsPrimitive →
      ‖∑ p ∈ (Finset.Ioc Y₁ Y₂).filter Nat.Prime, χ (p : ZMod q)‖ ≤
        M_sw * (Y₂ : ℝ) / (Real.log (Y₂ : ℝ)) ^ ((4 * A + 60 : ℕ) : ℝ))
    (hR1_lo : rMin X - 1 ≤ R₁) (hR_lt : R₁ < R₂) (hR2_hi : R₂ ≤ rMax X)
    (hL_hi : R₂ - R₁ ≤ 2 * R₁ / Kparam A X)
    (hQ1_lo : X / (2 * R₁) ≤ Q₁) (hQ_lt : Q₁ < Q₂) (hQ2_hi : Q₂ ≤ X / R₂) (hQ2_lt : Q₂ < 2 * Q₁) :
    ∑ d ∈ (Finset.Icc 1 (D0param A X)).filter Odd,
        |disc (primeRect (Finset.Ioc R₁ R₂) (Finset.Ioc Q₁ Q₂)) d| ≤
      (X : ℝ) / ((Kparam A X : ℝ) * (Real.log (X : ℝ)) ^ (A + 4 : ℕ)) := by
  set K := Kparam A X
  set D₀ := D0param A X
  set F₀ := F0param A X
  set lx := Real.log (X : ℝ)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by have := h.hX64; omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by have := h.hX64; omega)
  have hlx16 : 16 ≤ lx := h.hlog16
  have hlx_pos : 0 < lx := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by have := h.hK_ge; omega)
  have hR1_pos : (0 : ℝ) < (R₁ : ℝ) := by
    have h1 : ((rMin X - 1 : ℕ) : ℝ) ≤ (R₁ : ℝ) := by exact_mod_cast hR1_lo
    exact lt_of_lt_of_le (by positivity) (h.hrMin_sub_lo.trans h1)
  have hR1_ge : (1 / 2 : ℝ) * (X : ℝ) ^ (47 / 100 : ℝ) ≤ (R₁ : ℝ) :=
    h.hrMin_sub_lo.trans (by exact_mod_cast hR1_lo)
  have hR1_le : (R₁ : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ) :=
    (by exact_mod_cast (le_trans hR_lt.le hR2_hi) : (R₁ : ℝ) ≤ (rMax X : ℝ)).trans h.hrMax_hi
  have hQ1_ge_qLo : X / (2 * rMax X) ≤ Q₁ :=
    (Nat.div_le_div_left (Nat.mul_le_mul_left 2 (le_trans hR_lt.le hR2_hi)) (by
      have : 0 < R₁ := by exact_mod_cast hR1_pos
      omega)).trans hQ1_lo
  have hQ2_ge_sqrt : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (Q₂ : ℝ) :=
    h.hsqrt_le_qLo.trans (by exact_mod_cast (le_trans hQ1_ge_qLo hQ_lt.le))
  have hlogQ2_ge : (1 / 2 : ℝ) * lx ≤ Real.log (Q₂ : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hQ2_ge_sqrt
    rw [Real.log_rpow hXpos] at h1; exact h1
  have hQ2_le_XR1 : (Q₂ : ℝ) ≤ (X : ℝ) / (R₁ : ℝ) := by
    have h1 : Q₂ ≤ X / R₁ := hQ2_hi.trans (Nat.div_le_div_left hR_lt.le (by exact_mod_cast hR1_pos))
    rw [le_div_iff₀ hR1_pos]
    exact_mod_cast (Nat.mul_le_mul_right R₁ h1).trans (by rw [mul_comm]; exact Nat.mul_div_le X R₁)
  have hQlen_le : ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (X : ℝ) / (R₁ : ℝ) :=
    (by exact_mod_cast Nat.sub_le Q₂ Q₁ : ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (Q₂ : ℝ)).trans hQ2_le_XR1
  have hL_le : ((R₂ - R₁ : ℕ) : ℝ) ≤ 2 * (R₁ : ℝ) / (K : ℝ) := by
    have h1 : ((R₂ - R₁ : ℕ) : ℝ) ≤ ((2 * R₁ / K : ℕ) : ℝ) := by exact_mod_cast hL_hi
    refine h1.trans ?_
    rw [le_div_iff₀ hK_pos]; exact_mod_cast Nat.div_mul_le_self (2 * R₁) K
  have hLQ_le : ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) ≤ 2 * (X : ℝ) / (K : ℝ) := by
    calc ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)
        ≤ (2 * (R₁ : ℝ) / (K : ℝ)) * ((X : ℝ) / (R₁ : ℝ)) :=
          mul_le_mul hL_le hQlen_le (Nat.cast_nonneg _) (by positivity)
      _ = 2 * (X : ℝ) / (K : ℝ) := by field_simp [hR1_pos.ne', hK_pos.ne']
  -- Siegel-Walfisz bound on (Q1, Q2].
  let Msw : ℝ := M_sw * (Q₂ : ℝ) / (Real.log (Q₂ : ℝ)) ^ ((4 * A + 60 : ℕ) : ℝ)
  have hlogQ2_pos : 0 < Real.log (Q₂ : ℝ) := by linarith
  have hsw_rect : ∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f),
      2 ≤ f → f ≤ F₀ → χ.IsPrimitive →
      ‖∑ q ∈ (Finset.Ioc Q₁ Q₂).filter Nat.Prime, χ (q : ZMod f)‖ ≤ Msw := by
    intro f _ χ hf2 hfF hprim
    have hf_le : (f : ℝ) ≤ (Real.log (Q₂ : ℝ)) ^ ((2 * A + 35 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact (by exact_mod_cast hfF : (f : ℝ) ≤ (F₀ : ℝ)).trans
        (h.hF0_sw.trans (pow_le_pow_left₀ (by positivity) hlogQ2_ge (2 * A + 35)))
    exact hsw_global Q₁ Q₂ f χ (le_trans h.hY0_le_qLo hQ1_ge_qLo) hQ_lt.le hQ2_lt.le hf2 hf_le hprim
  have hD0_le_sqrt : D₀ ≤ Nat.sqrt X := by
    have hD0_le : (D₀ : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact h.hD0_hi.trans (div_le_self (by positivity) (one_le_pow₀ (by linarith)))
    have hsq : (D₀ : ℝ) ^ 2 ≤ (X : ℝ) := by
      calc (D₀ : ℝ) ^ 2 ≤ (Real.sqrt (X : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD0_le 2
        _ = (X : ℝ) := Real.sq_sqrt hXpos.le
    have hnat : D₀ * D₀ ≤ X := by rw [← sq]; exact_mod_cast hsq
    exact Nat.le_sqrt.mpr hnat
  have hD0_lt_Q1 : D₀ < Q₁ := lt_of_le_of_lt hD0_le_sqrt (lt_of_lt_of_le (by have := h.h4sqrt_lt_qLo; omega) hQ1_ge_qLo)
  have hD0_lt_R1sq : D₀ < R₁ ^ 2 := lt_of_lt_of_le h.hD0_lt_rMin_sq (Nat.pow_le_pow_left hR1_lo 2)
  have hr1 := range1_rect_sum_bound D₀ F₀ R₁ R₂ Q₁ Q₂ Msw h.hF0_ge (by have := h.h2F0_D0; omega)
    hR_lt hQ_lt hD0_lt_Q1 hD0_lt_R1sq (by dsimp only [Msw]; positivity) hsw_rect
  refine hr1.trans ?_
  -- Bound the outer log factors and each inner piece cleanly.
  have hD0_le_X : (D₀ : ℝ) ≤ (X : ℝ) := by
    have : (D₀ : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
      h.hD0_hi.trans (div_le_self (by positivity) (one_le_pow₀ (by linarith)))
    exact this.trans ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hD0_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast (show 0 < D₀ by have := h.hD0_ge; omega)
  have hlogD0 : Real.log (D₀ : ℝ) ≤ lx := Real.log_le_log hD0_pos hD0_le_X
  have hlogD0_nn : 0 ≤ Real.log (D₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ D₀ by have := h.hD0_ge; omega))
  have houter : (2 * Real.log (D₀ : ℝ) + 1) ^ 2 * (Real.log (D₀ : ℝ) + 1) ≤ 12 * lx ^ 3 := by
    have h1 : 2 * Real.log (D₀ : ℝ) + 1 ≤ 3 * lx := by linarith
    have h2 : Real.log (D₀ : ℝ) + 1 ≤ 4 / 3 * lx := by linarith
    calc (2 * Real.log (D₀ : ℝ) + 1) ^ 2 * (Real.log (D₀ : ℝ) + 1)
        ≤ (3 * lx) ^ 2 * (4 / 3 * lx) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) h1 2) h2 (by linarith) (by positivity)
      _ = 12 * lx ^ 3 := by ring
  have hlog2D0 : ((Nat.log 2 D₀ + 1 : ℕ) : ℝ) ≤ 3 * lx := by
    have h1 := log2_le_two_log D₀ (by have := h.hD0_ge; omega)
    rw [Nat.cast_add, Nat.cast_one]; linarith
  -- Bound the small-conductor SW term.
  have hMsw_le : Msw ≤ M_sw * ((X : ℝ) / (R₁ : ℝ)) / lx ^ (4 * A + 59 : ℕ) := by
    dsimp only [Msw]
    rw [Real.rpow_natCast]
    have hden_ge : lx ^ (4 * A + 59 : ℕ) ≤ (Real.log (Q₂ : ℝ)) ^ (4 * A + 60 : ℕ) := by
      have h1 : lx ^ (4 * A + 59 : ℕ) * (2 : ℝ) ^ (4 * A + 60 : ℕ) ≤ lx ^ (4 * A + 60 : ℕ) := by
        calc lx ^ (4 * A + 59 : ℕ) * (2 : ℝ) ^ (4 * A + 60 : ℕ)
            ≤ lx ^ (4 * A + 59 : ℕ) * lx := mul_le_mul_of_nonneg_left h.hpow2_log (by positivity)
          _ = lx ^ (4 * A + 60 : ℕ) := by rw [← pow_succ]
      have h2 : lx ^ (4 * A + 59 : ℕ) ≤ ((1 / 2 : ℝ) * lx) ^ (4 * A + 60 : ℕ) := by
        rw [mul_pow, one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        exact h1
      exact h2.trans (pow_le_pow_left₀ (by positivity) hlogQ2_ge (4 * A + 60))
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hQ2_le_XR1 hMsw_pos.le) (by positivity) hden_ge
  have hMsw_const : M_sw ≤ lx := by
    have h1 : M_sw ≤ max 1 (max M_sw C_R2) := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : max 1 (max M_sw C_R2) * 1000000 ≤ lx := h.hconst
    have h3 : (0 : ℝ) ≤ max 1 (max M_sw C_R2) := by positivity
    linarith only [h1, h2, h3]
  have hsw_term : (F₀ : ℝ) * (((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw ≤ (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) := by
    have hL1 : ((R₂ - R₁ : ℕ) : ℝ) + 1 ≤ 4 * (R₁ : ℝ) / (K : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((R₂ - R₁ : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ R₂ - R₁ by omega)
      have h2 : 2 * (2 * (R₁ : ℝ) / (K : ℝ)) = 4 * (R₁ : ℝ) / (K : ℝ) := by ring
      linarith only [h1, hL_le, h2]
    calc (F₀ : ℝ) * (((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw
        ≤ lx ^ (2 * A + 30 : ℕ) * (4 * (R₁ : ℝ) / (K : ℝ)) * (lx * ((X : ℝ) / (R₁ : ℝ)) / lx ^ (4 * A + 59 : ℕ)) := by
          apply mul_le_mul (mul_le_mul h.hF0_hi hL1 (by positivity) (by positivity))
            (hMsw_le.trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hMsw_const (by positivity)) (by positivity)))
            (by dsimp only [Msw]; positivity) (by positivity)
      _ = 4 * (X : ℝ) / ((K : ℝ) * lx ^ (2 * A + 28 : ℕ)) := by
          have hpow : lx ^ (4 * A + 59 : ℕ) = lx ^ (2 * A + 30 : ℕ) * lx * lx ^ (2 * A + 28 : ℕ) := by
            rw [← pow_succ, ← pow_add]; congr 1; omega
          rw [hpow]; field_simp [hR1_pos.ne', hK_pos.ne', hlx_pos.ne']
      _ ≤ (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h4 : (4 : ℝ) * lx ^ (A + 10 : ℕ) ≤ lx ^ (2 * A + 28 : ℕ) := by
            calc (4 : ℝ) * lx ^ (A + 10 : ℕ) ≤ lx * lx ^ (A + 10 : ℕ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = lx ^ (A + 11 : ℕ) := by rw [← pow_succ']
              _ ≤ lx ^ (2 * A + 28 : ℕ) := pow_le_pow_right₀ (by linarith) (by omega)
          have hmul := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ (X : ℝ) * (K : ℝ))
          linarith
  -- Bound the large-conductor MLS term.
  have hL_le_X49 : ((R₂ - R₁ : ℕ) : ℝ) ≤ (X : ℝ) ^ (49 / 100 : ℝ) :=
    (by exact_mod_cast (Nat.sub_le R₂ R₁).trans hR2_hi : ((R₂ - R₁ : ℕ) : ℝ) ≤ (rMax X : ℝ)).trans h.hrMax_hi
  have hQ_le_X53 : ((Q₂ - Q₁ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ (53 / 100 : ℝ) := by
    have hinv : (1 : ℝ) / (R₁ : ℝ) ≤ 2 * (X : ℝ) ^ (-(47 / 100 : ℝ)) := by
      rw [div_le_iff₀ hR1_pos]
      calc (1 : ℝ) = 2 * (X : ℝ) ^ (-(47 / 100 : ℝ)) * ((1 / 2 : ℝ) * (X : ℝ) ^ (47 / 100 : ℝ)) := by
            have : (X : ℝ) ^ (-(47 / 100 : ℝ)) * (X : ℝ) ^ (47 / 100 : ℝ) = 1 := by rw [← Real.rpow_add hXpos]; norm_num
            linarith
        _ ≤ 2 * (X : ℝ) ^ (-(47 / 100 : ℝ)) * (R₁ : ℝ) := mul_le_mul_of_nonneg_left hR1_ge (by positivity)
    calc ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (X : ℝ) * ((1 : ℝ) / (R₁ : ℝ)) := by rw [← div_eq_mul_one_div]; exact hQlen_le
      _ ≤ (X : ℝ) * (2 * (X : ℝ) ^ (-(47 / 100 : ℝ))) := mul_le_mul_of_nonneg_left hinv hXpos.le
      _ = 2 * ((X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (-(47 / 100 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = 2 * (X : ℝ) ^ (53 / 100 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
  have hsqrtL : Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) ≤ (X : ℝ) ^ (245 / 1000 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc ((R₂ - R₁ : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ ((X : ℝ) ^ (49 / 100 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hL_le_X49 (by norm_num)
      _ = (X : ℝ) ^ (245 / 1000 : ℝ) := by rw [← Real.rpow_mul hXpos.le]; norm_num
  have hsqrtQ : Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) ≤ 2 * (X : ℝ) ^ (265 / 1000 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    calc ((Q₂ - Q₁ : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (2 * (X : ℝ) ^ (53 / 100 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hQ_le_X53 (by norm_num)
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (265 / 1000 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hXpos.le]; norm_num
      _ ≤ 2 * (X : ℝ) ^ (265 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right
            ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2))
            (by positivity)
  -- Helper: any power X^(8/10) is <= X / (1000 * K * lx^(A + 10)).
  have hX80_tiny : (X : ℝ) ^ (8 / 10 : ℝ) ≤ (X : ℝ) / (1000 * (K : ℝ) * lx ^ (A + 10 : ℕ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hcr : 1000 * (K : ℝ) * lx ^ (A + 10 : ℕ) ≤ (X : ℝ) ^ (2 / 10 : ℝ) := by
      have h1 : (K : ℝ) * lx ^ (A + 10 : ℕ) ≤ 2 * (X : ℝ) ^ (1 / 1000 : ℝ) := by
        calc (K : ℝ) * lx ^ (A + 10 : ℕ) ≤ (2 * lx ^ (A + 6 : ℕ)) * lx ^ (A + 10 : ℕ) :=
              mul_le_mul_of_nonneg_right h.hK_hi (by positivity)
          _ = 2 * lx ^ (2 * A + 16 : ℕ) := by rw [mul_assoc, ← pow_add]; congr 2; omega
          _ ≤ 2 * (X : ℝ) ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_left
              ((pow_le_pow_right₀ (by linarith) (by omega)).trans h.hlog_crush) (by norm_num)
      calc 1000 * (K : ℝ) * lx ^ (A + 10 : ℕ)
          = 1000 * ((K : ℝ) * lx ^ (A + 10 : ℕ)) := by ring
        _ ≤ 1000 * (2 * (X : ℝ) ^ (1 / 1000 : ℝ)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 2000 * (X : ℝ) ^ (1 / 1000 : ℝ) := by ring
        _ ≤ (X : ℝ) ^ (1 / 1000 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith [h.hX_pow]) (by positivity)
        _ = (X : ℝ) ^ (2 / 1000 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
        _ ≤ (X : ℝ) ^ (2 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    calc (X : ℝ) ^ (8 / 10 : ℝ) * (1000 * (K : ℝ) * lx ^ (A + 10 : ℕ))
        ≤ (X : ℝ) ^ (8 / 10 : ℝ) * (X : ℝ) ^ (2 / 10 : ℝ) := mul_le_mul_of_nonneg_left hcr (by positivity)
      _ = (X : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
  -- Critical term: D0 * sqrt(L * (Q2 - Q1)) <= 4 * X / (K * lx^(A + 14)).
  have hcrit : (D₀ : ℝ) * Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) ≤
      4 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 14 : ℕ)) := by
    have hsqrtLQ : Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) ≤
        2 * (X : ℝ) ^ (1 / 2 : ℝ) / Real.sqrt (K : ℝ) := by
      calc Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ))
          ≤ Real.sqrt (2 * (X : ℝ) / (K : ℝ)) := Real.sqrt_le_sqrt hLQ_le
        _ = Real.sqrt (2 * (X : ℝ)) / Real.sqrt (K : ℝ) := Real.sqrt_div (by positivity) (K : ℝ)
        _ = Real.sqrt 2 * Real.sqrt (X : ℝ) / Real.sqrt (K : ℝ) := by rw [Real.sqrt_mul (by norm_num)]
        _ ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) / Real.sqrt (K : ℝ) := by
            rw [Real.sqrt_eq_rpow (X : ℝ)]
            apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
            have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
            exact mul_le_mul_of_nonneg_right hs2 (by positivity)
    have hsqrtK_le : Real.sqrt (K : ℝ) ≤ 2 * lx ^ (A + 6 : ℕ) := by
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by have := h.hK_ge; omega)
      have hsq_self : Real.sqrt (K : ℝ) ≤ (K : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hK1]⟩
      exact hsq_self.trans h.hK_hi
    have hinv_sqrtK : (1 : ℝ) / Real.sqrt (K : ℝ) ≤ 2 * lx ^ (A + 6 : ℕ) / (K : ℝ) := by
      have hsqK : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt hK_pos.le
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hK_pos) hK_pos, one_mul]
      conv_lhs => rw [← hsqK]
      exact mul_le_mul_of_nonneg_right hsqrtK_le (Real.sqrt_nonneg _)
    calc (D₀ : ℝ) * Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ))
        ≤ ((X : ℝ) ^ (1 / 2 : ℝ) / lx ^ (2 * A + 20 : ℕ)) * (2 * (X : ℝ) ^ (1 / 2 : ℝ) / Real.sqrt (K : ℝ)) :=
          mul_le_mul h.hD0_hi hsqrtLQ (Real.sqrt_nonneg _) (by positivity)
      _ = 2 * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) / lx ^ (2 * A + 20 : ℕ) * (1 / Real.sqrt (K : ℝ)) := by ring
      _ = 2 * (X : ℝ) / lx ^ (2 * A + 20 : ℕ) * (1 / Real.sqrt (K : ℝ)) := by rw [← Real.rpow_add hXpos]; norm_num
      _ ≤ 2 * (X : ℝ) / lx ^ (2 * A + 20 : ℕ) * (2 * lx ^ (A + 6 : ℕ) / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_sqrtK (by positivity)
      _ = 4 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 14 : ℕ)) := by
          have hpow : lx ^ (2 * A + 20 : ℕ) = lx ^ (A + 6 : ℕ) * lx ^ (A + 14 : ℕ) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]; field_simp [hK_pos.ne', hlx_pos.ne']; norm_num
  -- Bound the entire inner MLS bracket by 100 * X / (K * lx^(A + 10)).
  have hD0_le_half : (D₀ : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
    h.hD0_hi.trans (div_le_self (by positivity) (one_le_pow₀ (by linarith only [hlx16])))
  have hsqrtL_le_D0 : Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) ≤ (D₀ : ℝ) := by
    have h1 : (X : ℝ) ^ (245 / 1000 : ℝ) * lx ^ (2 * A + 20 : ℕ) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by
      have hcr : lx ^ (2 * A + 20 : ℕ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ) :=
        (pow_le_pow_right₀ (by linarith only [hlx16]) (by omega)).trans h.hlog_crush
      have h2 : (2 : ℝ) ≤ (X : ℝ) ^ (254 / 1000 : ℝ) :=
        (by linarith only [h.hX_pow] : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 1000 : ℝ)).trans
          (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
      calc (X : ℝ) ^ (245 / 1000 : ℝ) * lx ^ (2 * A + 20 : ℕ)
          ≤ (X : ℝ) ^ (245 / 1000 : ℝ) * (X : ℝ) ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hcr (by positivity)
        _ = (1 / 2 : ℝ) * (2 * (X : ℝ) ^ (246 / 1000 : ℝ)) := by rw [← Real.rpow_add hXpos]; norm_num; ring
        _ ≤ (1 / 2 : ℝ) * ((X : ℝ) ^ (254 / 1000 : ℝ) * (X : ℝ) ^ (246 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) (by norm_num)
        _ = (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
    have h2 : (X : ℝ) ^ (245 / 1000 : ℝ) ≤ (1 / 2 : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) / lx ^ (2 * A + 20 : ℕ)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]; exact h1
    exact hsqrtL.trans (h2.trans h.hD0_lo)
  have hF0_ge1 : (1 : ℝ) ≤ (F₀ : ℝ) := by exact_mod_cast (show 1 ≤ F₀ by have := h.hF0_ge; omega)
  have hfac_left : 2 * (D₀ : ℝ) + 2 * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) + 2 ≤ 5 * (D₀ : ℝ) := by
    have hD0_ge2 : (2 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast (show 2 ≤ D₀ by have := h.hD0_ge; omega)
    linarith only [hsqrtL_le_D0, hD0_ge2]
  have hprod_term : (2 * (D₀ : ℝ) + 2 * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) + 2) *
        (2 * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) + 2 * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) *
          Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ)) ≤
      41 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) := by
    have h1 : 5 * (D₀ : ℝ) * (2 * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ)) ≤ (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) := by
      calc 5 * (D₀ : ℝ) * (2 * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ))
          ≤ 5 * (X : ℝ) ^ (1 / 2 : ℝ) * (2 * (2 * (X : ℝ) ^ (265 / 1000 : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hD0_le_half (by norm_num))
              (mul_le_mul_of_nonneg_left hsqrtQ (by norm_num)) (by positivity) (by positivity)
        _ = 20 * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (265 / 1000 : ℝ)) := by ring
        _ = 20 * (X : ℝ) ^ (765 / 1000 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
        _ ≤ 20 * (X : ℝ) ^ (8 / 10 : ℝ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)) (by norm_num)
        _ ≤ 20 * ((X : ℝ) / (1000 * (K : ℝ) * lx ^ (A + 10 : ℕ))) := mul_le_mul_of_nonneg_left hX80_tiny (by norm_num)
        _ ≤ (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) := by
            have hnn : 0 ≤ (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) := by positivity
            have heq : 20 * ((X : ℝ) / (1000 * (K : ℝ) * lx ^ (A + 10 : ℕ))) =
                (1 / 50) * ((X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ))) := by ring
            rw [heq]; linarith only [hnn]
    have h2 : 5 * (D₀ : ℝ) * (2 * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ)) ≤
        40 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) := by
      have hsqmul : Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) =
          Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) := (Real.sqrt_mul (Nat.cast_nonneg _) _).symm
      calc 5 * (D₀ : ℝ) * (2 * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ))
          ≤ 5 * (D₀ : ℝ) * (2 * Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ))) := by
            rw [mul_assoc 2, hsqmul]
            exact mul_le_mul_of_nonneg_left (div_le_self (by positivity) hF0_ge1) (by positivity)
        _ = 10 * ((D₀ : ℝ) * Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ))) := by ring
        _ ≤ 10 * (4 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 14 : ℕ))) := mul_le_mul_of_nonneg_left hcrit (by norm_num)
        _ = 40 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 14 : ℕ)) := by ring
        _ ≤ 40 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hlx16]) (by omega)) hK_pos.le)
    calc (2 * (D₀ : ℝ) + 2 * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) + 2) *
          (2 * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) + 2 * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) *
            Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ))
        ≤ (5 * (D₀ : ℝ)) * (2 * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) + 2 * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) *
            Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right hfac_left (by positivity)
      _ = 5 * (D₀ : ℝ) * (2 * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ)) +
            5 * (D₀ : ℝ) * (2 * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ)) := by ring
      _ ≤ 41 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) := by
          have hadd : (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) + 40 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) =
              41 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) := by ring
          linarith only [h1, h2, hadd]
  have htail_mls :
      4 * ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ) +
      4 * (D₀ : ℝ) * Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) +
      4 * ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
      4 * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) +
      4 * (D₀ : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
      4 * ((Q₂ - Q₁ : ℕ) : ℝ) ≤
      36 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) := by
    have ha : 4 * ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ) ≤ 16 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) := by
      calc 4 * ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ)
          = 4 * (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) / (F₀ : ℝ) := by ring
        _ ≤ 4 * (2 * (X : ℝ) / (K : ℝ)) / ((1 / 2 : ℝ) * lx ^ (2 * A + 30 : ℕ)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hLQ_le (by norm_num)) (by positivity) h.hF0_lo
        _ = 16 * (X : ℝ) / ((K : ℝ) * lx ^ (2 * A + 30 : ℕ)) := by field_simp [hK_pos.ne', hlx_pos.ne']; ring
        _ ≤ 16 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hlx16]) (by omega)) hK_pos.le)
    have hb : 4 * (D₀ : ℝ) * Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) ≤
        16 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) := by
      calc 4 * (D₀ : ℝ) * Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ))
          = 4 * ((D₀ : ℝ) * Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ))) := by ring
        _ ≤ 4 * (4 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 14 : ℕ))) := mul_le_mul_of_nonneg_left hcrit (by norm_num)
        _ = 16 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 14 : ℕ)) := by ring
        _ ≤ 16 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hlx16]) (by omega)) hK_pos.le)
    have hpow_tiny : ∀ (c a : ℝ), 0 ≤ c → c ≤ 1000 → a ≤ 8 / 10 →
        c * (X : ℝ) ^ a ≤ (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) := by
      intro c a hc hc1000 ha
      calc c * (X : ℝ) ^ a ≤ 1000 * (X : ℝ) ^ (8 / 10 : ℝ) :=
            mul_le_mul hc1000 (Real.rpow_le_rpow_of_exponent_le hX1 ha) (by positivity) (by norm_num)
        _ ≤ 1000 * ((X : ℝ) / (1000 * (K : ℝ) * lx ^ (A + 10 : ℕ))) := mul_le_mul_of_nonneg_left hX80_tiny (by norm_num)
        _ = (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) := by ring
    have hc : 4 * ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) := by
      calc 4 * ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ)
          ≤ 4 * (X : ℝ) ^ (49 / 100 : ℝ) * (2 * (X : ℝ) ^ (265 / 1000 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL_le_X49 (by norm_num)) hsqrtQ (Real.sqrt_nonneg _) (by positivity)
        _ = 8 * (X : ℝ) ^ (755 / 1000 : ℝ) := by rw [mul_assoc, mul_left_comm ((X : ℝ) ^ (49 / 100 : ℝ)), ← Real.rpow_add hXpos]; norm_num; ring
        _ ≤ (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) := hpow_tiny 8 (755 / 1000) (by norm_num) (by norm_num) (by norm_num)
    have hd : 4 * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) ≤ (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) := by
      calc 4 * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ)
          ≤ 4 * (2 * (X : ℝ) ^ (53 / 100 : ℝ)) * (X : ℝ) ^ (245 / 1000 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hQ_le_X53 (by norm_num)) hsqrtL (Real.sqrt_nonneg _) (by positivity)
        _ = 8 * (X : ℝ) ^ (775 / 1000 : ℝ) := by rw [mul_assoc, mul_assoc, ← Real.rpow_add hXpos]; norm_num; ring
        _ ≤ (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) := hpow_tiny 8 (775 / 1000) (by norm_num) (by norm_num) (by norm_num)
    have he : 4 * (D₀ : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) := by
      calc 4 * (D₀ : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ)
          ≤ 4 * (X : ℝ) ^ (1 / 2 : ℝ) * (2 * (X : ℝ) ^ (265 / 1000 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hD0_le_half (by norm_num)) hsqrtQ (Real.sqrt_nonneg _) (by positivity)
        _ = 8 * (X : ℝ) ^ (765 / 1000 : ℝ) := by rw [mul_assoc, mul_left_comm ((X : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_add hXpos]; norm_num; ring
        _ ≤ (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) := hpow_tiny 8 (765 / 1000) (by norm_num) (by norm_num) (by norm_num)
    have hf : 4 * ((Q₂ - Q₁ : ℕ) : ℝ) ≤ (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) := by
      calc 4 * ((Q₂ - Q₁ : ℕ) : ℝ) ≤ 8 * (X : ℝ) ^ (53 / 100 : ℝ) := by linarith only [hQ_le_X53]
        _ ≤ (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) := hpow_tiny 8 (53 / 100) (by norm_num) (by norm_num) (by norm_num)
    set B0 := (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ))
    have h16 : 16 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) = 16 * B0 := by dsimp only [B0]; ring
    have h36 : 36 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) = 36 * B0 := by dsimp only [B0]; ring
    rw [h16] at ha hb; rw [h36]; linarith only [ha, hb, hc, hd, he, hf]
  -- Final product.
  have hinner_tot : (F₀ : ℝ) * (((R₂ - R₁ : ℕ) : ℝ) + 1) * Msw +
      ((Nat.log 2 D₀ + 1 : ℕ) : ℝ) *
        ((2 * (D₀ : ℝ) + 2 * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) + 2) *
          (2 * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) + 2 * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) *
            Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ)) +
        (4 * ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ) +
          4 * (D₀ : ℝ) * Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) +
          4 * ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
          4 * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) +
          4 * (D₀ : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
          4 * ((Q₂ - Q₁ : ℕ) : ℝ))) ≤
      240 * lx * ((X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ))) := by
    have hB : 0 ≤ (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) := by positivity
    have hsum : (2 * (D₀ : ℝ) + 2 * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) + 2) *
          (2 * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) + 2 * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) *
            Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ)) +
        (4 * ((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ) / (F₀ : ℝ) +
          4 * (D₀ : ℝ) * Real.sqrt (((R₂ - R₁ : ℕ) : ℝ) * ((Q₂ - Q₁ : ℕ) : ℝ)) +
          4 * ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
          4 * ((Q₂ - Q₁ : ℕ) : ℝ) * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) +
          4 * (D₀ : ℝ) * Real.sqrt ((Q₂ - Q₁ : ℕ) : ℝ) +
          4 * ((Q₂ - Q₁ : ℕ) : ℝ)) ≤
        77 * ((X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ))) := by
      have h41 : 41 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) = 41 * ((X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ))) := by ring
      have h36 : 36 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) = 36 * ((X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ))) := by ring
      rw [h41] at hprod_term; rw [h36] at htail_mls
      linarith only [hprod_term, htail_mls]
    have hmul := mul_le_mul hlog2D0 hsum (by positivity) (by positivity)
    have h1le : (X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)) ≤ lx * ((X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ))) :=
      le_mul_of_one_le_left hB (by linarith only [hlx16])
    have hmul' : 3 * lx * (77 * ((X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)))) =
        231 * (lx * ((X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)))) := by ring
    have h240 : 240 * lx * ((X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ))) =
        240 * (lx * ((X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)))) := by ring
    have hlB : 0 ≤ lx * ((X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ))) := mul_nonneg hlx_pos.le hB
    linarith only [hsw_term, hmul, hmul', h1le, h240, hlB]
  calc (2 * Real.log (D₀ : ℝ) + 1) ^ 2 * (Real.log (D₀ : ℝ) + 1) * _
      ≤ (12 * lx ^ 3) * (240 * lx * ((X : ℝ) / ((K : ℝ) * lx ^ (A + 10 : ℕ)))) :=
        mul_le_mul houter hinner_tot (by positivity) (by positivity)
    _ = 2880 * (X : ℝ) / ((K : ℝ) * lx ^ (A + 6 : ℕ)) := by
        have hpow : lx ^ (A + 10 : ℕ) = lx ^ 4 * lx ^ (A + 6 : ℕ) := by rw [← pow_add]; congr 1; omega
        rw [hpow]; field_simp [hK_pos.ne', hlx_pos.ne']; ring
    _ ≤ (X : ℝ) / ((K : ℝ) * lx ^ (A + 4 : ℕ)) := by
        have h2880 : (2880 : ℝ) ≤ lx ^ 2 := by
          have h1 : (1000000 : ℝ) ≤ lx := by
            have hc := h.hconst
            have hge1 : (1 : ℝ) ≤ max 1 (max M_sw C_R2) := le_max_left _ _
            nlinarith only [hc, hge1]
          nlinarith only [h1]
        have hpow : lx ^ (A + 6 : ℕ) = lx ^ 2 * lx ^ (A + 4 : ℕ) := by rw [← pow_add]; congr 1; omega
        rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left h2880 (by positivity : (0 : ℝ) ≤ (X : ℝ) * ((K : ℝ) * lx ^ (A + 4 : ℕ)))
        linarith only [hmul]

end SwitchSqrt
