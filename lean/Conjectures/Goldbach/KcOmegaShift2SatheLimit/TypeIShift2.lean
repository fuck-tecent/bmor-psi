import Mathlib
import Conjectures.Goldbach.MoebiusShiftedPrimesSubexpShift
import Conjectures.Goldbach.KcOmegaTargetModmV2.DirichletPowGrh
import Conjectures.Goldbach.KcOmegaTargetModmV2.CharProgZ
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalMuPhi
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalMuPhiRough
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalRoughBounds
import Conjectures.Goldbach.KcOmegaShift2SatheLimit.Common
import Conjectures.Goldbach.KcOmegaShift2SatheLimit.TypeIShift2Char
import Conjectures.Goldbach.KcOmegaShift2SatheLimit.TypeIShift2Principal

/-!
# Quantitative Type I Asymptotics for Shift +2

Proves `typeI_T1_shift2_asymp` and `typeI_T2_shift2_bound` for `F_J x k J z_c (q * c + 2)`
uniformly in `‖z_c‖ ≤ 1` and `J ∈ (Finset.range (GoldbachTypeI.q6j x)).powersetCard (3 * k)`,
combining `TypeIShift2Char` and `TypeIShift2Principal`.
-/

namespace KcOmegaShift2SatheLimit

open Finset ArithmeticFunction
open KcOmegaTargetModmV2.DirichletPowGrh
open KcOmegaTargetModmV2.CharProgZ
open KcOmegaTargetModmV2.PrincipalRoughBounds
open scoped BigOperators Classical ArithmeticFunction.Moebius

noncomputable section
/-! ### 5. Uniform Parameter Thresholds and Main Type I Theorems -/

private lemma exp_rpow_beats_poly_local {C α c β : ℝ} (hC : 0 < C) (hα : 0 ≤ α)
    (hc : 0 < c) (hβ : 0 < β) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → C * L ^ α ≤ Real.exp (c * L ^ β) := by
  let m : ℕ := ⌈α / β⌉₊ + 1
  have hm_ge : α / β + 1 ≤ (m : ℝ) := by
    dsimp only [m]; push_cast; linarith [Nat.le_ceil (α / β)]
  have hmβ : α + β ≤ (m : ℝ) * β := by
    have h1 := mul_le_mul_of_nonneg_right hm_ge hβ.le
    have h2 : (α / β + 1) * β = α + β := by field_simp [hβ.ne']
    linarith
  let K : ℝ := C * (Nat.factorial m : ℝ) / c ^ m
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  let L₀ : ℝ := max 1 (K ^ (1 / β))
  refine ⟨L₀, le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLpos : 0 < L := by linarith
  have hK_le : K ≤ L ^ β := by
    have h1 : K ^ (1 / β) ≤ L := (le_max_right _ _).trans hL
    have h2 := Real.rpow_le_rpow (by positivity) h1 hβ.le
    rw [← Real.rpow_mul hK_pos.le, one_div_mul_cancel hβ.ne', Real.rpow_one] at h2
    exact h2
  have hpow_exp : (c * L ^ β) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (c * L ^ β) :=
    Real.pow_div_factorial_le_exp (c * L ^ β) (by positivity) m
  have hLm : L ^ α * L ^ β ≤ (L ^ β) ^ m := by
    rw [← Real.rpow_add hLpos, ← Real.rpow_natCast (L ^ β) m, ← Real.rpow_mul hLpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hcm : (c * L ^ β) ^ m = c ^ m * (L ^ β) ^ m := mul_pow c (L ^ β) m
  calc C * L ^ α = (c ^ m / (Nat.factorial m : ℝ)) * (K * L ^ α) := by
        dsimp only [K]; field_simp [pow_ne_zero m hc.ne', (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne']
    _ ≤ (c ^ m / (Nat.factorial m : ℝ)) * (L ^ β * L ^ α) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_le (by positivity)) (by positivity)
    _ ≤ (c ^ m / (Nat.factorial m : ℝ)) * (L ^ β) ^ m := by
        rw [mul_comm (L ^ β) (L ^ α)]
        exact mul_le_mul_of_nonneg_left hLm (by positivity)
    _ = (c * L ^ β) ^ m / (Nat.factorial m : ℝ) := by rw [hcm]; ring
    _ ≤ Real.exp (c * L ^ β) := hpow_exp

private def R_shift2 (A_tot : ℝ) (x : ℕ) : ℕ :=
  ⌈4 * (A_tot + 30) * Real.log (Real.log (x : ℝ))⌉₊ + 1

private lemma rough_moebius_totient_small_shift2
    {A_tot C_rb : ℝ} (hCrb : 0 < C_rb)
    {x z U M : ℕ} (hx100 : 100 ≤ x)
    (hL10000 : 10000 ≤ Real.log (x : ℝ))
    (hL_7_10 : 1000 ≤ (Real.log (x : ℝ)) ^ (7 / 10 : ℝ))
    (hL_2_5 : 1600 ≤ (Real.log (x : ℝ)) ^ (2 / 5 : ℝ))
    (hz8 : 8 ≤ z) (hz_le_exp : (z : ℝ) ≤ Real.exp ((Real.log (x : ℝ)) ^ (3 / 10 : ℝ)))
    (hU16 : 16 ≤ U) (hUx : U ≤ x)
    (hU_ge_half : Real.exp (Real.log (x : ℝ) / 20) / 2 ≤ (U : ℝ))
    (h1_bd : (32 * C_rb + 1024) * (Real.log (x : ℝ)) ^ (A_tot + 35) ≤ Real.exp ((1 / 1000 : ℝ) * Real.log (x : ℝ)))
    (h2_bd : (8 * C_rb + 16) * (Real.log (x : ℝ)) ^ (A_tot + 35) ≤ Real.exp ((1 / 200 : ℝ) * (Real.log (x : ℝ)) ^ (7 / 10 : ℝ)))
    (hM2 : 2 ≤ M) (hMx3 : M ≤ x * x * x)
    (hRB : let T : ℕ := ⌊(U : ℝ) ^ (1 / 4 : ℝ)⌋₊
      let A1 : ℝ := (z : ℝ) * (M : ℝ) ^ (1 / 10000 : ℝ) * (U : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (U : ℝ)) ^ 3
      let A2 : ℝ := (z : ℝ) ^ 8 * (1 + Real.log (U : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ)))
      |∑ d ∈ (Finset.Icc 1 U).filter (fun d => d.Coprime M ∧ isRoughZ z d),
          (μ d : ℝ) / (Nat.totient d : ℝ)| ≤ C_rb * (A1 + A2) ∧
      |∑ d ∈ (Finset.Icc 1 U).filter (fun d => d.Coprime M ∧ isRoughZ z d),
          -(μ d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ) - S0 M / E1 z M| ≤
        C_rb * (1 + S0 M) * (A1 + A2)) :
    |∑ d ∈ (Finset.Icc 1 U).filter (fun d => d.Coprime M ∧ isRoughZ z d),
        (μ d : ℝ) / (Nat.totient d : ℝ)| ≤ (Real.log (x : ℝ)) ^ (-(A_tot + 30)) ∧
    |∑ d ∈ (Finset.Icc 1 U).filter (fun d => d.Coprime M ∧ isRoughZ z d),
        -(μ d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ) - S0 M / E1 z M| ≤
      (1 + S0 M) * (Real.log (x : ℝ)) ^ (-(A_tot + 30)) := by
  set L : ℝ := Real.log (x : ℝ)
  have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_eq_exp : (x : ℝ) = Real.exp L := (Real.exp_log hxpos).symm
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  dsimp only at hRB
  set T := ⌊(U : ℝ) ^ (1 / 4 : ℝ)⌋₊
  set A1 := (z : ℝ) * (M : ℝ) ^ (1 / 10000 : ℝ) * (U : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (U : ℝ)) ^ 3
  set A2 := (z : ℝ) ^ 8 * (1 + Real.log (U : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ)))
  have hlogU_le : 1 + Real.log (U : ℝ) ≤ 2 * L := by
    have h1 : Real.log (U : ℝ) ≤ L := Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hUx)
    linarith
  have hlogU_nn : 0 ≤ 1 + Real.log (U : ℝ) := by
    have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U) : (1 : ℝ) ≤ (U : ℝ)); linarith
  have hCrb_A1 : C_rb * A1 ≤ L ^ (-(A_tot + 30)) / 2 := by
    have hz_exp_sm : (z : ℝ) ≤ Real.exp (L / 1000) := by
      refine hz_le_exp.trans (Real.exp_le_exp.mpr ?_)
      have hmul := mul_le_mul_of_nonneg_left hL_7_10 (Real.rpow_nonneg hLpos.le (3 / 10 : ℝ))
      rw [← Real.rpow_add hLpos, show (3 / 10 : ℝ) + 7 / 10 = 1 by norm_num, Real.rpow_one] at hmul
      linarith
    have hM_rpow : (M : ℝ) ^ (1 / 10000 : ℝ) ≤ Real.exp (3 / 10000 * L) := by
      have hM_le : (M : ℝ) ≤ Real.exp (3 * L) := by
        have h1 : (M : ℝ) ≤ (x : ℝ) ^ 3 := by rw [pow_three, ← mul_assoc]; exact_mod_cast hMx3
        rw [hx_eq_exp, ← Real.exp_nat_mul] at h1; simpa using h1
      calc (M : ℝ) ^ (1 / 10000 : ℝ) ≤ (Real.exp (3 * L)) ^ (1 / 10000 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hM_le (by norm_num)
        _ = Real.exp (3 / 10000 * L) := by rw [← Real.exp_mul]; congr 1; ring
    have hU_rpow : (U : ℝ) ^ (-(1 / 12 : ℝ)) ≤ 2 * Real.exp (-(L / 240)) := by
      have hpos_e : 0 < Real.exp (L / 20) / 2 := by positivity
      rw [Real.rpow_neg (Nat.cast_nonneg U), ← one_div]
      calc 1 / (U : ℝ) ^ (1 / 12 : ℝ) ≤ 1 / (Real.exp (L / 20) / 2) ^ (1 / 12 : ℝ) :=
            one_div_le_one_div_of_le (Real.rpow_pos_of_pos hpos_e _)
              (Real.rpow_le_rpow hpos_e.le hU_ge_half (by norm_num))
        _ = (2 : ℝ) ^ (1 / 12 : ℝ) * Real.exp (-(L / 240)) := by
            rw [Real.div_rpow (Real.exp_nonneg _) (by norm_num), ← Real.exp_mul, one_div_div,
              div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
        _ ≤ 2 * Real.exp (-(L / 240)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
            exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans (Real.rpow_one 2).le
    have hlog3 : (1 + Real.log (U : ℝ)) ^ 3 ≤ 8 * L ^ (3 : ℝ) := by
      calc (1 + Real.log (U : ℝ)) ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ hlogU_nn hlogU_le 3
        _ = 8 * L ^ (3 : ℝ) := by rw [mul_pow, ← Real.rpow_natCast]; norm_num
    have hA1_le : C_rb * A1 ≤ (16 * C_rb) * L ^ (3 : ℝ) * Real.exp (-((1 / 1000 : ℝ) * L)) := by
      have hmul1 : (z : ℝ) * (M : ℝ) ^ (1 / 10000 : ℝ) * (U : ℝ) ^ (-(1 / 12 : ℝ)) ≤
          2 * Real.exp (-((1 / 1000 : ℝ) * L)) := by
        calc _ ≤ Real.exp (L / 1000) * Real.exp (3 / 10000 * L) * (2 * Real.exp (-(L / 240))) :=
              mul_le_mul (mul_le_mul hz_exp_sm hM_rpow (by positivity) (Real.exp_nonneg _)) hU_rpow
                (by positivity) (by positivity)
          _ = 2 * Real.exp ((1 / 1000 + 3 / 10000 - 1 / 240) * L) := by
              have h1 := Real.exp_add (L / 1000) (3 / 10000 * L)
              have h2 := Real.exp_add (L / 1000 + 3 / 10000 * L) (-(L / 240))
              rw [← h1, show Real.exp (L / 1000 + 3 / 10000 * L) * (2 * Real.exp (-(L / 240))) =
                2 * (Real.exp (L / 1000 + 3 / 10000 * L) * Real.exp (-(L / 240))) by ring, ← h2]
              congr 2; ring
          _ ≤ 2 * Real.exp (-((1 / 1000 : ℝ) * L)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      dsimp only [A1]
      calc C_rb * ((z : ℝ) * (M : ℝ) ^ (1 / 10000 : ℝ) * (U : ℝ) ^ (-(1 / 12 : ℝ)) * (1 + Real.log (U : ℝ)) ^ 3)
          ≤ C_rb * ((2 * Real.exp (-((1 / 1000 : ℝ) * L))) * (8 * L ^ (3 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hmul1 hlog3 (by positivity) (by positivity)) hCrb.le
        _ = (16 * C_rb) * L ^ (3 : ℝ) * Real.exp (-((1 / 1000 : ℝ) * L)) := by ring
    refine hA1_le.trans ?_
    rw [Real.rpow_neg hLpos.le, ← one_div, div_div, le_div_iff₀ (by positivity)]
    have hpow : L ^ (3 : ℝ) * L ^ (A_tot + 30) = L ^ (A_tot + 33) := by
      rw [← Real.rpow_add hLpos]; congr 1; ring
    have h32 : (32 * C_rb) * L ^ (A_tot + 33) ≤ Real.exp ((1 / 1000 : ℝ) * L) := by
      have hle := Real.rpow_le_rpow_of_exponent_le hL1 (show A_tot + 33 ≤ A_tot + 35 by linarith)
      have h2 : (32 * C_rb) * L ^ (A_tot + 33) ≤ (32 * C_rb + 1024) * L ^ (A_tot + 35) :=
        mul_le_mul (by linarith) hle (by positivity) (by positivity)
      exact h2.trans h1_bd
    calc (16 * C_rb) * L ^ (3 : ℝ) * Real.exp (-((1 / 1000 : ℝ) * L)) * (L ^ (A_tot + 30) * 2)
        = ((32 * C_rb) * L ^ (A_tot + 33)) * Real.exp (-((1 / 1000 : ℝ) * L)) := by rw [← hpow]; ring
      _ ≤ Real.exp ((1 / 1000 : ℝ) * L) * Real.exp (-((1 / 1000 : ℝ) * L)) :=
          mul_le_mul_of_nonneg_right h32 (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; simp
  have hCrb_A2 : C_rb * A2 ≤ L ^ (-(A_tot + 30)) / 2 := by
    have hT_ge : Real.exp (L / 100) ≤ (T : ℝ) := by
      have hU14 : Real.exp (L / 80) / 2 ≤ (U : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 : (Real.exp (L / 20) / 2) ^ (1 / 4 : ℝ) ≤ (U : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hU_ge_half (by norm_num)
        rw [Real.div_rpow (Real.exp_nonneg _) (by norm_num), ← Real.exp_mul] at h1
        have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans (Real.rpow_one 2).le
        have h3 : Real.exp (L / 80) / 2 ≤ Real.exp (L / 20 * (1 / 4)) / (2 : ℝ) ^ (1 / 4 : ℝ) := by
          rw [show L / 20 * (1 / 4) = L / 80 by ring]
          exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) h2
        exact h3.trans h1
      have hfl : (U : ℝ) ^ (1 / 4 : ℝ) - 1 < (T : ℝ) := by
        dsimp only [T]; linarith [Nat.lt_floor_add_one ((U : ℝ) ^ (1 / 4 : ℝ))]
      have h4e : 4 * Real.exp (L / 100) ≤ Real.exp (L / 80) := by
        have h4 : (4 : ℝ) ≤ Real.exp (L / 400) := by
          have h1 : (2.71 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 2
          rw [← Real.exp_nat_mul] at h1; norm_num at h1
          exact (by linarith : (4 : ℝ) ≤ Real.exp 2).trans (Real.exp_le_exp.mpr (by linarith))
        calc 4 * Real.exp (L / 100) ≤ Real.exp (L / 400) * Real.exp (L / 100) :=
              mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
          _ = Real.exp (L / 80) := by rw [← Real.exp_add]; congr 1; ring
      have h1_le : (1 : ℝ) ≤ Real.exp (L / 100) := Real.one_le_exp (by linarith)
      linarith
    have hlogT : L / 100 ≤ Real.log (T : ℝ) := by
      calc L / 100 = Real.log (Real.exp (L / 100)) := (Real.log_exp _).symm
        _ ≤ Real.log (T : ℝ) := Real.log_le_log (Real.exp_pos _) hT_ge
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
    have hlogz_le : Real.log (z : ℝ) ≤ L ^ (3 / 10 : ℝ) := by
      calc Real.log (z : ℝ) ≤ Real.log (Real.exp (L ^ (3 / 10 : ℝ))) :=
            Real.log_le_log (Nat.cast_pos.mpr (by omega)) hz_le_exp
        _ = L ^ (3 / 10 : ℝ) := Real.log_exp _
    have hT_rpow : (T : ℝ) ^ (-(1 / Real.log (z : ℝ))) ≤ Real.exp (-((1 / 100 : ℝ) * L ^ (7 / 10 : ℝ))) := by
      have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hT_ge
      rw [Real.rpow_def_of_pos hT_pos]
      refine Real.exp_le_exp.mpr ?_
      have hdiv : (1 / 100 : ℝ) * L ^ (7 / 10 : ℝ) ≤ Real.log (T : ℝ) / Real.log (z : ℝ) := by
        rw [le_div_iff₀ hlogz_pos]
        calc (1 / 100 : ℝ) * L ^ (7 / 10 : ℝ) * Real.log (z : ℝ)
            ≤ (1 / 100 : ℝ) * L ^ (7 / 10 : ℝ) * L ^ (3 / 10 : ℝ) :=
              mul_le_mul_of_nonneg_left hlogz_le (by positivity)
          _ = (1 / 100 : ℝ) * (L ^ (7 / 10 : ℝ) * L ^ (3 / 10 : ℝ)) := by ring
          _ = L / 100 := by
              rw [← Real.rpow_add hLpos, show (7 / 10 : ℝ) + 3 / 10 = 1 by norm_num, Real.rpow_one]; ring
          _ ≤ Real.log (T : ℝ) := hlogT
      have heq : Real.log (T : ℝ) * -(1 / Real.log (z : ℝ)) = -(Real.log (T : ℝ) / Real.log (z : ℝ)) := by ring
      rw [heq]; linarith
    have hz8_T : (z : ℝ) ^ 8 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ))) ≤
        Real.exp (-((1 / 200 : ℝ) * L ^ (7 / 10 : ℝ))) := by
      have hz8_le : (z : ℝ) ^ 8 ≤ Real.exp (8 * L ^ (3 / 10 : ℝ)) := by
        calc (z : ℝ) ^ 8 ≤ (Real.exp (L ^ (3 / 10 : ℝ))) ^ 8 := pow_le_pow_left₀ (Nat.cast_nonneg _) hz_le_exp 8
          _ = Real.exp (8 * L ^ (3 / 10 : ℝ)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
      have hgap : 8 * L ^ (3 / 10 : ℝ) ≤ (1 / 200 : ℝ) * L ^ (7 / 10 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hL_2_5 (Real.rpow_nonneg hLpos.le (3 / 10 : ℝ))
        rw [← Real.rpow_add hLpos, show (3 / 10 : ℝ) + 2 / 5 = 7 / 10 by norm_num] at hmul
        linarith
      calc (z : ℝ) ^ 8 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ)))
          ≤ Real.exp (8 * L ^ (3 / 10 : ℝ)) * Real.exp (-((1 / 100 : ℝ) * L ^ (7 / 10 : ℝ))) :=
            mul_le_mul hz8_le hT_rpow (by positivity) (Real.exp_nonneg _)
        _ = Real.exp (8 * L ^ (3 / 10 : ℝ) - (1 / 100 : ℝ) * L ^ (7 / 10 : ℝ)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-((1 / 200 : ℝ) * L ^ (7 / 10 : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    have hlog2 : (1 + Real.log (U : ℝ)) ^ 2 ≤ 4 * L ^ (2 : ℝ) := by
      calc (1 + Real.log (U : ℝ)) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ hlogU_nn hlogU_le 2
        _ = 4 * L ^ (2 : ℝ) := by rw [mul_pow, ← Real.rpow_natCast]; norm_num
    have hA2_le : C_rb * A2 ≤ (4 * C_rb) * L ^ (2 : ℝ) * Real.exp (-((1 / 200 : ℝ) * L ^ (7 / 10 : ℝ))) := by
      dsimp only [A2]
      calc C_rb * ((z : ℝ) ^ 8 * (1 + Real.log (U : ℝ)) ^ 2 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ))))
          = C_rb * ((1 + Real.log (U : ℝ)) ^ 2 * ((z : ℝ) ^ 8 * (T : ℝ) ^ (-(1 / Real.log (z : ℝ))))) := by ring
        _ ≤ C_rb * ((4 * L ^ (2 : ℝ)) * Real.exp (-((1 / 200 : ℝ) * L ^ (7 / 10 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hlog2 hz8_T (by positivity) (by positivity)) hCrb.le
        _ = _ := by ring
    refine hA2_le.trans ?_
    rw [Real.rpow_neg hLpos.le, ← one_div, div_div, le_div_iff₀ (by positivity)]
    have hpow : L ^ (2 : ℝ) * L ^ (A_tot + 30) = L ^ (A_tot + 32) := by
      rw [← Real.rpow_add hLpos]; congr 1; ring
    have h8 : (8 * C_rb) * L ^ (A_tot + 32) ≤ Real.exp ((1 / 200 : ℝ) * L ^ (7 / 10 : ℝ)) := by
      have hle := Real.rpow_le_rpow_of_exponent_le hL1 (show A_tot + 32 ≤ A_tot + 35 by linarith)
      have h2 : (8 * C_rb) * L ^ (A_tot + 32) ≤ (8 * C_rb + 16) * L ^ (A_tot + 35) :=
        mul_le_mul (by linarith) hle (by positivity) (by positivity)
      exact h2.trans h2_bd
    calc (4 * C_rb) * L ^ (2 : ℝ) * Real.exp (-((1 / 200 : ℝ) * L ^ (7 / 10 : ℝ))) * (L ^ (A_tot + 30) * 2)
        = ((8 * C_rb) * L ^ (A_tot + 32)) * Real.exp (-((1 / 200 : ℝ) * L ^ (7 / 10 : ℝ))) := by rw [← hpow]; ring
      _ ≤ Real.exp ((1 / 200 : ℝ) * L ^ (7 / 10 : ℝ)) * Real.exp (-((1 / 200 : ℝ) * L ^ (7 / 10 : ℝ))) :=
          mul_le_mul_of_nonneg_right h8 (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; simp
  have hCrb_tot : C_rb * (A1 + A2) ≤ L ^ (-(A_tot + 30)) := by linarith
  refine ⟨hRB.1.trans hCrb_tot, hRB.2.trans ?_⟩
  have hS0_nn : 0 ≤ S0 M := S0_nonneg M
  calc C_rb * (1 + S0 M) * (A1 + A2) = (1 + S0 M) * (C_rb * (A1 + A2)) := by ring
    _ ≤ (1 + S0 M) * L ^ (-(A_tot + 30)) := mul_le_mul_of_nonneg_left hCrb_tot (by linarith)

private lemma exists_shift2_params_threshold {A_tot : ℝ} (hA : 10 ≤ A_tot) :
    ∃ x₀ : ℕ, 100 ≤ x₀ ∧ ∀ x : ℕ, x₀ ≤ x →
      let L : ℝ := Real.log (x : ℝ)
      let z : ℕ := GoldbachTypeI.q1n x
      let U : ℕ := GoldbachVaughan.q6k (1 / 2 : ℝ) x
      let R : ℕ := R_shift2 A_tot x
      let S_P1 : ℝ := ∑ p ∈ P1 z 2, (1 : ℝ) / (p : ℝ)
      10000 ≤ L ∧ 8 ≤ z ∧ 16 ≤ U ∧ 2 * U * U ≤ x ∧
      2 * Real.log ((3 * x : ℕ) : ℝ) ≤ (z : ℝ) ∧
      S_P1 ≤ 3 * Real.log L ∧
      Real.exp (2 * S_P1) ≤ L ^ (6 : ℝ) ∧
      Real.exp (3 * S_P1) ≤ L ^ (9 : ℝ) ∧
      Real.exp (2 * S_P1) * ((2 * S_P1) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) ≤ L ^ (-(A_tot + 30)) ∧
      (1 : ℝ) / (z : ℝ) ≤ L ^ (-(A_tot + 30)) ∧
      (∀ M : ℕ, 2 ≤ M → Even M → M ≤ x * x * x →
        |∑ d ∈ (Finset.Icc 1 U).filter (fun d => d.Coprime M ∧ isRoughZ z d),
            (μ d : ℝ) / (Nat.totient d : ℝ)| ≤ L ^ (-(A_tot + 30)) ∧
        |∑ d ∈ (Finset.Icc 1 U).filter (fun d => d.Coprime M ∧ isRoughZ z d),
            -(μ d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ) - S0 M / E1 z M| ≤
          (1 + S0 M) * L ^ (-(A_tot + 30))) ∧
      12 * (U : ℝ) ^ 2 * L ^ (7 : ℝ) ≤ (x : ℝ) / (16 * L ^ A_tot) ∧
      2 * (U : ℝ) ^ 2 * L * (x : ℝ) ^ (885 / 1000 : ℝ) ≤ (x : ℝ) / (16 * L ^ A_tot) := by
  obtain ⟨C_rb, hCrb, hRoughB⟩ := z_rough_moebius_totient_bounds GoldbachSubexp.grh_half
  obtain ⟨L_1, _, hL1_bd⟩ := exp_rpow_beats_poly_local
    (C := 32 * C_rb + 1024) (α := A_tot + 35) (c := 1 / 1000) (β := 1)
    (by positivity) (by linarith) (by norm_num) (by norm_num)
  obtain ⟨L_2, _, hL2_bd⟩ := exp_rpow_beats_poly_local
    (C := 8 * C_rb + 16) (α := A_tot + 35) (c := 1 / 200) (β := 7 / 10)
    (by positivity) (by linarith) (by norm_num) (by norm_num)
  obtain ⟨L_4, _, hL4_bd⟩ := exp_rpow_beats_poly_local
    (C := 8) (α := A_tot + 32) (c := 1) (β := 3 / 10)
    (by positivity) (by linarith) (by norm_num) (by norm_num)
  let L_a : ℝ := max (max 10000 (Real.exp 4)) (max L_1 L_2)
  let L_b : ℝ := max L_4 ((1600 : ℝ) ^ (5 / 2 : ℝ))
  let L₀ : ℝ := max L_a L_b
  let x₀ : ℕ := max 100 (⌈Real.exp L₀⌉₊ + 1)
  refine ⟨x₀, le_max_left _ _, fun x hx => ?_⟩
  intro L z U R S_P1
  have hx100 : 100 ≤ x := (le_max_left _ _).trans hx
  have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_eq_exp : (x : ℝ) = Real.exp L := (Real.exp_log hxpos).symm
  have hL_ge : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp L₀⌉₊ ≤ x by
        have := (le_max_right 100 _).trans hx; omega))
    calc L₀ = Real.log (Real.exp L₀) := (Real.log_exp L₀).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos _) h1
  have hL10000 : 10000 ≤ L := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL_ge
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL_ge4 : 4 ≤ Real.log L := by
    have h1 : Real.exp 4 ≤ L := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL_ge
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ Real.log L := Real.log_le_log (Real.exp_pos 4) h1
  have hlogL_pos : 0 < Real.log L := by linarith
  have hL_2_5 : 1600 ≤ L ^ (2 / 5 : ℝ) := by
    have h1 : (1600 : ℝ) ^ (5 / 2 : ℝ) ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 2 / 5 by norm_num)
    rw [← Real.rpow_mul (by norm_num)] at h2; norm_num at h2; exact h2
  have hL_7_10 : 1000 ≤ L ^ (7 / 10 : ℝ) :=
    (by norm_num : (1000 : ℝ) ≤ 1600).trans (hL_2_5.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
  have hL_3_10_ge4 : 4 ≤ L ^ (3 / 10 : ℝ) := by
    have h10000 : (10000 : ℝ) ^ (3 : ℝ) ≤ L ^ (3 : ℝ) := Real.rpow_le_rpow (by norm_num) hL10000 (by norm_num)
    have h4 : (4 : ℝ) ^ (10 : ℝ) ≤ (10000 : ℝ) ^ (3 : ℝ) := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast]
      norm_num
    have h2 : (4 : ℝ) ^ (10 : ℝ) ≤ L ^ (3 : ℝ) := h4.trans h10000
    have h3 := Real.rpow_le_rpow (by positivity) h2 (show (0 : ℝ) ≤ 1 / 10 by norm_num)
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hLpos.le] at h3
    norm_num at h3
    exact h3
  have hz_le_exp : (z : ℝ) ≤ Real.exp (L ^ (3 / 10 : ℝ)) := Nat.floor_le (Real.exp_nonneg _)
  have hz_ge_half : Real.exp (L ^ (3 / 10 : ℝ)) / 2 ≤ (z : ℝ) := by
    have hfl : Real.exp (L ^ (3 / 10 : ℝ)) - 1 < (z : ℝ) := by
      dsimp only [z, GoldbachTypeI.q1n]; linarith [Nat.lt_floor_add_one (Real.exp (L ^ (3 / 10 : ℝ)))]
    have h20 : (20 : ℝ) ≤ Real.exp (L ^ (3 / 10 : ℝ)) := by
      have h3 : (2.71 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
      rw [← Real.exp_nat_mul] at h3; norm_num at h3
      exact (by linarith : (20 : ℝ) ≤ Real.exp 4).trans (Real.exp_le_exp.mpr hL_3_10_ge4)
    linarith
  have hz8 : 8 ≤ z := by
    have h20 : (20 : ℝ) ≤ Real.exp (L ^ (3 / 10 : ℝ)) := by
      have h3 : (2.71 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
      rw [← Real.exp_nat_mul] at h3; norm_num at h3
      exact (by linarith : (20 : ℝ) ≤ Real.exp 4).trans (Real.exp_le_exp.mpr hL_3_10_ge4)
    have : (8 : ℝ) ≤ (z : ℝ) := by linarith
    exact_mod_cast this
  have h8_bd : 8 * L ^ (A_tot + 32) ≤ Real.exp (L ^ (3 / 10 : ℝ)) := by
    have h := hL4_bd L ((le_max_left _ _).trans (le_max_right _ _) |>.trans hL_ge)
    rwa [one_mul] at h
  have hlog3x_le : Real.log ((3 * x : ℕ) : ℝ) ≤ 2 * L := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hxpos.ne']
    have hlog3 : Real.log (3 : ℝ) ≤ 2 := by
      have h1 : (3 : ℝ) ≤ Real.exp 2 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr h1
    linarith
  have hlog_z : 2 * Real.log ((3 * x : ℕ) : ℝ) ≤ (z : ℝ) := by
    have h1 : 8 * L ≤ 8 * L ^ (A_tot + 32) := by
      have h2 : L ≤ L ^ (A_tot + 32) := (Real.rpow_one L).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
      linarith
    linarith
  have hinv_z : (1 : ℝ) / (z : ℝ) ≤ L ^ (-(A_tot + 30)) := by
    rw [Real.rpow_neg hLpos.le, ← one_div]
    refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos hLpos _) ?_
    have h1 : 2 * L ^ (A_tot + 30) ≤ 8 * L ^ (A_tot + 32) := by
      have h2 : L ^ (A_tot + 30) ≤ L ^ (A_tot + 32) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      linarith [Real.rpow_pos_of_pos hLpos (A_tot + 30)]
    linarith
  have hU_rpow : (x : ℝ) ^ (GoldbachTypeI.q0z (1 / 2 : ℝ)) = Real.exp (L / 20) := by
    unfold GoldbachTypeI.q0z
    rw [Real.rpow_def_of_pos hxpos]; congr 1; ring
  have hU_le_exp : (U : ℝ) ≤ Real.exp (L / 20) := by
    rw [← hU_rpow]; exact Nat.floor_le (by positivity)
  have hU_ge_half : Real.exp (L / 20) / 2 ≤ (U : ℝ) := by
    have hfl : Real.exp (L / 20) - 1 < (U : ℝ) := by
      rw [← hU_rpow]; dsimp only [U, GoldbachVaughan.q6k]
      linarith [Nat.lt_floor_add_one ((x : ℝ) ^ (GoldbachTypeI.q0z (1 / 2 : ℝ)))]
    have h100 : (100 : ℝ) ≤ Real.exp (L / 20) := by
      have h1 : (2.71 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
      rw [← Real.exp_nat_mul] at h1; norm_num at h1
      exact (by linarith : (100 : ℝ) ≤ Real.exp 5).trans (Real.exp_le_exp.mpr (by linarith))
    linarith
  have hU16 : 16 ≤ U := by
    have h100 : (100 : ℝ) ≤ Real.exp (L / 20) := by
      have h1 : (2.71 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
      rw [← Real.exp_nat_mul] at h1; norm_num at h1
      exact (by linarith : (100 : ℝ) ≤ Real.exp 5).trans (Real.exp_le_exp.mpr (by linarith))
    have : (16 : ℝ) ≤ (U : ℝ) := by linarith
    exact_mod_cast this
  have h2U2x : 2 * U * U ≤ x := by
    have h1 : 2 * (U : ℝ) * (U : ℝ) ≤ Real.exp L := by
      have hsq : (U : ℝ) * (U : ℝ) ≤ Real.exp (L / 20) * Real.exp (L / 20) :=
        mul_le_mul hU_le_exp hU_le_exp (Nat.cast_nonneg _) (Real.exp_nonneg _)
      have h2e : (2 : ℝ) ≤ Real.exp (9 / 10 * L) :=
        (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr (by linarith))
      calc 2 * (U : ℝ) * (U : ℝ) ≤ Real.exp (9 / 10 * L) * (Real.exp (L / 20) * Real.exp (L / 20)) := by
            have := mul_le_mul h2e hsq (by positivity) (Real.exp_nonneg _); linarith
        _ = Real.exp L := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have : ((2 * U * U : ℕ) : ℝ) ≤ (x : ℝ) := by rw [hx_eq_exp]; push_cast; linarith
    exact_mod_cast this
  have hSP1_le : S_P1 ≤ 3 * Real.log L := by
    have hsub : P1 z 2 ⊆ Nat.primesLE z := fun p hp => by
      rcases mem_P1_two_iff.mp hp with ⟨_, hpz, hpr, _⟩
      exact Nat.mem_primesLE.mpr ⟨hpz, hpr⟩
    have hM := mertens_second_upper z (by omega)
    have hlogz_le : Real.log (z : ℝ) ≤ L ^ (3 / 10 : ℝ) := by
      calc Real.log (z : ℝ) ≤ Real.log (Real.exp (L ^ (3 / 10 : ℝ))) :=
            Real.log_le_log (Nat.cast_pos.mpr (by omega)) hz_le_exp
        _ = L ^ (3 / 10 : ℝ) := Real.log_exp _
    have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
    have hllz : Real.log (Real.log (z : ℝ)) ≤ (3 / 10 : ℝ) * Real.log L := by
      calc Real.log (Real.log (z : ℝ)) ≤ Real.log (L ^ (3 / 10 : ℝ)) :=
            Real.log_le_log hlogz_pos hlogz_le
        _ = (3 / 10 : ℝ) * Real.log L := by rw [Real.log_rpow hLpos]
    have hsum_le : S_P1 ≤ ∑ p ∈ Nat.primesLE z, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    linarith
  have hexp_2SP1 : Real.exp (2 * S_P1) ≤ L ^ (6 : ℝ) := by
    rw [Real.rpow_def_of_pos hLpos]; exact Real.exp_le_exp.mpr (by linarith)
  have hexp_3SP1 : Real.exp (3 * S_P1) ≤ L ^ (9 : ℝ) := by
    rw [Real.rpow_def_of_pos hLpos]; exact Real.exp_le_exp.mpr (by linarith)
  have hEbonf : Real.exp (2 * S_P1) * ((2 * S_P1) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) ≤ L ^ (-(A_tot + 30)) := by
    have hSP1_nn : 0 ≤ S_P1 := Finset.sum_nonneg fun _ _ => by positivity
    have h1 := pow_div_factorial_le_inv_pow_mul_exp (S := 2 * S_P1) (t := 4) (by positivity) (by norm_num) (2 * R)
    have h4_inv : ((4 : ℝ)⁻¹) ^ (2 * R) ≤ Real.exp (-((2 * R : ℕ) : ℝ)) := by
      have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
        have h2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
      rw [inv_pow, ← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 4) (2 * R)), ← Real.exp_neg, Real.log_pow]
      exact Real.exp_le_exp.mpr (by nlinarith only [hlog4, Nat.cast_nonneg (α := ℝ) (2 * R)])
    have hR_ge : 4 * (A_tot + 30) * Real.log L ≤ (R : ℝ) := by
      dsimp only [R, R_shift2]; push_cast; linarith only [Nat.le_ceil (4 * (A_tot + 30) * Real.log L)]
    calc Real.exp (2 * S_P1) * ((2 * S_P1) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ))
        ≤ Real.exp (2 * S_P1) * (((4 : ℝ)⁻¹) ^ (2 * R) * Real.exp (4 * (2 * S_P1))) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      _ ≤ Real.exp (2 * S_P1) * (Real.exp (-((2 * R : ℕ) : ℝ)) * Real.exp (4 * (2 * S_P1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4_inv (Real.exp_nonneg _)) (Real.exp_nonneg _)
      _ = Real.exp (10 * S_P1 - 2 * (R : ℝ)) := by
          rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
      _ ≤ Real.exp (-(A_tot + 30) * Real.log L) :=
          Real.exp_le_exp.mpr (by nlinarith only [hSP1_le, hR_ge, hA, hlogL_pos])
      _ = L ^ (-(A_tot + 30)) := by rw [Real.rpow_def_of_pos hLpos]; congr 1; ring
  have h1_bd : (32 * C_rb + 1024) * L ^ (A_tot + 35) ≤ Real.exp ((1 / 1000 : ℝ) * L) := by
    have h := hL1_bd L (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL_ge)
    rwa [Real.rpow_one] at h
  have h2_bd : (8 * C_rb + 16) * L ^ (A_tot + 35) ≤ Real.exp ((1 / 200 : ℝ) * L ^ (7 / 10 : ℝ)) :=
    hL2_bd L (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL_ge)
  have hRough_bd : ∀ M : ℕ, 2 ≤ M → Even M → M ≤ x * x * x →
      |∑ d ∈ (Finset.Icc 1 U).filter (fun d => d.Coprime M ∧ isRoughZ z d),
          (μ d : ℝ) / (Nat.totient d : ℝ)| ≤ L ^ (-(A_tot + 30)) ∧
      |∑ d ∈ (Finset.Icc 1 U).filter (fun d => d.Coprime M ∧ isRoughZ z d),
          -(μ d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ) - S0 M / E1 z M| ≤
        (1 + S0 M) * L ^ (-(A_tot + 30)) :=
    fun M hM2 hMev hMx3 =>
      rough_moebius_totient_small_shift2 hCrb hx100 hL10000 hL_7_10 hL_2_5 hz8 hz_le_exp
        hU16 (by nlinarith only [hU16, h2U2x]) hU_ge_half h1_bd h2_bd hM2 hMx3
        (hRoughB z M U hz8 hM2 hMev hU16)
  have hU_small1 : 12 * (U : ℝ) ^ 2 * L ^ (7 : ℝ) ≤ (x : ℝ) / (16 * L ^ A_tot) := by
    rw [le_div_iff₀ (by positivity), hx_eq_exp]
    have hU2 : (U : ℝ) ^ 2 ≤ Real.exp (L / 10) := by
      calc (U : ℝ) ^ 2 ≤ (Real.exp (L / 20)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hU_le_exp 2
        _ = Real.exp (L / 10) := by rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
    have h192 : 192 * L ^ (A_tot + 7) ≤ Real.exp ((9 / 10 : ℝ) * L) := by
      have hle := Real.rpow_le_rpow_of_exponent_le hL1 (show A_tot + 7 ≤ A_tot + 35 by linarith)
      have h2 : 192 * L ^ (A_tot + 7) ≤ (32 * C_rb + 1024) * L ^ (A_tot + 35) :=
        mul_le_mul (by linarith) hle (by positivity) (by positivity)
      exact (h2.trans h1_bd).trans (Real.exp_le_exp.mpr (by linarith))
    have hpow : L ^ (7 : ℝ) * L ^ A_tot = L ^ (A_tot + 7) := by rw [← Real.rpow_add hLpos]; congr 1; ring
    calc 12 * (U : ℝ) ^ 2 * L ^ (7 : ℝ) * (16 * L ^ A_tot)
        = (U : ℝ) ^ 2 * (192 * L ^ (A_tot + 7)) := by rw [← hpow]; ring
      _ ≤ Real.exp (L / 10) * Real.exp ((9 / 10 : ℝ) * L) := mul_le_mul hU2 h192 (by positivity) (Real.exp_nonneg _)
      _ = Real.exp L := by rw [← Real.exp_add]; congr 1; ring
  have hU_small2 : 2 * (U : ℝ) ^ 2 * L * (x : ℝ) ^ (885 / 1000 : ℝ) ≤ (x : ℝ) / (16 * L ^ A_tot) := by
    rw [le_div_iff₀ (by positivity), hx_eq_exp]
    have hU2 : (U : ℝ) ^ 2 ≤ Real.exp (L / 10) := by
      calc (U : ℝ) ^ 2 ≤ (Real.exp (L / 20)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hU_le_exp 2
        _ = Real.exp (L / 10) := by rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
    have hx885 : (Real.exp L) ^ (885 / 1000 : ℝ) = Real.exp ((885 / 1000 : ℝ) * L) := by
      rw [← Real.exp_mul]; congr 1; ring
    rw [hx885]
    have h32 : 32 * L ^ (A_tot + 1) ≤ Real.exp ((15 / 1000 : ℝ) * L) := by
      have hle := Real.rpow_le_rpow_of_exponent_le hL1 (show A_tot + 1 ≤ A_tot + 35 by linarith)
      have h2 : 32 * L ^ (A_tot + 1) ≤ (32 * C_rb + 1024) * L ^ (A_tot + 35) :=
        mul_le_mul (by linarith) hle (by positivity) (by positivity)
      exact (h2.trans h1_bd).trans (Real.exp_le_exp.mpr (by linarith))
    have hpow : L * L ^ A_tot = L ^ (A_tot + 1) := by
      conv_lhs => arg 1; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hLpos]; congr 1; ring
    calc 2 * (U : ℝ) ^ 2 * L * Real.exp ((885 / 1000 : ℝ) * L) * (16 * L ^ A_tot)
        = (U : ℝ) ^ 2 * Real.exp ((885 / 1000 : ℝ) * L) * (32 * L ^ (A_tot + 1)) := by rw [← hpow]; ring
      _ ≤ (Real.exp (L / 10) * Real.exp ((885 / 1000 : ℝ) * L)) * Real.exp ((15 / 1000 : ℝ) * L) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hU2 (Real.exp_nonneg _)) h32 (by positivity) (by positivity)
      _ = Real.exp L := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  exact ⟨hL10000, hz8, hU16, h2U2x, hlog_z, hSP1_le, hexp_2SP1, hexp_3SP1, hEbonf,
    hinv_z, hRough_bd, hU_small1, hU_small2⟩

private lemma exists_shift2_char_decomp_threshold (k : ℕ) {A_tot : ℝ} (hA : 10 ≤ A_tot) :
    ∃ x₀ : ℕ, 100 ≤ x₀ ∧ ∀ x : ℕ, x₀ ≤ x →
      let L : ℝ := Real.log (x : ℝ)
      let z : ℕ := GoldbachTypeI.q1n x
      let U : ℕ := GoldbachVaughan.q6k (1 / 2 : ℝ) x
      let R : ℕ := R_shift2 A_tot x
      let S1 := (P1 z 2).powerset.filter (fun s => s.card ≤ 2 * R)
      ∀ (z_c : ℂ), ‖z_c‖ ≤ 1 →
      ∀ (J : Finset ℕ), J ∈ (Finset.range (GoldbachTypeI.q6j x)).powersetCard (3 * k) →
      ∀ (q N₁ N₂ : ℕ), 1 ≤ q → q ≤ 2 * U * U → isRoughZ z q →
        N₁ ≤ N₂ → q * N₂ ≤ 2 * x →
      ∀ (w : ℕ → ℝ),
        (∀ u ∈ Finset.Ioc (q * N₁ + 2) (q * N₂ + 2), 0 ≤ w u ∧ w u ≤ 2 * L) →
        MonotoneOn w (Finset.Ioc (q * N₁ + 2) (q * N₂ + 2) : Set ℕ) →
      ‖(∑ c ∈ (Finset.Ioc N₁ N₂).filter (fun c => isRoughZ z c),
          (w (q * c + 2) : ℂ) * F_J x k J z_c (q * c + 2)) -
        ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((q * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
          ∑ u ∈ (Finset.Ioc (q * N₁ + 2) (q * N₂ + 2)).filter
            (fun u => Odd u ∧ u.Coprime (q * ∏ p ∈ s, p)),
            (w u : ℂ) * F_J x k J z_c u‖ ≤
        ((N₂ - N₁ : ℕ) : ℝ) / L ^ (A_tot + 20) + (x : ℝ) ^ (885 / 1000 : ℝ) := by
  obtain ⟨x_r, hxr100, hParams⟩ := exists_shift2_params_threshold hA
  obtain ⟨C_np, hCnp, hCD⟩ := rough_prog_char_decomp_shift2 GoldbachSubexp.grh_goldbach
  let C_R : ℝ := 10 * (A_tot + 30) + 10
  let C_big : ℝ := (2 : ℝ) ^ (3 * k) * (20 + 20 * C_np) * C_R ^ 2 + 20
  obtain ⟨L_exp, _, hLexp⟩ := exp_rpow_beats_poly_local
    (C := C_big) (α := 4) (c := 4 / 1000) (β := 1) (by positivity) (by norm_num) (by norm_num) (by norm_num)
  let L_gap : ℝ := (2000 * (80 * (A_tot + 30) + 20)) ^ (5 / 3 : ℝ)
  let L_k : ℝ := 32 * (2 : ℝ) ^ (3 * k) + 100
  let L₀ : ℝ := max (max L_exp L_gap) L_k
  let x₀ : ℕ := max x_r (⌈Real.exp L₀⌉₊ + 1)
  refine ⟨x₀, le_trans hxr100 (le_max_left _ _), fun x hx => ?_⟩
  intro L z U R S1 z_c hz_c J hJmem q N₁ N₂ hq1 hqU hq_r hN12 hqN2 w hw_bd hw_mono
  rcases Finset.mem_powersetCard.mp hJmem with ⟨hJsub, hJcard⟩
  have hP := hParams x ((le_max_left _ _).trans hx)
  dsimp only at hP
  rcases hP with ⟨hL10000, hz8, hU16, h2U2x, hlog_z, hSP1_le, hexp_2SP1, _, hEbonf, _, _, _, _⟩
  have hx100 : 100 ≤ x := (le_trans hxr100 (le_max_left _ _)).trans hx
  have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_eq_exp : (x : ℝ) = Real.exp L := (Real.exp_log hxpos).symm
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL_ge : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp L₀⌉₊ ≤ x by
        have := (le_max_right x_r _).trans hx; omega))
    calc L₀ = Real.log (Real.exp L₀) := (Real.log_exp L₀).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos _) h1
  have hPool_sub : ∀ j ∈ J ∪ avoidPools x J, GoldbachTypeI.q02 x 2 j ⊆ P1 z 2 := by
    intro j hj
    have hjB : j < GoldbachTypeI.q6j x := by
      rcases Finset.mem_union.mp hj with h1 | h2
      · exact Finset.mem_range.mp (hJsub h1)
      · exact Finset.mem_range.mp (avoidPools_subset x J h2)
    exact q02_subset_P1_two (by omega) hjB
  have hP1_pr : ∀ p ∈ P1 z 2, Nat.Prime p ∧ 2 < p := fun p hp =>
    ⟨(mem_P1_two_iff.mp hp).2.2.1, (mem_P1_two_iff.mp hp).2.2.2⟩
  have hraw := hCD z_c hz_c (3 * x) z q N₁ N₂ R R (by omega) hz8 hq1 hq_r.2 hN12 (by omega)
    J (avoidPools x J) (GoldbachTypeI.q02 x 2) (P1 z 2) hPool_sub hP1_pr w (2 * L) (by linarith) hw_bd hw_mono
  dsimp only at hraw
  have hcongr1 :
      (∑ c ∈ (Finset.Ioc N₁ N₂).filter (fun c => isRoughZ z c),
          (w (q * c + 2) : ℂ) * F_J x k J z_c (q * c + 2)) -
        ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((q * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
          ∑ u ∈ (Finset.Ioc (q * N₁ + 2) (q * N₂ + 2)).filter
            (fun u => Odd u ∧ u.Coprime (q * ∏ p ∈ s, p)),
            (w u : ℂ) * F_J x k J z_c u =
      (∑ c ∈ (Finset.Ioc N₁ N₂).filter (fun c => isRoughZ z c),
          (w (q * c + 2) : ℂ) * (if (∀ j ∈ J, ∃ p ∈ GoldbachTypeI.q02 x 2 j, p ∣ q * c + 2) ∧
              (∀ j ∈ avoidPools x J, ∀ p ∈ GoldbachTypeI.q02 x 2 j, ¬ p ∣ q * c + 2)
            then z_c ^ ArithmeticFunction.cardFactors (q * c + 2) else 0)) -
        ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((q * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
          ∑ u ∈ (Finset.Ioc (q * N₁ + 2) (q * N₂ + 2)).filter
            (fun u => Odd u ∧ u.Coprime (q * ∏ p ∈ s, p)),
            (w u : ℂ) * (if (∀ j ∈ J, ∃ p ∈ GoldbachTypeI.q02 x 2 j, p ∣ u) ∧
              (∀ j ∈ avoidPools x J, ∀ p ∈ GoldbachTypeI.q02 x 2 j, ¬ p ∣ u)
            then z_c ^ ArithmeticFunction.cardFactors u else 0) := by
    refine congrArg₂ Sub.sub ?_ ?_
    · exact Finset.sum_congr rfl fun c _ => by rw [F_J_eq_pool_indicator hJsub hJcard]
    · exact Finset.sum_congr rfl fun s _ => congrArg (_ * ·)
        (Finset.sum_congr rfl fun u _ => by rw [F_J_eq_pool_indicator hJsub hJcard])
  rw [hcongr1]
  refine hraw.trans ?_
  set S_P1 : ℝ := ∑ p ∈ P1 z 2, (1 : ℝ) / (p : ℝ)
  have hSP1_nn : 0 ≤ S_P1 := Finset.sum_nonneg fun _ _ => by positivity
  have hSP1_fac : S_P1 ^ (2 * R) / (Nat.factorial (2 * R) : ℝ) ≤ L ^ (-(A_tot + 30)) := by
    have h1 : S_P1 ^ (2 * R) ≤ (2 * S_P1) ^ (2 * R) := pow_le_pow_left₀ hSP1_nn (by linarith) _
    have h2 : (1 : ℝ) ≤ Real.exp (2 * S_P1) := Real.one_le_exp (by linarith)
    calc S_P1 ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)
        ≤ (2 * S_P1) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ) := div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ ≤ Real.exp (2 * S_P1) * ((2 * S_P1) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) :=
          le_mul_of_one_le_left (by positivity) h2
      _ ≤ L ^ (-(A_tot + 30)) := hEbonf
  have hq_phi : (q : ℝ) / (q.totient : ℝ) ≤ 3 :=
    rough_div_totient_le_three hz8 hq1 ((hqU.trans h2U2x).trans (by omega)) hq_r.2 hlog_z
  have hS1_phi : ∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) ≤ L ^ (6 : ℝ) :=
    sum_bonf_inv_totient_le_exp_two.trans hexp_2SP1
  have hLk : 32 * (2 : ℝ) ^ (3 * k) ≤ L := by linarith only [(le_max_right (max L_exp L_gap) L_k).trans hL_ge]
  have hPartA :
      (2 * L) * (((N₂ - N₁ : ℕ) : ℝ) * (S_P1 ^ (2 * R) / (Nat.factorial (2 * R) : ℝ))) +
      (2 : ℝ) ^ J.card * (2 * (2 * L) * (((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
        (∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) * (S_P1 ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)))) ≤
      ((N₂ - N₁ : ℕ) : ℝ) / L ^ (A_tot + 20) := by
    rw [hJcard]
    have hcoeff : 2 * L + (2 : ℝ) ^ (3 * k) * (4 * L * (3 * L ^ (6 : ℝ))) ≤ L ^ (10 : ℝ) := by
      have h1 : (2 : ℝ) ^ (3 * k) * (12 * L * L ^ (6 : ℝ)) ≤ L * L * L ^ (6 : ℝ) := by
        have h12 : (2 : ℝ) ^ (3 * k) * 12 ≤ L := by linarith only [hLk, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 * k)]
        have hmul := mul_le_mul_of_nonneg_right h12 (mul_nonneg hLpos.le (Real.rpow_nonneg hLpos.le (6 : ℝ)))
        linarith only [hmul,
          show (2 : ℝ) ^ (3 * k) * 12 * (L * L ^ (6 : ℝ)) = (2 : ℝ) ^ (3 * k) * (12 * L * L ^ (6 : ℝ)) by ring,
          show L * (L * L ^ (6 : ℝ)) = L * L * L ^ (6 : ℝ) by ring]
      have h2 : L * L * L ^ (6 : ℝ) = L ^ (8 : ℝ) := by
        rw [show L * L = L ^ (2 : ℝ) by rw [← sq, ← Real.rpow_natCast]; norm_num, ← Real.rpow_add hLpos]; norm_num
      have hL8 : L ^ (8 : ℝ) ≤ L ^ (10 : ℝ) / 2 := by
        have hpow : L ^ (10 : ℝ) = L ^ (2 : ℝ) * L ^ (8 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
        have hL2 : (2 : ℝ) ≤ L ^ (2 : ℝ) :=
          (by linarith only [hL10000] : (2 : ℝ) ≤ L).trans
            ((Real.rpow_one L).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
        rw [hpow]; nlinarith only [hL2, Real.rpow_pos_of_pos hLpos (8 : ℝ)]
      have h2L_le : 2 * L ≤ L ^ (10 : ℝ) / 2 := by
        have h1' : L ^ (2 : ℝ) ≤ L ^ (8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        have h2' : 2 * L ≤ L ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith only [hL10000]
        linarith only [h1', h2', hL8]
      rw [h2] at h1
      linarith only [h1, hL8, h2L_le,
        show (2 : ℝ) ^ (3 * k) * (4 * L * (3 * L ^ (6 : ℝ))) = (2 : ℝ) ^ (3 * k) * (12 * L * L ^ (6 : ℝ)) by ring]
    have hmul_le : (2 : ℝ) ^ (3 * k) * (2 * (2 * L) * (((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
        (∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) * (S_P1 ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)))) ≤
        (2 : ℝ) ^ (3 * k) * (4 * L * (3 * L ^ (6 : ℝ))) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) := by
      have hinner : ((q : ℝ) / (q.totient : ℝ)) * (∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) ≤ 3 * L ^ (6 : ℝ) :=
        mul_le_mul hq_phi hS1_phi (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
      have h1 : ((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
          (∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) * (S_P1 ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) ≤
          (3 * L ^ (6 : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) := by
        have h2 := mul_le_mul hinner (mul_le_mul_of_nonneg_left hSP1_fac (Nat.cast_nonneg (N₂ - N₁))) (by positivity) (by positivity)
        linarith only [h2,
          show (((q : ℝ) / (q.totient : ℝ)) * (∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ))) *
              (((N₂ - N₁ : ℕ) : ℝ) * (S_P1 ^ (2 * R) / (Nat.factorial (2 * R) : ℝ))) =
            ((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
              (∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) * (S_P1 ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) by ring,
          show (3 * L ^ (6 : ℝ)) * (((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30))) =
            (3 * L ^ (6 : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) by ring]
      have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (2 : ℝ) ^ (3 * k) * (4 * L) by positivity)
      linarith only [h3,
        show (2 : ℝ) ^ (3 * k) * (4 * L) * ((3 * L ^ (6 : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30))) =
          (2 : ℝ) ^ (3 * k) * (4 * L * (3 * L ^ (6 : ℝ))) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) by ring,
        show (2 : ℝ) ^ (3 * k) * (4 * L) * (((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
            (∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) * (S_P1 ^ (2 * R) / (Nat.factorial (2 * R) : ℝ))) =
          (2 : ℝ) ^ (3 * k) * (2 * (2 * L) * (((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
            (∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) * (S_P1 ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)))) by ring]
    have hfirst : (2 * L) * (((N₂ - N₁ : ℕ) : ℝ) * (S_P1 ^ (2 * R) / (Nat.factorial (2 * R) : ℝ))) ≤
        (2 * L) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) := by
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSP1_fac (Nat.cast_nonneg (N₂ - N₁))) (by linarith : (0 : ℝ) ≤ 2 * L)
      linarith only [h1,
        show (2 * L) * (((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30))) = (2 * L) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) by ring]
    have hpow_neg : L ^ (10 : ℝ) * L ^ (-(A_tot + 30)) = 1 / L ^ (A_tot + 20) := by
      rw [← Real.rpow_add hLpos, show (10 : ℝ) + -(A_tot + 30) = -(A_tot + 20) by ring, Real.rpow_neg hLpos.le, one_div]
    calc _ ≤ (2 * L + (2 : ℝ) ^ (3 * k) * (4 * L * (3 * L ^ (6 : ℝ)))) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) := by
          linarith only [hfirst, hmul_le,
            show (2 * L + (2 : ℝ) ^ (3 * k) * (4 * L * (3 * L ^ (6 : ℝ)))) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) =
              (2 * L) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) +
              (2 : ℝ) ^ (3 * k) * (4 * L * (3 * L ^ (6 : ℝ))) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) by ring]
      _ ≤ L ^ (10 : ℝ) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) := by
          have h1 := mul_le_mul_of_nonneg_right hcoeff (show (0 : ℝ) ≤ ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) by positivity)
          linarith only [h1,
            show (2 * L + (2 : ℝ) ^ (3 * k) * (4 * L * (3 * L ^ (6 : ℝ)))) * (((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30))) =
              (2 * L + (2 : ℝ) ^ (3 * k) * (4 * L * (3 * L ^ (6 : ℝ)))) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) by ring,
            show L ^ (10 : ℝ) * (((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30))) =
              L ^ (10 : ℝ) * ((N₂ - N₁ : ℕ) : ℝ) * L ^ (-(A_tot + 30)) by ring]
      _ = ((N₂ - N₁ : ℕ) : ℝ) * (L ^ (10 : ℝ) * L ^ (-(A_tot + 30))) := by ring
      _ = ((N₂ - N₁ : ℕ) : ℝ) / L ^ (A_tot + 20) := by rw [hpow_neg, mul_one_div]
  have hP1_card : (P1 z 2).card ≤ z := by
    have hsub : P1 z 2 ⊆ Finset.Icc 1 z := fun p hp => (Finset.mem_filter.mp hp).1
    exact (Finset.card_le_card hsub).trans (by simp)
  have hR_le_CL : ((2 * R + 1 : ℕ) : ℝ) ≤ C_R * L := by
    have hlogL : Real.log L ≤ L := by linarith only [Real.log_le_sub_one_of_pos hLpos]
    have hfl : (R : ℝ) ≤ 4 * (A_tot + 30) * Real.log L + 2 := by
      dsimp only [R, R_shift2]; push_cast
      linarith only [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * (A_tot + 30) * Real.log L by
        have := Real.log_nonneg hL1; positivity)]
    have hR1 : (R : ℝ) ≤ 4 * (A_tot + 30) * L + 2 := by nlinarith only [hfl, hlogL, hA]
    dsimp only [C_R]; push_cast; nlinarith only [hR1, hL10000, hA]
  have hz2R_le : ((z + 1 : ℕ) : ℝ) ^ (2 * R) ≤ Real.exp (L / 1000) := by
    have hz1 : ((z + 1 : ℕ) : ℝ) ≤ Real.exp (L ^ (3 / 10 : ℝ) + 1) := by
      have hz_le : (z : ℝ) ≤ Real.exp (L ^ (3 / 10 : ℝ)) := Nat.floor_le (Real.exp_nonneg _)
      have h1_le : (1 : ℝ) ≤ Real.exp (L ^ (3 / 10 : ℝ)) := Real.one_le_exp (by positivity)
      have h2_le : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      push_cast
      calc (z : ℝ) + 1 ≤ 2 * Real.exp (L ^ (3 / 10 : ℝ)) := by linarith only [hz_le, h1_le]
        _ ≤ Real.exp 1 * Real.exp (L ^ (3 / 10 : ℝ)) := mul_le_mul_of_nonneg_right h2_le (Real.exp_nonneg _)
        _ = Real.exp (L ^ (3 / 10 : ℝ) + 1) := by rw [← Real.exp_add]; ring_nf
    have hlogL_110 : Real.log L ≤ 10 * L ^ (1 / 10 : ℝ) := by
      have h1 : Real.log (L ^ (1 / 10 : ℝ)) ≤ L ^ (1 / 10 : ℝ) := by
        linarith only [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos (1 / 10 : ℝ))]
      rw [Real.log_rpow hLpos] at h1; linarith only [h1]
    have hL110_ge1 : (1 : ℝ) ≤ L ^ (1 / 10 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    have h2R_le : ((2 * R : ℕ) : ℝ) ≤ (80 * (A_tot + 30) + 20) * L ^ (1 / 10 : ℝ) := by
      have hfl : (R : ℝ) ≤ 4 * (A_tot + 30) * Real.log L + 2 := by
        dsimp only [R, R_shift2]; push_cast
        linarith only [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * (A_tot + 30) * Real.log L by
          have := Real.log_nonneg hL1; positivity)]
      push_cast; nlinarith only [hfl, hlogL_110, hL110_ge1, hA]
    have hL_35 : 2000 * (80 * (A_tot + 30) + 20) ≤ L ^ (3 / 5 : ℝ) := by
      have h1 : L_gap ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 3 / 5 by norm_num)
      dsimp only [L_gap] at h2
      rw [← Real.rpow_mul (by positivity), show (5 / 3 : ℝ) * (3 / 5) = 1 by norm_num, Real.rpow_one] at h2
      exact h2
    have hprod : ((2 * R : ℕ) : ℝ) * (L ^ (3 / 10 : ℝ) + 1) ≤ L / 1000 := by
      have h1 : L ^ (3 / 10 : ℝ) + 1 ≤ 2 * L ^ (3 / 10 : ℝ) := by
        have hge1 : (1 : ℝ) ≤ L ^ (3 / 10 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
        linarith only [hge1]
      have h2 : ((2 * R : ℕ) : ℝ) * (2 * L ^ (3 / 10 : ℝ)) ≤
          2 * (80 * (A_tot + 30) + 20) * L ^ (2 / 5 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right h2R_le (show (0 : ℝ) ≤ 2 * L ^ (3 / 10 : ℝ) by positivity)
        have hpow : L ^ (1 / 10 : ℝ) * L ^ (3 / 10 : ℝ) = L ^ (2 / 5 : ℝ) := by
          rw [← Real.rpow_add hLpos]; norm_num
        linarith only [hmul, show (80 * (A_tot + 30) + 20) * L ^ (1 / 10 : ℝ) * (2 * L ^ (3 / 10 : ℝ)) =
          2 * (80 * (A_tot + 30) + 20) * L ^ (2 / 5 : ℝ) by rw [← hpow]; ring]
      have h3 : 2000 * (80 * (A_tot + 30) + 20) * L ^ (2 / 5 : ℝ) ≤ L := by
        have hmul := mul_le_mul_of_nonneg_right hL_35 (Real.rpow_nonneg hLpos.le (2 / 5 : ℝ))
        rw [← Real.rpow_add hLpos, show (3 / 5 : ℝ) + 2 / 5 = 1 by norm_num, Real.rpow_one] at hmul
        exact hmul
      have h4 : ((2 * R : ℕ) : ℝ) * (L ^ (3 / 10 : ℝ) + 1) ≤ ((2 * R : ℕ) : ℝ) * (2 * L ^ (3 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      linarith only [h2, h3, h4]
    calc ((z + 1 : ℕ) : ℝ) ^ (2 * R) ≤ (Real.exp (L ^ (3 / 10 : ℝ) + 1)) ^ (2 * R) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hz1 (2 * R)
      _ = Real.exp (((2 * R : ℕ) : ℝ) * (L ^ (3 / 10 : ℝ) + 1)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (L / 1000) := Real.exp_le_exp.mpr hprod
  have hcard_bd := card_powerset_le_bound (P1 z 2) (2 * R)
  have hpc_le : (((P1 z 2).powersetCard (2 * R)).card : ℝ) ≤ Real.exp (L / 1000) := by
    refine hcard_bd.1.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ (2 * R)).trans hz2R_le)
    exact_mod_cast (hP1_card.trans (Nat.le_succ z))
  have hCR_nn : 0 ≤ C_R := by dsimp only [C_R]; linarith only [hA]
  have hS1_le : (S1.card : ℝ) ≤ C_R * L * Real.exp (L / 1000) := by
    refine hcard_bd.2.trans ?_
    have hbase : (((P1 z 2).card + 1 : ℕ) : ℝ) ^ (2 * R) ≤ Real.exp (L / 1000) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.succ_le_succ hP1_card) (2 * R)).trans hz2R_le
    exact mul_le_mul hR_le_CL hbase (pow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg hCR_nn hLpos.le)
  have hqz_rpow : ((q : ℝ) * (z : ℝ) ^ (2 * R)) ^ (1 / 1000 : ℝ) ≤ Real.exp (2 / 1000 * L) := by
    have hqz_le : (q : ℝ) * (z : ℝ) ^ (2 * R) ≤ Real.exp (2 * L) := by
      have hq_le_x : (q : ℝ) ≤ Real.exp L := by rw [← hx_eq_exp]; exact_mod_cast (hqU.trans h2U2x)
      have hz_le2 : (z : ℝ) ^ (2 * R) ≤ Real.exp L :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ z) (2 * R)).trans
          (hz2R_le.trans (Real.exp_le_exp.mpr (by linarith only [hL10000])))
      calc (q : ℝ) * (z : ℝ) ^ (2 * R) ≤ Real.exp L * Real.exp L := mul_le_mul hq_le_x hz_le2 (by positivity) (Real.exp_nonneg _)
        _ = Real.exp (2 * L) := by rw [← Real.exp_add]; ring_nf
    calc ((q : ℝ) * (z : ℝ) ^ (2 * R)) ^ (1 / 1000 : ℝ) ≤ (Real.exp (2 * L)) ^ (1 / 1000 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hqz_le (by norm_num)
      _ = Real.exp (2 / 1000 * L) := by rw [← Real.exp_mul]; congr 1; ring
  have h3x78 : ((3 * x : ℕ) : ℝ) ^ (7 / 8 : ℝ) ≤ 3 * Real.exp (7 / 8 * L) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hxpos.le, hx_eq_exp, ← Real.exp_mul]
    have h3 : (3 : ℝ) ^ (7 / 8 : ℝ) ≤ 3 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans (Real.rpow_one 3).le
    have hcomm : L * (7 / 8) = 7 / 8 * L := by ring
    rw [hcomm]
    exact mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
  have hPartB :
      (2 * L) * (((P1 z 2).powersetCard (2 * R)).card : ℝ) +
      (2 : ℝ) ^ J.card * (2 * (2 * L) * ((S1.card : ℝ) * (((P1 z 2).powersetCard (2 * R)).card : ℝ)) +
        C_np * (S1.card : ℝ) * (S1.card : ℝ) * (2 * L) * ((3 * x : ℕ) : ℝ) ^ (7 / 8 : ℝ) *
          ((q : ℝ) * (z : ℝ) ^ (2 * R)) ^ (1 / 1000 : ℝ)) ≤
      (x : ℝ) ^ (885 / 1000 : ℝ) := by
    rw [hJcard]
    have hE1 : Real.exp (L / 1000) ≤ Real.exp (879 / 1000 * L) := Real.exp_le_exp.mpr (by linarith only [hL10000])
    have hE2 : Real.exp (L / 1000) * Real.exp (L / 1000) ≤ Real.exp (879 / 1000 * L) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hL10000])
    have hx885 : (x : ℝ) ^ (885 / 1000 : ℝ) = Real.exp (885 / 1000 * L) := by
      rw [hx_eq_exp, ← Real.exp_mul]; congr 1; ring
    have hB1 : (2 * L) * (((P1 z 2).powersetCard (2 * R)).card : ℝ) ≤ 2 * L ^ (4 : ℝ) * Real.exp (879 / 1000 * L) := by
      have hL_le4 : L ≤ L ^ (4 : ℝ) := (Real.rpow_one L).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
      have h1 := mul_le_mul hL_le4 (hpc_le.trans hE1) (Nat.cast_nonneg _) (Real.rpow_nonneg hLpos.le _)
      linarith only [h1]
    have hB2 : 2 * (2 * L) * ((S1.card : ℝ) * (((P1 z 2).powersetCard (2 * R)).card : ℝ)) ≤
        4 * C_R * L ^ (4 : ℝ) * Real.exp (879 / 1000 * L) := by
      have h1 : (S1.card : ℝ) * (((P1 z 2).powersetCard (2 * R)).card : ℝ) ≤
          C_R * L * Real.exp (879 / 1000 * L) := by
        calc _ ≤ (C_R * L * Real.exp (L / 1000)) * Real.exp (L / 1000) :=
              mul_le_mul hS1_le hpc_le (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hCR_nn hLpos.le) (Real.exp_nonneg _))
          _ = C_R * L * (Real.exp (L / 1000) * Real.exp (L / 1000)) := by ring
          _ ≤ C_R * L * Real.exp (879 / 1000 * L) := mul_le_mul_of_nonneg_left hE2 (mul_nonneg hCR_nn hLpos.le)
      have hL24 : L * L ≤ L ^ (4 : ℝ) := by
        rw [← sq, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      calc 2 * (2 * L) * ((S1.card : ℝ) * (((P1 z 2).powersetCard (2 * R)).card : ℝ))
          ≤ 2 * (2 * L) * (C_R * L * Real.exp (879 / 1000 * L)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 4 * C_R * (L * L) * Real.exp (879 / 1000 * L) := by ring
        _ ≤ 4 * C_R * L ^ (4 : ℝ) * Real.exp (879 / 1000 * L) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL24 (mul_nonneg (by norm_num) hCR_nn)) (Real.exp_nonneg _)
    have hB3 : C_np * (S1.card : ℝ) * (S1.card : ℝ) * (2 * L) * ((3 * x : ℕ) : ℝ) ^ (7 / 8 : ℝ) *
          ((q : ℝ) * (z : ℝ) ^ (2 * R)) ^ (1 / 1000 : ℝ) ≤
        6 * C_np * C_R ^ 2 * L ^ (4 : ℝ) * Real.exp (879 / 1000 * L) := by
      have hS1_sq : (S1.card : ℝ) * (S1.card : ℝ) ≤ C_R ^ 2 * L ^ 2 * Real.exp (2 / 1000 * L) := by
        calc _ ≤ (C_R * L * Real.exp (L / 1000)) * (C_R * L * Real.exp (L / 1000)) :=
              mul_le_mul hS1_le hS1_le (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hCR_nn hLpos.le) (Real.exp_nonneg _))
          _ = C_R ^ 2 * L ^ 2 * (Real.exp (L / 1000) * Real.exp (L / 1000)) := by ring
          _ = C_R ^ 2 * L ^ 2 * Real.exp (2 / 1000 * L) := by rw [← Real.exp_add]; congr 2; ring
      have hL34 : L ^ 2 * L ≤ L ^ (4 : ℝ) := by
        rw [show L ^ 2 * L = L ^ 3 by ring, ← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      calc _ = C_np * ((S1.card : ℝ) * (S1.card : ℝ)) * (2 * L) *
              (((3 * x : ℕ) : ℝ) ^ (7 / 8 : ℝ) * ((q : ℝ) * (z : ℝ) ^ (2 * R)) ^ (1 / 1000 : ℝ)) := by ring
        _ ≤ C_np * (C_R ^ 2 * L ^ 2 * Real.exp (2 / 1000 * L)) * (2 * L) *
              ((3 * Real.exp (7 / 8 * L)) * Real.exp (2 / 1000 * L)) := by
            have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS1_sq hCnp.le) (by linarith : (0 : ℝ) ≤ 2 * L)
            have h2 := mul_le_mul h3x78 hqz_rpow (by positivity) (by positivity)
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 6 * C_np * C_R ^ 2 * (L ^ 2 * L) * (Real.exp (2 / 1000 * L) * Real.exp (7 / 8 * L) * Real.exp (2 / 1000 * L)) := by ring
        _ = 6 * C_np * C_R ^ 2 * (L ^ 2 * L) * Real.exp (879 / 1000 * L) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ ≤ 6 * C_np * C_R ^ 2 * L ^ (4 : ℝ) * Real.exp (879 / 1000 * L) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL34 (by positivity)) (Real.exp_nonneg _)
    have hCR1 : 1 ≤ C_R := by dsimp only [C_R]; linarith only [hA]
    have hsum_coeff : 2 + (2 : ℝ) ^ (3 * k) * (4 * C_R + 6 * C_np * C_R ^ 2) ≤ C_big := by
      dsimp only [C_big]
      have hCR_le : C_R ≤ C_R ^ 2 := by nlinarith only [hCR1]
      have hinner : 4 * C_R + 6 * C_np * C_R ^ 2 ≤ (20 + 20 * C_np) * C_R ^ 2 := by
        nlinarith only [hCR_le, hCR1, hCnp]
      have h2k_nn : 0 ≤ (2 : ℝ) ^ (3 * k) := pow_nonneg (by norm_num) _
      have hmul := mul_le_mul_of_nonneg_left hinner h2k_nn
      linarith only [hmul, show (2 : ℝ) ^ (3 * k) * ((20 + 20 * C_np) * C_R ^ 2) =
        (2 : ℝ) ^ (3 * k) * (20 + 20 * C_np) * C_R ^ 2 by ring]
    have hLexp_L : C_big * L ^ (4 : ℝ) ≤ Real.exp ((4 / 1000 : ℝ) * L) := by
      have h := hLexp L (((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge)
      rwa [Real.rpow_one] at h
    rw [hx885]
    calc _ ≤ (2 + (2 : ℝ) ^ (3 * k) * (4 * C_R + 6 * C_np * C_R ^ 2)) * (L ^ (4 : ℝ) * Real.exp (879 / 1000 * L)) := by
          have h2k_nn : 0 ≤ (2 : ℝ) ^ (3 * k) := by positivity
          have hadd := add_le_add hB2 hB3
          have hmul := mul_le_mul_of_nonneg_left hadd h2k_nn
          linarith only [hB1, hmul,
            show (2 + (2 : ℝ) ^ (3 * k) * (4 * C_R + 6 * C_np * C_R ^ 2)) * (L ^ (4 : ℝ) * Real.exp (879 / 1000 * L)) =
              2 * L ^ (4 : ℝ) * Real.exp (879 / 1000 * L) +
              (2 : ℝ) ^ (3 * k) * (4 * C_R * L ^ (4 : ℝ) * Real.exp (879 / 1000 * L) +
                6 * C_np * C_R ^ 2 * L ^ (4 : ℝ) * Real.exp (879 / 1000 * L)) by ring]
      _ ≤ C_big * (L ^ (4 : ℝ) * Real.exp (879 / 1000 * L)) :=
          mul_le_mul_of_nonneg_right hsum_coeff (by positivity)
      _ = (C_big * L ^ (4 : ℝ)) * Real.exp (879 / 1000 * L) := by ring
      _ ≤ Real.exp ((4 / 1000 : ℝ) * L) * Real.exp (879 / 1000 * L) :=
          mul_le_mul_of_nonneg_right hLexp_L (Real.exp_nonneg _)
      _ = Real.exp (883 / 1000 * L) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (885 / 1000 * L) := Real.exp_le_exp.mpr (by linarith only [hL10000])
  linarith only [hPartA, hPartB]

/-- Quantitative GRH asymptotic for Vaughan Type I sum `vaughanT1` at shift +2. -/
theorem typeI_T1_shift2_asymp (k : ℕ) (hk : 1 ≤ k) {A_tot : ℝ} (hA : 10 ≤ A_tot) :
    ∃ x0 : ℕ, 16 ≤ x0 ∧ ∀ x ≥ x0, ∀ z_c : ℂ, ‖z_c‖ ≤ 1 →
      ∀ J ∈ (Finset.range (GoldbachTypeI.q6j x)).powersetCard (3 * k),
        ‖vaughanT1 x (fun n => F_J x k J z_c (n + 2)) -
          ∑ u ∈ (Finset.Ioc (x + 2) (2 * x + 2)).filter Odd,
            (S0 (2 * u) : ℂ) * F_J x k J z_c u‖ ≤
          (x : ℝ) / (Real.log (x : ℝ)) ^ A_tot := by
  have _ := hk
  obtain ⟨x_r, hxr100, hParams⟩ := exists_shift2_params_threshold hA
  obtain ⟨x_c, hxc100, hCD⟩ := exists_shift2_char_decomp_threshold k hA
  refine ⟨max x_r x_c, by omega, fun x hx z_c hz_c J hJ => ?_⟩
  have hP := hParams x ((le_max_left _ _).trans hx)
  dsimp only at hP
  rcases hP with ⟨hL10000, hz8, hU16, h2U2x, hlog_z, _, hexp_2SP1, hexp_3SP1, hEbonf,
    _, hRough_bd, hU_small1, hU_small2⟩
  have hC := hCD x ((le_max_right _ _).trans hx) z_c hz_c J hJ
  have hx100 : 100 ≤ x := (le_trans hxr100 (le_max_left _ _)).trans hx
  have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
  set L : ℝ := Real.log (x : ℝ)
  set z : ℕ := GoldbachTypeI.q1n x
  set U : ℕ := GoldbachVaughan.q6k (1 / 2 : ℝ) x
  set R : ℕ := R_shift2 A_tot x
  set S1 := (P1 z 2).powerset.filter (fun s => s.card ≤ 2 * R)
  set D_set := (Finset.Icc 1 U).filter (fun d => isRoughZ z d)
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL2_le : Real.log ((2 * x : ℕ) : ℝ) ≤ 2 * L := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hxpos.ne']
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hvT1_eq : vaughanT1 x (fun n => F_J x k J z_c (n + 2)) =
      ∑ d ∈ D_set, (μ d : ℂ) *
        ∑ c ∈ (Finset.Ioc (x / d) (2 * x / d)).filter (fun c => isRoughZ z c),
          (Real.log (c : ℝ) : ℂ) * F_J x k J z_c (d * c + 2) := by
    unfold vaughanT1
    dsimp only [D_set]
    rw [Finset.sum_filter (s := Finset.Icc 1 U)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [q07_two_eq_indicator (by omega) hd1]
    by_cases hdr : isRoughZ z d
    · rw [ite_eq_left hdr, ite_eq_left hdr, mul_one, Complex.ofReal_intCast,
        Finset.sum_filter (s := Finset.Ioc (x / d) (2 * x / d))]
      congr 1
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc1 : 1 ≤ c := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hc).1)
      rw [q07_two_eq_indicator (by omega) hc1]
      split_ifs
      · simp only [mul_one]
      · simp only [mul_zero, Complex.ofReal_zero, zero_mul]
    · rw [ite_eq_right hdr, ite_eq_right hdr, mul_zero, Complex.ofReal_zero, zero_mul]
  let Princ : ℂ := ∑ d ∈ D_set, (μ d : ℂ) *
      ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((d * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
        ∑ u ∈ (Finset.Ioc (d * (x / d) + 2) (d * (2 * x / d) + 2)).filter
          (fun u => Odd u ∧ u.Coprime (d * ∏ p ∈ s, p)),
          ((Real.log ((u - 2 : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F_J x k J z_c u
  have hdiff_cd : ‖(∑ d ∈ D_set, (μ d : ℂ) *
        ∑ c ∈ (Finset.Ioc (x / d) (2 * x / d)).filter (fun c => isRoughZ z c),
          (Real.log (c : ℝ) : ℂ) * F_J x k J z_c (d * c + 2)) - Princ‖ ≤
      (x : ℝ) / (2 * L ^ A_tot) := by
    dsimp only [Princ]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hper_d : ∀ d ∈ D_set,
        ‖(μ d : ℂ) * ∑ c ∈ (Finset.Ioc (x / d) (2 * x / d)).filter (fun c => isRoughZ z c),
            (Real.log (c : ℝ) : ℂ) * F_J x k J z_c (d * c + 2) -
          (μ d : ℂ) * ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((d * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
            ∑ u ∈ (Finset.Ioc (d * (x / d) + 2) (d * (2 * x / d) + 2)).filter
              (fun u => Odd u ∧ u.Coprime (d * ∏ p ∈ s, p)),
              ((Real.log ((u - 2 : ℕ) : ℝ) - Real.log (d : ℝ) : ℝ) : ℂ) * F_J x k J z_c u‖ ≤
          (2 * (x : ℝ) / (d : ℝ)) / L ^ (A_tot + 20) + (x : ℝ) ^ (885 / 1000 : ℝ) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdI, hd_r⟩
      rcases Finset.mem_Icc.mp hdI with ⟨hd1, hdU⟩
      rw [← mul_sub, norm_mul]
      have hmu1 : ‖(μ d : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      refine (mul_le_mul_of_nonneg_right hmu1 (norm_nonneg _)).trans ?_
      rw [one_mul]
      let wd : ℕ → ℝ := fun u => Real.log ((u - 2 : ℕ) : ℝ) - Real.log (d : ℝ)
      have hN12 : x / d ≤ 2 * x / d := Nat.div_le_div_right (by omega)
      have hdN2 : d * (2 * x / d) ≤ 2 * x := Nat.mul_div_le (2 * x) d
      have hxd_pos : 1 ≤ x / d := Nat.div_pos (by nlinarith only [hdU, hU16, h2U2x]) (by omega)
      have hwd_bd : ∀ u ∈ Finset.Ioc (d * (x / d) + 2) (d * (2 * x / d) + 2), 0 ≤ wd u ∧ wd u ≤ 2 * L := by
        intro u hu
        rcases Finset.mem_Ioc.mp hu with ⟨hu1, hu2⟩
        have hd_le : d ≤ u - 2 := by
          have : d ≤ d * (x / d) := Nat.le_mul_of_pos_right d hxd_pos
          omega
        have hu_le : u - 2 ≤ 2 * x := by omega
        have hlog_ge : Real.log (d : ℝ) ≤ Real.log ((u - 2 : ℕ) : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hd_le)
        have hlog_le : Real.log ((u - 2 : ℕ) : ℝ) ≤ 2 * L :=
          (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hu_le)).trans hL2_le
        have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
        exact ⟨by dsimp only [wd]; linarith only [hlog_ge], by dsimp only [wd]; linarith only [hlog_le, hlogd_nn]⟩
      have hwd_mono : MonotoneOn wd (Finset.Ioc (d * (x / d) + 2) (d * (2 * x / d) + 2) : Set ℕ) := by
        intro u₁ hu₁ u₂ _ h12
        dsimp only [wd]
        have hu1_lo := (Finset.mem_Ioc.mp hu₁).1
        have hpos1 : 0 < u₁ - 2 := by
          have : d ≤ d * (x / d) := Nat.le_mul_of_pos_right d hxd_pos
          omega
        have hsub : u₁ - 2 ≤ u₂ - 2 := Nat.sub_le_sub_right h12 2
        linarith only [Real.log_le_log (Nat.cast_pos.mpr hpos1) (by exact_mod_cast hsub : ((u₁ - 2 : ℕ) : ℝ) ≤ ((u₂ - 2 : ℕ) : ℝ))]
      have hcongr_c : (∑ c ∈ (Finset.Ioc (x / d) (2 * x / d)).filter (fun c => isRoughZ z c),
            (Real.log (c : ℝ) : ℂ) * F_J x k J z_c (d * c + 2)) =
          ∑ c ∈ (Finset.Ioc (x / d) (2 * x / d)).filter (fun c => isRoughZ z c),
            (wd (d * c + 2) : ℂ) * F_J x k J z_c (d * c + 2) := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have hc1 : 1 ≤ c := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hc).1).1; omega
        have hlogc : wd (d * c + 2) = Real.log (c : ℝ) := by
          dsimp only [wd]
          rw [Nat.add_sub_cancel, Nat.cast_mul,
            Real.log_mul (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
          ring
        rw [hlogc]
      rw [hcongr_c]
      have hcd_d := hC d (x / d) (2 * x / d) hd1 (hdU.trans (by nlinarith only [hU16])) hd_r hN12 hdN2 wd hwd_bd hwd_mono
      refine hcd_d.trans (add_le_add (div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hLpos _).le) le_rfl)
      have hle : ((2 * x / d - x / d : ℕ) : ℝ) ≤ ((2 * x / d : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      have hdiv : ((2 * x / d : ℕ) : ℝ) ≤ 2 * (x : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
        have hm : (2 * x / d) * d ≤ 2 * x := by rw [mul_comm]; exact Nat.mul_div_le (2 * x) d
        exact_mod_cast hm
      exact hle.trans hdiv
    calc ∑ d ∈ D_set, ‖_‖
        ≤ ∑ d ∈ D_set, ((2 * (x : ℝ) / (d : ℝ)) / L ^ (A_tot + 20) + (x : ℝ) ^ (885 / 1000 : ℝ)) := Finset.sum_le_sum hper_d
      _ = (2 * (x : ℝ) / L ^ (A_tot + 20)) * (∑ d ∈ D_set, (1 : ℝ) / (d : ℝ)) + (D_set.card : ℝ) * (x : ℝ) ^ (885 / 1000 : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ (2 * (x : ℝ) / L ^ (A_tot + 20)) * (1 + L) + (U : ℝ) * (x : ℝ) ^ (885 / 1000 : ℝ) := by
          have hsum_inv : ∑ d ∈ D_set, (1 : ℝ) / (d : ℝ) ≤ 1 + L := by
            have h1 : ∑ d ∈ D_set, (1 : ℝ) / (d : ℝ) ≤ ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
            have h2 := KcOmegaTargetModmV2.PrincipalMuPhiRough.sum_Icc_inv_le U
            rw [Nat.max_eq_right (by omega : 1 ≤ U)] at h2
            have hlogU : Real.log (U : ℝ) ≤ L :=
              Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show U ≤ x by nlinarith only [hU16, h2U2x]))
            linarith only [h1, h2, hlogU]
          have hD_card : (D_set.card : ℝ) ≤ (U : ℝ) := by
            exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
          exact add_le_add (mul_le_mul_of_nonneg_left hsum_inv (by positivity))
            (mul_le_mul_of_nonneg_right hD_card (by positivity))
      _ ≤ (x : ℝ) / (2 * L ^ A_tot) := by
          have h1 : (2 * (x : ℝ) / L ^ (A_tot + 20)) * (1 + L) ≤ (x : ℝ) / (4 * L ^ A_tot) := by
            rw [mul_comm, ← mul_div_assoc, div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (by positivity)]
            have hpow : L ^ (A_tot + 20) = L ^ (20 : ℝ) * L ^ A_tot := by rw [← Real.rpow_add hLpos]; congr 1; ring
            have h8 : 8 * (1 + L) ≤ L ^ (20 : ℝ) := by
              have hL2 : L ^ 2 ≤ L ^ (20 : ℝ) := by
                rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
              nlinarith only [hL2, hL10000]
            rw [hpow]
            calc (1 + L) * (2 * (x : ℝ)) * (4 * L ^ A_tot) = (x : ℝ) * (8 * (1 + L)) * L ^ A_tot := by ring
              _ ≤ (x : ℝ) * L ^ (20 : ℝ) * L ^ A_tot :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8 hxpos.le) (by positivity)
              _ = (x : ℝ) * (L ^ (20 : ℝ) * L ^ A_tot) := by ring
          have h2 : (U : ℝ) * (x : ℝ) ^ (885 / 1000 : ℝ) ≤ (x : ℝ) / (16 * L ^ A_tot) := by
            have hU_le : (U : ℝ) ≤ 2 * (U : ℝ) ^ 2 * L := by
              have hU1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (by omega : 1 ≤ U)
              nlinarith only [hU1, hL1]
            exact (mul_le_mul_of_nonneg_right hU_le (by positivity)).trans hU_small2
          have hnn : 0 ≤ (x : ℝ) / L ^ A_tot := by positivity
          linarith only [h1, h2, hnn,
            show (x : ℝ) / (4 * L ^ A_tot) = ((x : ℝ) / L ^ A_tot) / 4 by ring,
            show (x : ℝ) / (16 * L ^ A_tot) = ((x : ℝ) / L ^ A_tot) / 16 by ring,
            show (x : ℝ) / (2 * L ^ A_tot) = ((x : ℝ) / L ^ A_tot) / 2 by ring]
  have hprinc_bd : ‖Princ - ∑ u ∈ (Finset.Ioc (x + 2) (2 * x + 2)).filter Odd,
        (S0 (2 * u) : ℂ) * F_J x k J z_c u‖ ≤ (x : ℝ) / (2 * L ^ A_tot) := by
    have hS0_bd : ∀ M : ℕ, 2 ≤ M → Even M → M ≤ x * x → S0 M ≤ 36 * L := by
      intro M hM2 hMev hMx2
      obtain ⟨u, rfl⟩ := even_iff_exists_two_mul.mp hMev
      exact S0_two_mul_le_linear_log (by linarith) (by omega) (by omega)
    have hpt1 := principal_T1_eval_shift2 (z := z) (x := x) (U := U) (R₁ := R)
      (E_r := L ^ (-(A_tot + 30))) (S0_max := 36 * L) hz8 hU16 (by nlinarith only [hU16, h2U2x]) hlog_z
      (by positivity) (by positivity) hS0_bd
      (fun M hM2 hMev hMx2 => hRough_bd M hM2 hMev (hMx2.trans (Nat.le_mul_of_pos_right _ (by omega))))
      (F_J x k J z_c) (norm_F_J_le_one hz_c)
    dsimp only at hpt1
    refine hpt1.trans ?_
    set S_P1 := ∑ p ∈ P1 z 2, (1 : ℝ) / (p : ℝ)
    have hT_a : 6 * (U : ℝ) * Real.log ((2 * x : ℕ) : ℝ) * Real.exp (2 * S_P1) ≤ (x : ℝ) / (16 * L ^ A_tot) := by
      have h1 : 6 * (U : ℝ) * Real.log ((2 * x : ℕ) : ℝ) * Real.exp (2 * S_P1) ≤ 12 * (U : ℝ) ^ 2 * L ^ (7 : ℝ) := by
        have hU_le : (U : ℝ) ≤ (U : ℝ) ^ 2 := by
          have hU1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (by omega : 1 ≤ U)
          nlinarith only [hU1]
        have hL7 : L * L ^ (6 : ℝ) = L ^ (7 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hLpos]; norm_num
        have hlog2_nn : 0 ≤ Real.log ((2 * x : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * x))
        calc 6 * (U : ℝ) * Real.log ((2 * x : ℕ) : ℝ) * Real.exp (2 * S_P1)
            ≤ 6 * (U : ℝ) ^ 2 * (2 * L) * L ^ (6 : ℝ) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hU_le (by norm_num)) hL2_le hlog2_nn (by positivity))
                hexp_2SP1 (Real.exp_nonneg _) (by positivity)
          _ = 12 * (U : ℝ) ^ 2 * (L * L ^ (6 : ℝ)) := by ring
          _ = 12 * (U : ℝ) ^ 2 * L ^ (7 : ℝ) := by rw [hL7]
      exact h1.trans hU_small1
    have hT_b : (x : ℝ) * (Real.log ((2 * x : ℕ) : ℝ) * Real.exp (2 * S_P1) * L ^ (-(A_tot + 30)) +
          Real.exp (2 * S_P1) * (1 + 36 * L) * L ^ (-(A_tot + 30)) +
          (36 * L) * Real.exp (3 * S_P1) * (Real.exp (2 * S_P1) * ((2 * S_P1) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)))) ≤
        (x : ℝ) / (4 * L ^ A_tot) := by
      have hinner : Real.log ((2 * x : ℕ) : ℝ) * Real.exp (2 * S_P1) * L ^ (-(A_tot + 30)) +
          Real.exp (2 * S_P1) * (1 + 36 * L) * L ^ (-(A_tot + 30)) +
          (36 * L) * Real.exp (3 * S_P1) * (Real.exp (2 * S_P1) * ((2 * S_P1) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ))) ≤
          1 / (4 * L ^ A_tot) := by
        have hL7 : L * L ^ (6 : ℝ) = L ^ (7 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hLpos]; norm_num
        have hL10 : L * L ^ (9 : ℝ) = L ^ (10 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hLpos]; norm_num
        have hL7_10 : L ^ (7 : ℝ) ≤ L ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        have hb1 : Real.log ((2 * x : ℕ) : ℝ) * Real.exp (2 * S_P1) ≤ 2 * L ^ (10 : ℝ) := by
          calc Real.log ((2 * x : ℕ) : ℝ) * Real.exp (2 * S_P1)
              ≤ (2 * L) * L ^ (6 : ℝ) := mul_le_mul hL2_le hexp_2SP1 (Real.exp_nonneg _) (by positivity)
            _ = 2 * (L * L ^ (6 : ℝ)) := by ring
            _ = 2 * L ^ (7 : ℝ) := by rw [hL7]
            _ ≤ 2 * L ^ (10 : ℝ) := by linarith only [hL7_10]
        have hb2 : Real.exp (2 * S_P1) * (1 + 36 * L) ≤ 37 * L ^ (10 : ℝ) := by
          calc Real.exp (2 * S_P1) * (1 + 36 * L)
              ≤ L ^ (6 : ℝ) * (37 * L) :=
                mul_le_mul hexp_2SP1 (by linarith only [hL1]) (by linarith only [hL1]) (Real.rpow_nonneg hLpos.le _)
            _ = 37 * (L * L ^ (6 : ℝ)) := by ring
            _ = 37 * L ^ (7 : ℝ) := by rw [hL7]
            _ ≤ 37 * L ^ (10 : ℝ) := by linarith only [hL7_10]
        have hb3 : (36 * L) * Real.exp (3 * S_P1) ≤ 36 * L ^ (10 : ℝ) := by
          calc (36 * L) * Real.exp (3 * S_P1)
              ≤ (36 * L) * L ^ (9 : ℝ) := mul_le_mul_of_nonneg_left hexp_3SP1 (by positivity)
            _ = 36 * (L * L ^ (9 : ℝ)) := by ring
            _ = 36 * L ^ (10 : ℝ) := by rw [hL10]
        have htot : Real.log ((2 * x : ℕ) : ℝ) * Real.exp (2 * S_P1) * L ^ (-(A_tot + 30)) +
            Real.exp (2 * S_P1) * (1 + 36 * L) * L ^ (-(A_tot + 30)) +
            (36 * L) * Real.exp (3 * S_P1) * (Real.exp (2 * S_P1) * ((2 * S_P1) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ))) ≤
            75 * L ^ (10 : ℝ) * L ^ (-(A_tot + 30)) := by
          have h1 := mul_le_mul_of_nonneg_right hb1 (Real.rpow_nonneg hLpos.le (-(A_tot + 30)))
          have h2 := mul_le_mul_of_nonneg_right hb2 (Real.rpow_nonneg hLpos.le (-(A_tot + 30)))
          have h3 := mul_le_mul hb3 hEbonf
            (mul_nonneg (Real.exp_nonneg _) (div_nonneg (pow_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)) _) (Nat.cast_nonneg _)))
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _))
          linarith only [h1, h2, h3]
        refine htot.trans ?_
        rw [le_div_iff₀ (by positivity)]
        have hpow : L ^ (10 : ℝ) * L ^ (-(A_tot + 30)) * L ^ A_tot = L ^ (-20 : ℝ) := by
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
        have h300 : 300 * L ^ (-20 : ℝ) ≤ 1 := by
          rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hLpos _)]
          exact (by linarith only [hL10000] : (300 : ℝ) ≤ L).trans ((Real.rpow_one L).symm.le.trans
            (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
        calc 75 * L ^ (10 : ℝ) * L ^ (-(A_tot + 30)) * (4 * L ^ A_tot)
            = 300 * (L ^ (10 : ℝ) * L ^ (-(A_tot + 30)) * L ^ A_tot) := by ring
          _ = 300 * L ^ (-20 : ℝ) := by rw [hpow]
          _ ≤ 1 := h300
      calc (x : ℝ) * _ ≤ (x : ℝ) * (1 / (4 * L ^ A_tot)) := mul_le_mul_of_nonneg_left hinner hxpos.le
        _ = (x : ℝ) / (4 * L ^ A_tot) := by ring
    have hnn : 0 ≤ (x : ℝ) / L ^ A_tot := by positivity
    linarith only [hT_a, hT_b, hnn,
      show (x : ℝ) / (16 * L ^ A_tot) = ((x : ℝ) / L ^ A_tot) / 16 by ring,
      show (x : ℝ) / (4 * L ^ A_tot) = ((x : ℝ) / L ^ A_tot) / 4 by ring,
      show (x : ℝ) / (2 * L ^ A_tot) = ((x : ℝ) / L ^ A_tot) / 2 by ring]
  rw [hvT1_eq]
  have htri : (∑ d ∈ D_set, (μ d : ℂ) *
        ∑ c ∈ (Finset.Ioc (x / d) (2 * x / d)).filter (fun c => isRoughZ z c),
          (Real.log (c : ℝ) : ℂ) * F_J x k J z_c (d * c + 2)) -
      ∑ u ∈ (Finset.Ioc (x + 2) (2 * x + 2)).filter Odd,
        (S0 (2 * u) : ℂ) * F_J x k J z_c u =
      ((∑ d ∈ D_set, (μ d : ℂ) *
        ∑ c ∈ (Finset.Ioc (x / d) (2 * x / d)).filter (fun c => isRoughZ z c),
          (Real.log (c : ℝ) : ℂ) * F_J x k J z_c (d * c + 2)) - Princ) +
      (Princ - ∑ u ∈ (Finset.Ioc (x + 2) (2 * x + 2)).filter Odd,
        (S0 (2 * u) : ℂ) * F_J x k J z_c u) := by ring
  rw [htri]
  exact (norm_add_le _ _).trans ((add_le_add hdiff_cd hprinc_bd).trans_eq (by ring))

/-- Quantitative GRH upper bound for Vaughan Type I bilinear sum `vaughanT2` at shift +2. -/
theorem typeI_T2_shift2_bound (k : ℕ) (hk : 1 ≤ k) {A_tot : ℝ} (hA : 10 ≤ A_tot) :
    ∃ x0 : ℕ, 16 ≤ x0 ∧ ∀ x ≥ x0, ∀ z_c : ℂ, ‖z_c‖ ≤ 1 →
      ∀ J ∈ (Finset.range (GoldbachTypeI.q6j x)).powersetCard (3 * k),
        ‖vaughanT2 x (fun n => F_J x k J z_c (n + 2))‖ ≤
          (x : ℝ) / (Real.log (x : ℝ)) ^ A_tot := by
  have _ := hk
  obtain ⟨x_r, hxr100, hParams⟩ := exists_shift2_params_threshold hA
  obtain ⟨x_c, hxc100, hCD⟩ := exists_shift2_char_decomp_threshold k hA
  refine ⟨max x_r x_c, by omega, fun x hx z_c hz_c J hJ => ?_⟩
  have hP := hParams x ((le_max_left _ _).trans hx)
  dsimp only at hP
  rcases hP with ⟨hL10000, hz8, hU16, h2U2x, hlog_z, _, hexp_2SP1, _, _,
    hinv_z, hRough_bd, hU_small1, hU_small2⟩
  have hC := hCD x ((le_max_right _ _).trans hx) z_c hz_c J hJ
  have hx100 : 100 ≤ x := (le_trans hxr100 (le_max_left _ _)).trans hx
  have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
  set L : ℝ := Real.log (x : ℝ)
  set z : ℕ := GoldbachTypeI.q1n x
  set U : ℕ := GoldbachVaughan.q6k (1 / 2 : ℝ) x
  set R : ℕ := R_shift2 A_tot x
  set S1 := (P1 z 2).powerset.filter (fun s => s.card ≤ 2 * R)
  set D_set := (Finset.Icc 1 U).filter (fun d => isRoughZ z d)
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hvT2_eq : vaughanT2 x (fun n => F_J x k J z_c (n + 2)) =
      ∑ d ∈ D_set, ∑ r ∈ D_set,
        (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
          ∑ c ∈ (Finset.Ioc (x / (d * r)) (2 * x / (d * r))).filter (fun c => isRoughZ z c),
            F_J x k J z_c ((d * r) * c + 2) := by
    unfold vaughanT2
    dsimp only [D_set]
    rw [Finset.sum_filter (s := Finset.Icc 1 U)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [q07_two_eq_indicator (by omega) hd1]
    by_cases hdr : isRoughZ z d
    · rw [ite_eq_left hdr, ite_eq_left hdr, Finset.sum_filter (s := Finset.Icc 1 U)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      rw [q07_two_eq_indicator (by omega) hr1]
      by_cases hrr : isRoughZ z r
      · rw [ite_eq_left hrr, ite_eq_left hrr, mul_one, mul_one,
          Finset.sum_filter (s := Finset.Ioc (x / (d * r)) (2 * x / (d * r)))]
        congr 1
        refine Finset.sum_congr rfl fun c hc => ?_
        have hc1 : 1 ≤ c := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hc).1)
        rw [q07_two_eq_indicator (by omega) hc1]
        split_ifs
        · simp only [Complex.ofReal_one, one_mul]
        · simp only [Complex.ofReal_zero, zero_mul]
      · rw [ite_eq_right hrr, ite_eq_right hrr, mul_zero, Complex.ofReal_zero, zero_mul]
    · rw [ite_eq_right hdr, ite_eq_right hdr]
      exact Finset.sum_eq_zero fun r _ => by simp only [mul_zero, zero_mul, Complex.ofReal_zero]
  let Princ : ℂ := ∑ d ∈ D_set, ∑ r ∈ D_set,
      (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
        ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((d * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
          ∑ u ∈ (Finset.Ioc ((d * r) * (x / (d * r)) + 2) ((d * r) * (2 * x / (d * r)) + 2)).filter
            (fun u => Odd u ∧ u.Coprime ((d * r) * ∏ p ∈ s, p)), F_J x k J z_c u
  have hdiff_cd : ‖(∑ d ∈ D_set, ∑ r ∈ D_set,
        (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
          ∑ c ∈ (Finset.Ioc (x / (d * r)) (2 * x / (d * r))).filter (fun c => isRoughZ z c),
            F_J x k J z_c ((d * r) * c + 2)) - Princ‖ ≤
      (x : ℝ) / (2 * L ^ A_tot) := by
    dsimp only [Princ]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hper_dr : ∀ d ∈ D_set, ∀ r ∈ D_set,
        ‖(((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
            ∑ c ∈ (Finset.Ioc (x / (d * r)) (2 * x / (d * r))).filter (fun c => isRoughZ z c),
              F_J x k J z_c ((d * r) * c + 2) -
          (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
            ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / ((((d * r) * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
              ∑ u ∈ (Finset.Ioc ((d * r) * (x / (d * r)) + 2) ((d * r) * (2 * x / (d * r)) + 2)).filter
                (fun u => Odd u ∧ u.Coprime ((d * r) * ∏ p ∈ s, p)), F_J x k J z_c u‖ ≤
          L * ((2 * (x : ℝ) / ((d : ℝ) * (r : ℝ))) / L ^ (A_tot + 20) + (x : ℝ) ^ (885 / 1000 : ℝ)) := by
      intro d hd r hr
      rcases Finset.mem_filter.mp hd with ⟨hdI, hd_r⟩
      rcases Finset.mem_filter.mp hr with ⟨hrI, hr_r⟩
      rcases Finset.mem_Icc.mp hdI with ⟨hd1, hdU⟩
      rcases Finset.mem_Icc.mp hrI with ⟨hr1, hrU⟩
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hcoeff : |(μ d : ℝ) * ArithmeticFunction.vonMangoldt r| ≤ L := by
        rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have hmu1 : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        have hLr : ArithmeticFunction.vonMangoldt r ≤ L :=
          ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr hr1) (by exact_mod_cast (hrU.trans (by nlinarith only [hU16, h2U2x]))))
        exact (mul_le_mul hmu1 hLr ArithmeticFunction.vonMangoldt_nonneg zero_le_one).trans_eq (one_mul L)
      refine mul_le_mul hcoeff ?_ (norm_nonneg _) hLpos.le
      have hq1 : 1 ≤ d * r := Nat.mul_pos hd1 hr1
      have hqU : d * r ≤ 2 * U * U := (Nat.mul_le_mul hdU hrU).trans (by nlinarith only [hU16])
      have hq_r : isRoughZ z (d * r) := by
        refine ⟨hq1, fun p hp => ?_⟩
        rw [Nat.primeFactors_mul (by omega) (by omega)] at hp
        rcases Finset.mem_union.mp hp with hp1 | hp2
        · exact hd_r.2 p hp1
        · exact hr_r.2 p hp2
      have hN12 : x / (d * r) ≤ 2 * x / (d * r) := Nat.div_le_div_right (by omega)
      have hqN2 : (d * r) * (2 * x / (d * r)) ≤ 2 * x := Nat.mul_div_le (2 * x) (d * r)
      have hcd := hC (d * r) (x / (d * r)) (2 * x / (d * r)) hq1 hqU hq_r hN12 hqN2
        (fun _ => 1) (fun _ _ => ⟨zero_le_one, by linarith only [hL1]⟩) (fun _ _ _ _ _ => le_rfl)
      simp only [Complex.ofReal_one, one_mul] at hcd
      refine hcd.trans (add_le_add (div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hLpos _).le) le_rfl)
      have hle : ((2 * x / (d * r) - x / (d * r) : ℕ) : ℝ) ≤ ((2 * x / (d * r) : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      have hdiv : ((2 * x / (d * r) : ℕ) : ℝ) ≤ 2 * (x : ℝ) / ((d : ℝ) * (r : ℝ)) := by
        rw [le_div_iff₀ (by positivity), ← Nat.cast_mul]
        have hm : (2 * x / (d * r)) * (d * r) ≤ 2 * x := by rw [mul_comm]; exact Nat.mul_div_le (2 * x) (d * r)
        exact_mod_cast hm
      exact hle.trans hdiv
    have hsum_inv : ∑ d ∈ D_set, (1 : ℝ) / (d : ℝ) ≤ 1 + L := by
      have h1 : ∑ d ∈ D_set, (1 : ℝ) / (d : ℝ) ≤ ∑ d ∈ Finset.Icc 1 U, (1 : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      have h2 := KcOmegaTargetModmV2.PrincipalMuPhiRough.sum_Icc_inv_le U
      rw [Nat.max_eq_right (by omega : 1 ≤ U)] at h2
      have hlogU : Real.log (U : ℝ) ≤ L :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show U ≤ x by nlinarith only [hU16, h2U2x]))
      linarith only [h1, h2, hlogU]
    have hD_card : (D_set.card : ℝ) ≤ (U : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    calc ∑ d ∈ D_set, ‖_‖
        ≤ ∑ d ∈ D_set, ∑ r ∈ D_set, L * ((2 * (x : ℝ) / ((d : ℝ) * (r : ℝ))) / L ^ (A_tot + 20) + (x : ℝ) ^ (885 / 1000 : ℝ)) :=
          Finset.sum_le_sum fun d hd => by
            rw [← Finset.sum_sub_distrib]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => hper_dr d hd r hr)
      _ = L * (2 * (x : ℝ) / L ^ (A_tot + 20)) * ((∑ d ∈ D_set, (1 : ℝ) / (d : ℝ)) * (∑ r ∈ D_set, (1 : ℝ) / (r : ℝ))) +
          (D_set.card : ℝ) * (D_set.card : ℝ) * L * (x : ℝ) ^ (885 / 1000 : ℝ) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have h1 : ∑ d ∈ D_set, ∑ r ∈ D_set, L * ((2 * (x : ℝ) / ((d : ℝ) * (r : ℝ))) / L ^ (A_tot + 20)) =
              L * (2 * (x : ℝ) / L ^ (A_tot + 20)) * ((∑ d ∈ D_set, (1 : ℝ) / (d : ℝ)) * (∑ r ∈ D_set, (1 : ℝ) / (r : ℝ))) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
          rw [h1]; ring
      _ ≤ L * (2 * (x : ℝ) / L ^ (A_tot + 20)) * ((1 + L) * (1 + L)) + (U : ℝ) ^ 2 * L * (x : ℝ) ^ (885 / 1000 : ℝ) := by
          have hsq1 : (∑ d ∈ D_set, (1 : ℝ) / (d : ℝ)) * (∑ r ∈ D_set, (1 : ℝ) / (r : ℝ)) ≤ (1 + L) * (1 + L) :=
            mul_le_mul hsum_inv hsum_inv (Finset.sum_nonneg fun _ _ => by positivity) (by linarith only [hL1])
          have hsq2 : (D_set.card : ℝ) * (D_set.card : ℝ) ≤ (U : ℝ) ^ 2 := by
            rw [sq]; exact mul_le_mul hD_card hD_card (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          exact add_le_add (mul_le_mul_of_nonneg_left hsq1 (by positivity))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq2 hLpos.le) (by positivity))
      _ ≤ (x : ℝ) / (2 * L ^ A_tot) := by
          have h1 : L * (2 * (x : ℝ) / L ^ (A_tot + 20)) * ((1 + L) * (1 + L)) ≤ (x : ℝ) / (4 * L ^ A_tot) := by
            have h8 : 8 * (L * ((1 + L) * (1 + L))) ≤ L ^ (20 : ℝ) := by
              have hL4 : L ^ 4 ≤ L ^ (20 : ℝ) := by
                rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
              have hL1p : 1 + L ≤ 2 * L := by linarith only [hL1]
              have hsq : (1 + L) * (1 + L) ≤ 4 * L ^ 2 := by nlinarith only [hL1p, hLpos]
              have hcube : 8 * (L * ((1 + L) * (1 + L))) ≤ 32 * L ^ 3 := by nlinarith only [hsq, hLpos]
              have h32 : 32 * L ^ 3 ≤ L ^ 4 := by
                have hL3 : 0 ≤ L ^ 3 := pow_nonneg hLpos.le 3
                nlinarith only [hL10000, hL3]
              linarith only [hcube, h32, hL4]
            have hpow : L ^ (A_tot + 20) = L ^ (20 : ℝ) * L ^ A_tot := by rw [← Real.rpow_add hLpos]; congr 1; ring
            rw [show L * (2 * (x : ℝ) / L ^ (A_tot + 20)) * ((1 + L) * (1 + L)) =
              (x : ℝ) * (2 * (L * ((1 + L) * (1 + L)))) / L ^ (A_tot + 20) by ring,
              div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (by positivity), hpow]
            calc (x : ℝ) * (2 * (L * ((1 + L) * (1 + L)))) * (4 * L ^ A_tot)
                = (x : ℝ) * (8 * (L * ((1 + L) * (1 + L)))) * L ^ A_tot := by ring
              _ ≤ (x : ℝ) * L ^ (20 : ℝ) * L ^ A_tot :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8 hxpos.le) (by positivity)
              _ = (x : ℝ) * (L ^ (20 : ℝ) * L ^ A_tot) := by ring
          have h2 : (U : ℝ) ^ 2 * L * (x : ℝ) ^ (885 / 1000 : ℝ) ≤ (x : ℝ) / (16 * L ^ A_tot) := by
            have hnnU : 0 ≤ (U : ℝ) ^ 2 * L * (x : ℝ) ^ (885 / 1000 : ℝ) := by positivity
            exact (by linarith only [hnnU] : (U : ℝ) ^ 2 * L * (x : ℝ) ^ (885 / 1000 : ℝ) ≤
              2 * (U : ℝ) ^ 2 * L * (x : ℝ) ^ (885 / 1000 : ℝ)).trans hU_small2
          have hnn : 0 ≤ (x : ℝ) / L ^ A_tot := by positivity
          linarith only [h1, h2, hnn,
            show (x : ℝ) / (4 * L ^ A_tot) = ((x : ℝ) / L ^ A_tot) / 4 by ring,
            show (x : ℝ) / (16 * L ^ A_tot) = ((x : ℝ) / L ^ A_tot) / 16 by ring,
            show (x : ℝ) / (2 * L ^ A_tot) = ((x : ℝ) / L ^ A_tot) / 2 by ring]
  have hprinc_bd : ‖Princ‖ ≤ (x : ℝ) / (2 * L ^ A_tot) := by
    have hpt2 := principal_T2_eval_shift2 (z := z) (x := x) (U := U) (R₁ := R)
      (E_r := L ^ (-(A_tot + 30))) hz8 hU16 h2U2x hlog_z
      (fun M hM2 hMev hMx3 => (hRough_bd M hM2 hMev hMx3).1)
      (F_J x k J z_c) (norm_F_J_le_one hz_c)
    dsimp only at hpt2
    refine hpt2.trans ?_
    set S_P1 := ∑ p ∈ P1 z 2, (1 : ℝ) / (p : ℝ)
    have hT_a : 6 * (U : ℝ) ^ 2 * L * Real.exp (2 * S_P1) ≤ (x : ℝ) / (16 * L ^ A_tot) := by
      have hL7 : L * L ^ (6 : ℝ) = L ^ (7 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hLpos]; norm_num
      have h1 : 6 * (U : ℝ) ^ 2 * L * Real.exp (2 * S_P1) ≤ 12 * (U : ℝ) ^ 2 * L ^ (7 : ℝ) := by
        calc _ ≤ 6 * (U : ℝ) ^ 2 * L * L ^ (6 : ℝ) := mul_le_mul_of_nonneg_left hexp_2SP1 (by positivity)
          _ = 6 * (U : ℝ) ^ 2 * L ^ (7 : ℝ) := by rw [mul_assoc (6 * (U : ℝ) ^ 2), hL7]
          _ ≤ 12 * (U : ℝ) ^ 2 * L ^ (7 : ℝ) := by
              have hnn : 0 ≤ (U : ℝ) ^ 2 * L ^ (7 : ℝ) := by positivity
              linarith only [hnn]
      exact h1.trans hU_small1
    have hT_b : (x : ℝ) * Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (U : ℝ))) *
          (L ^ (-(A_tot + 30)) + 3 * (1 + Real.log (U : ℝ)) / (z : ℝ)) ≤ (x : ℝ) / (4 * L ^ A_tot) := by
      have hlogU : 1 + Real.log (U : ℝ) ≤ 2 * L := by
        have h1 : Real.log (U : ℝ) ≤ L :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show U ≤ x by nlinarith only [hU16, h2U2x]))
        linarith only [h1, hL1]
      have hlogU_nn : 0 ≤ 1 + Real.log (U : ℝ) := by
        have h1 := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U) : (1 : ℝ) ≤ (U : ℝ))
        linarith only [h1]
      have hfac1 : Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (U : ℝ))) ≤ 6 * L ^ (8 : ℝ) := by
        have h1 : Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (U : ℝ))) ≤ L ^ (6 : ℝ) * (6 * L ^ 2) :=
          mul_le_mul hexp_2SP1 (by nlinarith only [hlogU, hLpos]) (mul_nonneg (mul_nonneg (by norm_num) hLpos.le) hlogU_nn) (Real.rpow_nonneg hLpos.le _)
        have h2 : L ^ (6 : ℝ) * L ^ 2 = L ^ (8 : ℝ) := by
          rw [← Real.rpow_natCast L 2, ← Real.rpow_add hLpos]; norm_num
        exact h1.trans_eq (by rw [show L ^ (6 : ℝ) * (6 * L ^ 2) = 6 * (L ^ (6 : ℝ) * L ^ 2) by ring, h2])
      have hfac2 : L ^ (-(A_tot + 30)) + 3 * (1 + Real.log (U : ℝ)) / (z : ℝ) ≤ 7 * L * L ^ (-(A_tot + 30)) := by
        have h1 : 3 * (1 + Real.log (U : ℝ)) / (z : ℝ) ≤ 6 * L * L ^ (-(A_tot + 30)) := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul (by linarith only [hlogU]) hinv_z (by positivity) (by positivity)
        have h2 : L ^ (-(A_tot + 30)) ≤ L * L ^ (-(A_tot + 30)) := le_mul_of_one_le_left (Real.rpow_nonneg hLpos.le _) hL1
        linarith only [h1, h2]
      have hprod : Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (U : ℝ))) *
          (L ^ (-(A_tot + 30)) + 3 * (1 + Real.log (U : ℝ)) / (z : ℝ)) ≤ 1 / (4 * L ^ A_tot) := by
        have h1 : Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (U : ℝ))) *
            (L ^ (-(A_tot + 30)) + 3 * (1 + Real.log (U : ℝ)) / (z : ℝ)) ≤
            (6 * L ^ (8 : ℝ)) * (7 * L * L ^ (-(A_tot + 30))) :=
          mul_le_mul hfac1 hfac2 (add_nonneg (Real.rpow_nonneg hLpos.le _) (div_nonneg (mul_nonneg (by norm_num) hlogU_nn) (Nat.cast_nonneg _)))
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hLpos.le _))
        refine h1.trans ?_
        rw [le_div_iff₀ (by positivity)]
        have hpow : L ^ (8 : ℝ) * L * L ^ (-(A_tot + 30)) * L ^ A_tot = L ^ (-21 : ℝ) := by
          conv_lhs => arg 1; arg 1; arg 2; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
        have h168 : 168 * L ^ (-21 : ℝ) ≤ 1 := by
          rw [Real.rpow_neg hLpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hLpos _)]
          exact (by linarith only [hL10000] : (168 : ℝ) ≤ L).trans ((Real.rpow_one L).symm.le.trans
            (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)))
        calc (6 * L ^ (8 : ℝ)) * (7 * L * L ^ (-(A_tot + 30))) * (4 * L ^ A_tot)
            = 168 * (L ^ (8 : ℝ) * L * L ^ (-(A_tot + 30)) * L ^ A_tot) := by ring
          _ = 168 * L ^ (-21 : ℝ) := by rw [hpow]
          _ ≤ 1 := h168
      calc (x : ℝ) * Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (U : ℝ))) *
            (L ^ (-(A_tot + 30)) + 3 * (1 + Real.log (U : ℝ)) / (z : ℝ))
          = (x : ℝ) * (Real.exp (2 * S_P1) * (3 * L * (1 + Real.log (U : ℝ))) *
            (L ^ (-(A_tot + 30)) + 3 * (1 + Real.log (U : ℝ)) / (z : ℝ))) := by ring
        _ ≤ (x : ℝ) * (1 / (4 * L ^ A_tot)) := mul_le_mul_of_nonneg_left hprod hxpos.le
        _ = (x : ℝ) / (4 * L ^ A_tot) := by ring
    have hnn : 0 ≤ (x : ℝ) / L ^ A_tot := by positivity
    linarith only [hT_a, hT_b, hnn,
      show (x : ℝ) / (16 * L ^ A_tot) = ((x : ℝ) / L ^ A_tot) / 16 by ring,
      show (x : ℝ) / (4 * L ^ A_tot) = ((x : ℝ) / L ^ A_tot) / 4 by ring,
      show (x : ℝ) / (2 * L ^ A_tot) = ((x : ℝ) / L ^ A_tot) / 2 by ring]
  rw [hvT2_eq]
  have htri : (∑ d ∈ D_set, ∑ r ∈ D_set, (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
        ∑ c ∈ (Finset.Ioc (x / (d * r)) (2 * x / (d * r))).filter (fun c => isRoughZ z c),
          F_J x k J z_c ((d * r) * c + 2)) =
      ((∑ d ∈ D_set, ∑ r ∈ D_set, (((μ d : ℝ) * ArithmeticFunction.vonMangoldt r : ℝ) : ℂ) *
        ∑ c ∈ (Finset.Ioc (x / (d * r)) (2 * x / (d * r))).filter (fun c => isRoughZ z c),
          F_J x k J z_c ((d * r) * c + 2)) - Princ) + Princ := by ring
  rw [htri]
  exact (norm_add_le _ _).trans ((add_le_add hdiff_cd hprinc_bd).trans_eq (by ring))

end

end KcOmegaShift2SatheLimit
