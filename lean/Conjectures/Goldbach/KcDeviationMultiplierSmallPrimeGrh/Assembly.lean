import Mathlib
import Conjectures.Goldbach.CentralSieveUpper
import Conjectures.Goldbach.KcDeviationMultiplierSmallPrimeGrh.SieveBounds
import Conjectures.Goldbach.KcDeviationMultiplierSmallPrimeGrh.ArithmeticSums
import Conjectures.Goldbach.KcDeviationMultiplierSmallPrimeGrh.Moments
import Conjectures.Goldbach.KcDeviationMultiplierSmallPrimeGrh.ShortIntervalAndGoldbach

-- Final assembly of Proposition 3AH(i) via Paley-Zygmund / Cauchy-Schwarz
-- and asymptotic parameter thresholds.
-- Adapted from Karalis and Cleveland, Zenodo record 24943007 (CC BY 4.0),
-- Appendix S Part 2 (Proof of Proposition 3AH).

namespace KcMultSmallPrime

open Finset Filter OAI.Problem337
open scoped BigOperators

noncomputable section

private def CmaxConst : ℕ := 2 ^ (4 * 6 + 1)
private def KdyadConst : ℕ := Nat.ceil (1 / eps0Const)

-- Elementary convexity bound: (x + y)^4 <= 8 * (x^4 + y^4) for x, y >= 0.
lemma add_pow_four_le {x y : ℝ} (_hx : 0 ≤ x) (_hy : 0 ≤ y) :
    (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have h1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  have h2 : (x + y) ^ 4 ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 := by
    have hsq : (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 := by ring
    rw [hsq]
    exact pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h3 : (x ^ 2 + y ^ 2) ^ 2 ≤ 2 * (x ^ 4 + y ^ 4) := by
    nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
  nlinarith

-- Helper: t^beta eventually beats A * (log t)^p and A * (log t)^K.
lemma eventually_mul_log_pow_le_rpow (A : ℝ) (p : ℕ) (β : ℝ) (hβ : 0 < β) :
    ∀ᶠ t : ℝ in atTop, A * (Real.log t) ^ p ≤ t ^ β := by
  have hlo : (fun t : ℝ => (Real.log t) ^ (p : ℝ)) =o[atTop] (fun t : ℝ => t ^ β) :=
    isLittleO_log_rpow_rpow_atTop (p : ℝ) hβ
  have hlt : ∀ᶠ t : ℝ in atTop, ‖(Real.log t) ^ (p : ℝ)‖ ≤ (1 / (|A| + 1)) * ‖t ^ β‖ :=
    hlo.bound (by positivity)
  filter_upwards [hlt, eventually_gt_atTop (1 : ℝ)] with t ht ht1
  rw [Real.rpow_natCast] at ht
  have hlog_nn : 0 ≤ (Real.log t) ^ p := pow_nonneg (Real.log_nonneg ht1.le) p
  have hrpow_pos : 0 < t ^ β := Real.rpow_pos_of_pos (by linarith) β
  rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_pos.le] at ht
  have hA_le : A ≤ |A| + 1 := by linarith [le_abs_self A]
  have h1 : A * (Real.log t) ^ p ≤ (|A| + 1) * (Real.log t) ^ p :=
    mul_le_mul_of_nonneg_right hA_le hlog_nn
  have h2 : (|A| + 1) * (Real.log t) ^ p ≤ (|A| + 1) * ((1 / (|A| + 1)) * t ^ β) :=
    mul_le_mul_of_nonneg_left ht (by positivity)
  have h3 : (|A| + 1) * ((1 / (|A| + 1)) * t ^ β) = t ^ β := by
    field_simp [(show |A| + 1 ≠ 0 by positivity)]
  linarith

lemma eventually_mul_log_rpow_le_rpow (A K β : ℝ) (hβ : 0 < β) :
    ∀ᶠ t : ℝ in atTop, A * (Real.log t) ^ K ≤ t ^ β := by
  let p : ℕ := Nat.ceil (max K 0)
  have hp : K ≤ (p : ℝ) := (le_max_left K 0).trans (Nat.le_ceil _)
  filter_upwards [eventually_mul_log_pow_le_rpow (max A 0) p β hβ,
    eventually_ge_atTop (Real.exp 1)] with t ht ht_exp
  have hlog_ge1 : 1 ≤ Real.log t := by
    have := Real.log_le_log (Real.exp_pos 1) ht_exp
    rwa [Real.log_exp] at this
  have hrpow_le : (Real.log t) ^ K ≤ (Real.log t) ^ p := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 hp
  have h1 : A * (Real.log t) ^ K ≤ max A 0 * (Real.log t) ^ K :=
    mul_le_mul_of_nonneg_right (le_max_left A 0) (Real.rpow_nonneg (by linarith) K)
  have h2 : max A 0 * (Real.log t) ^ K ≤ max A 0 * (Real.log t) ^ p :=
    mul_le_mul_of_nonneg_left hrpow_le (le_max_right A 0)
  linarith

-- Step 1 helper: short-interval prime bounds in [X/a, (X+H)/a].
private lemma assembly_Q_bounds (hPi : SchoenfeldPiHyp) (a : ℕ) (ha1 : 1 ≤ a) (X H : ℝ)
    (hX16 : 16 ≤ X) (hH_pos : 0 < H) (hH_hi : H ≤ X)
    (hXa_ge2657 : 2657 ≤ X / (a : ℝ))
    (hXa_ge_sqrt : X ^ (1 / 2 : ℝ) ≤ X / (a : ℝ))
    (hHa_rpow : (2 * X / (a : ℝ)) ^ (21 / 40 : ℝ) ≤ H / (a : ℝ))
    (h8L2 : 8 * (Real.log X) ^ 2 ≤ X ^ (1 / 80 : ℝ)) :
    let L := Real.log X
    H / (4 * (a : ℝ) * L) ≤
      (((Finset.Icc (Nat.ceil (X / (a : ℝ))) (Nat.floor ((X + H) / (a : ℝ)))).filter Nat.Prime).card : ℝ) ∧
    (((Finset.Icc (Nat.ceil (X / (a : ℝ))) (Nat.floor ((X + H) / (a : ℝ)))).filter Nat.Prime).card : ℝ) ≤
      3 * H / ((a : ℝ) * L) := by
  classical
  intro L
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hx1_le_x2 : X / (a : ℝ) ≤ (X + H) / (a : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) haR.le
  have hdiff : (X + H) / (a : ℝ) - X / (a : ℝ) = H / (a : ℝ) := by ring
  have hlog_hi : Real.log ((X + H) / (a : ℝ)) ≤ 2 * L := by
    have h1 : (X + H) / (a : ℝ) ≤ X ^ 2 := by
      have ha1' : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
      have hdiv : (X + H) / (a : ℝ) ≤ X + H := div_le_self (by linarith) ha1'
      have h2X : 2 * X ≤ X ^ 2 := by nlinarith only [hX16]
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    simpa [L] using h2
  have hlog_lo : L / 2 ≤ Real.log (X / (a : ℝ)) := by
    have h1 := Real.log_le_log (by positivity) hXa_ge_sqrt
    rw [Real.log_rpow (by linarith)] at h1
    linarith
  have herr : Real.sqrt ((X + H) / (a : ℝ)) * Real.log ((X + H) / (a : ℝ)) ≤
      ((X + H) / (a : ℝ) - X / (a : ℝ)) / (4 * L) := by
    rw [hdiff]
    have hx2_le : (X + H) / (a : ℝ) ≤ 2 * X / (a : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) haR.le
    have hsqrt_le : Real.sqrt ((X + H) / (a : ℝ)) ≤ (2 * X / (a : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt hx2_le
    have h2Xa_ge : X ^ (1 / 2 : ℝ) ≤ 2 * X / (a : ℝ) := by
      have : X / (a : ℝ) ≤ 2 * X / (a : ℝ) := div_le_div_of_nonneg_right (by linarith) haR.le
      linarith
    have h40 : X ^ (1 / 80 : ℝ) ≤ (2 * X / (a : ℝ)) ^ (1 / 40 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) h2Xa_ge (by norm_num : (0 : ℝ) ≤ 1 / 40)
      rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ X)] at h1
      have hexp : (1 / 2 : ℝ) * (1 / 40 : ℝ) = 1 / 80 := by norm_num
      rwa [hexp] at h1
    rw [le_div_iff₀ (by positivity)]
    have h1 : Real.sqrt ((X + H) / (a : ℝ)) * Real.log ((X + H) / (a : ℝ)) * (4 * L) ≤
        (2 * X / (a : ℝ)) ^ (1 / 2 : ℝ) * (8 * L ^ 2) := by
      have hm := mul_le_mul hsqrt_le hlog_hi (Real.log_nonneg (by linarith)) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm (show 0 ≤ 4 * L by positivity)
      linarith [show (2 * X / (a : ℝ)) ^ (1 / 2 : ℝ) * (2 * L) * (4 * L) =
        (2 * X / (a : ℝ)) ^ (1 / 2 : ℝ) * (8 * L ^ 2) by ring]
    have h2 : (2 * X / (a : ℝ)) ^ (1 / 2 : ℝ) * (8 * L ^ 2) ≤
        (2 * X / (a : ℝ)) ^ (1 / 2 : ℝ) * (2 * X / (a : ℝ)) ^ (1 / 40 : ℝ) :=
      mul_le_mul_of_nonneg_left (h8L2.trans h40) (by positivity)
    have h3 : (2 * X / (a : ℝ)) ^ (1 / 2 : ℝ) * (2 * X / (a : ℝ)) ^ (1 / 40 : ℝ) =
        (2 * X / (a : ℝ)) ^ (21 / 40 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]
      congr 1; norm_num
    linarith
  have hsi := short_interval_primes_bounds hPi (X / (a : ℝ)) ((X + H) / (a : ℝ)) L
    hXa_ge2657 hx1_le_x2 hL_pos hlog_hi hlog_lo herr
  rw [hdiff] at hsi
  have h1 : (H / (a : ℝ)) / (4 * L) = H / (4 * (a : ℝ) * L) := by ring
  have h2 : 3 * (H / (a : ℝ)) / L = 3 * H / ((a : ℝ) * L) := by ring
  rw [h1, h2] at hsi
  exact hsi

-- Step 2 helper: Goldbach exception count bound |Ebad| <= eps0Const * h / a.
private lemma assembly_Ebad (Cprog D : ℝ) (hCprog_pos : 0 < Cprog)
    (hExc : ∀ (ε0 : ℝ), 0 < ε0 → ε0 < 1 →
      let Kdyad : ℕ := Nat.ceil (1 / ε0)
      ∀ (a : ℕ) (h : ℝ), 1 ≤ a → 3 ≤ h →
        3 * (2 : ℝ) ^ Kdyad ≤ h →
        8 * (Real.log h) ^ 2 ≤ ε0 * h →
        (((Finset.Icc 1 (Nat.floor (h / (a : ℝ)))).filter (fun d : ℕ =>
          Even d ∧ ε0 * h / (a : ℝ) ≤ (d : ℝ) ∧
          (rOdd (a * d) : ℝ) < ε0 * h / (4 * (Real.log h) ^ 2))).card : ℝ) ≤
        4 * (Kdyad : ℝ) * Cprog *
          Real.sqrt ((Nat.floor (h / (a : ℝ)) + 1 : ℕ) : ℝ) * (Real.log (3 * h)) ^ 3)
    (a : ℕ) (ha1 : 1 ≤ a) (L h : ℝ) (hh : 3 ≤ h)
    (hL_pos : 0 < L) (hlogL_ge1 : 1 ≤ Real.log L)
    (hlogh_pos : 0 < Real.log h) (hlogh_le : Real.log h ≤ D * Real.log L)
    (hha_ge_L : L ≤ h / (a : ℝ)) (hha_ge16 : 16 ≤ h / (a : ℝ))
    (h3powL : 3 * (2 : ℝ) ^ KdyadConst ≤ L)
    (hLog2_eps : 8 * (D * Real.log L) ^ 2 ≤ eps0Const * L)
    (hExc_asy : 8 * (KdyadConst : ℝ) * Cprog * ((D + 2) * Real.log L) ^ 3 ≤ eps0Const * L ^ (1 / 2 : ℝ)) :
    (((Finset.Icc 1 (Nat.floor (h / (a : ℝ)))).filter (fun d : ℕ =>
      Even d ∧ eps0Const * h / (a : ℝ) ≤ (d : ℝ) ∧
      (rOdd (a * d) : ℝ) < eps0Const * h / (4 * (Real.log h) ^ 2))).card : ℝ) ≤
      eps0Const * h / (a : ℝ) := by
  classical
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hh_ge_L : L ≤ h := by
    have : h / (a : ℝ) ≤ h := div_le_self (by linarith) (by exact_mod_cast ha1)
    linarith
  have h3pow_h : 3 * (2 : ℝ) ^ KdyadConst ≤ h := h3powL.trans hh_ge_L
  have hlog2_h : 8 * (Real.log h) ^ 2 ≤ eps0Const * h := by
    have h1 : 8 * (Real.log h) ^ 2 ≤ 8 * (D * Real.log L) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogh_pos.le hlogh_le 2) (by norm_num)
    have h2 : eps0Const * L ≤ eps0Const * h := mul_le_mul_of_nonneg_left hh_ge_L eps0Const_pos.le
    linarith
  have hexc := hExc eps0Const eps0Const_pos eps0Const_lt_one a h ha1 hh h3pow_h hlog2_h
  have hsqrt_m : Real.sqrt ((Nat.floor (h / (a : ℝ)) + 1 : ℕ) : ℝ) ≤ 2 * (h / (a : ℝ)) ^ (1 / 2 : ℝ) := by
    have h1 : ((Nat.floor (h / (a : ℝ)) + 1 : ℕ) : ℝ) ≤ 4 * (h / (a : ℝ)) := by
      have hfl : (Nat.floor (h / (a : ℝ)) : ℝ) ≤ h / (a : ℝ) := Nat.floor_le (by positivity)
      push_cast; linarith
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num] at h2
    rwa [Real.sqrt_eq_rpow (h / (a : ℝ))] at h2
  have hlog3h : Real.log (3 * h) ≤ (D + 2) * Real.log L := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have hlog3 : Real.log 3 ≤ 2 := by
      have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith only [h1]
    linarith only [hlog3, hlogh_le, hlogL_ge1,
      show (D + 2) * Real.log L = D * Real.log L + 2 * Real.log L by ring]
  have hlog3h_nn : 0 ≤ Real.log (3 * h) := Real.log_nonneg (by linarith)
  have hlog3_pow : (Real.log (3 * h)) ^ 3 ≤ ((D + 2) * Real.log L) ^ 3 :=
    pow_le_pow_left₀ hlog3h_nn hlog3h 3
  have hha_half : L ^ (1 / 2 : ℝ) ≤ (h / (a : ℝ)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hL_pos.le hha_ge_L (by positivity)
  have hrhs_le : 4 * (KdyadConst : ℝ) * Cprog *
        Real.sqrt ((Nat.floor (h / (a : ℝ)) + 1 : ℕ) : ℝ) * (Real.log (3 * h)) ^ 3 ≤
      eps0Const * h / (a : ℝ) := by
    have h1 : 4 * (KdyadConst : ℝ) * Cprog *
          Real.sqrt ((Nat.floor (h / (a : ℝ)) + 1 : ℕ) : ℝ) * (Real.log (3 * h)) ^ 3 ≤
        (8 * (KdyadConst : ℝ) * Cprog * ((D + 2) * Real.log L) ^ 3) * (h / (a : ℝ)) ^ (1 / 2 : ℝ) := by
      have hm := mul_le_mul hsqrt_m hlog3_pow (pow_nonneg hlog3h_nn 3) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hm (show 0 ≤ 4 * (KdyadConst : ℝ) * Cprog by positivity)
      linarith [show 4 * (KdyadConst : ℝ) * Cprog * (2 * (h / (a : ℝ)) ^ (1 / 2 : ℝ) * ((D + 2) * Real.log L) ^ 3) =
        (8 * (KdyadConst : ℝ) * Cprog * ((D + 2) * Real.log L) ^ 3) * (h / (a : ℝ)) ^ (1 / 2 : ℝ) by ring]
    have h2 : (8 * (KdyadConst : ℝ) * Cprog * ((D + 2) * Real.log L) ^ 3) * (h / (a : ℝ)) ^ (1 / 2 : ℝ) ≤
        (eps0Const * (h / (a : ℝ)) ^ (1 / 2 : ℝ)) * (h / (a : ℝ)) ^ (1 / 2 : ℝ) := by
      have hstep : 8 * (KdyadConst : ℝ) * Cprog * ((D + 2) * Real.log L) ^ 3 ≤
          eps0Const * (h / (a : ℝ)) ^ (1 / 2 : ℝ) :=
        hExc_asy.trans (mul_le_mul_of_nonneg_left hha_half eps0Const_pos.le)
      exact mul_le_mul_of_nonneg_right hstep (by positivity)
    have h3 : (eps0Const * (h / (a : ℝ)) ^ (1 / 2 : ℝ)) * (h / (a : ℝ)) ^ (1 / 2 : ℝ) =
        eps0Const * h / (a : ℝ) := by
      have hsq : (h / (a : ℝ)) ^ (1 / 2 : ℝ) * (h / (a : ℝ)) ^ (1 / 2 : ℝ) = h / (a : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      calc _ = eps0Const * ((h / (a : ℝ)) ^ (1 / 2 : ℝ) * (h / (a : ℝ)) ^ (1 / 2 : ℝ)) := by ring
        _ = eps0Const * (h / (a : ℝ)) := by rw [hsq]
        _ = eps0Const * h / (a : ℝ) := by ring
    linarith
  exact hexc.trans hrhs_le

-- Step 4 helper: equation (181) uniform bound K2 * Z_a for (t, sigma) in {(2,1),(3,3),(4,6)}.
private lemma assembly_F_all (D c0 : ℝ) (hD : 1 < D) (hc0 : 0 < c0)
    (a : ℕ) (ha1 : 1 ≤ a) (L h : ℝ) (hh : 3 ≤ h)
    (hL_pos : 0 < L) (hlogh_pos : 0 < Real.log h) (hlogh_ge1 : 1 ≤ Real.log h)
    (hlogh_le : Real.log h ≤ D * Real.log L)
    (hha_ge_L : L ≤ h / (a : ℝ)) (hha_ge16 : 16 ≤ h / (a : ℝ))
    (hlog_ha : Real.log h / (2 * D) ≤ Real.log (h / (a : ℝ)))
    (hMa_ge : c0 / D ≤ h / ((a : ℝ) * L * Real.log h))
    (hTail1 : 2 * Real.exp (15 * (CmaxConst : ℝ)) * (D * Real.log L) ^ (8 * CmaxConst) ≤ (c0 / D) * L)
    (hTail2 : 8 * Real.exp (2 * (CmaxConst : ℝ)) * D * Real.log L ≤ L ^ (1 / 4 : ℝ)) :
    ∀ t σ : ℕ, (t = 2 ∧ σ = 1) ∨ (t = 3 ∧ σ = 3) ∨ (t = 4 ∧ σ = 6) →
      ∀ b0 ∈ signedA a h,
        ∑ b ∈ (signedA a h).filter (fun b => b ≠ b0 ∧ (a : ℤ) ∣ (b - b0)),
          (F_t t ((b - b0).natAbs / a)) ^ σ ≤
        (720 * D * Real.exp (CmaxConst : ℝ) + 2) * (h / ((Nat.totient a : ℝ) * Real.log h)) := by
  classical
  intro t σ hts b0 hb0
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have ht1 : 1 ≤ t := by rcases hts with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hσ1 : 1 ≤ σ := by rcases hts with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hts_le : t * σ ≤ 24 := by rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  let C : ℕ := 2 ^ (t * σ + 1)
  have hC_le : C ≤ CmaxConst := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hCR_le : (C : ℝ) ≤ (CmaxConst : ℝ) := by exact_mod_cast hC_le
  have h181 := sum_F_t_residue_class_le t σ a h D b0 ht1 hσ1 ha1 hD hh hb0 hha_ge16 hlog_ha
  let Za := h / ((Nat.totient a : ℝ) * Real.log h)
  have hphi_le : (Nat.totient a : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.totient_le a
  have hphi_pos : (0 : ℝ) < (Nat.totient a : ℝ) := by exact_mod_cast Nat.totient_pos.mpr ha1
  have hZa_ge_ha : h / ((a : ℝ) * Real.log h) ≤ Za := by
    dsimp [Za]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity)
      (mul_le_mul_of_nonneg_right hphi_le hlogh_pos.le)
  have hZa_ge_c0L : (c0 / D) * L ≤ Za := by
    have h1 : (c0 / D) * L = L * (c0 / D) := by ring
    have h2 : L * (c0 / D) ≤ L * (h / ((a : ℝ) * L * Real.log h)) :=
      mul_le_mul_of_nonneg_left hMa_ge hL_pos.le
    have h3 : L * (h / ((a : ℝ) * L * Real.log h)) = h / ((a : ℝ) * Real.log h) := by
      field_simp [haR.ne', hL_pos.ne', hlogh_pos.ne']
    linarith
  have hterm1 : 720 * D * Real.exp (C : ℝ) * Za ≤ 720 * D * Real.exp (CmaxConst : ℝ) * Za := by
    have hexp := Real.exp_le_exp.mpr hCR_le
    have hnn : 0 ≤ 720 * D * Za := by dsimp [Za]; positivity
    have hm := mul_le_mul_of_nonneg_left hexp hnn
    linarith only [hm,
      show 720 * D * Za * Real.exp (C : ℝ) = 720 * D * Real.exp (C : ℝ) * Za by ring,
      show 720 * D * Za * Real.exp (CmaxConst : ℝ) = 720 * D * Real.exp (CmaxConst : ℝ) * Za by ring]
  have hterm2 : 2 * Real.exp (15 * (C : ℝ)) * (Real.log h) ^ (8 * C) ≤ Za := by
    have h1 : Real.exp (15 * (C : ℝ)) ≤ Real.exp (15 * (CmaxConst : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : (Real.log h) ^ (8 * C) ≤ (Real.log h) ^ (8 * CmaxConst) :=
      pow_le_pow_right₀ hlogh_ge1 (by omega)
    have h3 : (Real.log h) ^ (8 * CmaxConst) ≤ (D * Real.log L) ^ (8 * CmaxConst) :=
      pow_le_pow_left₀ hlogh_pos.le hlogh_le (8 * CmaxConst)
    have h4 : 2 * Real.exp (15 * (C : ℝ)) * (Real.log h) ^ (8 * C) ≤
        2 * Real.exp (15 * (CmaxConst : ℝ)) * (D * Real.log L) ^ (8 * CmaxConst) := by
      have hm := mul_le_mul h1 (h2.trans h3) (by positivity) (by positivity)
      linarith
    exact h4.trans (hTail1.trans hZa_ge_c0L)
  have hterm3 : 8 * Real.exp (2 * (C : ℝ)) * (h / (a : ℝ)) ^ (3 / 4 : ℝ) ≤ Za := by
    have h1 : Real.exp (2 * (C : ℝ)) ≤ Real.exp (2 * (CmaxConst : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : 8 * Real.exp (2 * (C : ℝ)) * (h / (a : ℝ)) ^ (3 / 4 : ℝ) ≤
        8 * Real.exp (2 * (CmaxConst : ℝ)) * (h / (a : ℝ)) ^ (3 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)
    have h3 : 8 * Real.exp (2 * (CmaxConst : ℝ)) * (h / (a : ℝ)) ^ (3 / 4 : ℝ) ≤ h / ((a : ℝ) * Real.log h) := by
      have hha_q : L ^ (1 / 4 : ℝ) ≤ (h / (a : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hL_pos.le hha_ge_L (by positivity)
      have hstep : 8 * Real.exp (2 * (CmaxConst : ℝ)) * Real.log h ≤ (h / (a : ℝ)) ^ (1 / 4 : ℝ) := by
        have ha1' : 8 * Real.exp (2 * (CmaxConst : ℝ)) * Real.log h ≤
            8 * Real.exp (2 * (CmaxConst : ℝ)) * (D * Real.log L) :=
          mul_le_mul_of_nonneg_left hlogh_le (by positivity)
        linarith [hTail2.trans hha_q]
      have hmul := mul_le_mul_of_nonneg_right hstep (show 0 ≤ (h / (a : ℝ)) ^ (3 / 4 : ℝ) by positivity)
      have hpow : (h / (a : ℝ)) ^ (1 / 4 : ℝ) * (h / (a : ℝ)) ^ (3 / 4 : ℝ) = h / (a : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      rw [hpow] at hmul
      rw [show h / ((a : ℝ) * Real.log h) = (h / (a : ℝ)) / Real.log h by ring, le_div_iff₀ hlogh_pos]
      linarith
    exact h2.trans (h3.trans hZa_ge_ha)
  linarith

-- Steps 5-6 helper: Lemma 80 moments + Paley-Zygmund / Cauchy-Schwarz -> card >= c * H.
private lemma assembly_paley_zygmund (D c0 : ℝ) (hD : 1 < D) (hc0 : 0 < c0)
    (s a : ℕ) (ha1 : 1 ≤ a) (has : a.primeFactors.card ≤ s)
    (X H h : ℝ) (hX16 : 16 ≤ X) (hh : 3 ≤ h) (h2a_le_h : 2 * (a : ℝ) ≤ h)
    (hH_6h : 6 * h ≤ H) (hH_2h2a : 2 * h + 2 * (a : ℝ) ≤ H)
    (hlog_Ha : Real.log X / 4 ≤ Real.log (H / (a : ℝ)))
    (hlog_ha : Real.log h / (2 * D) ≤ Real.log (h / (a : ℝ)))
    (hMa_ge : c0 / D ≤ h / ((a : ℝ) * Real.log X * Real.log h))
    (hLower : (eps0Const / 2400) * H * (h / ((a : ℝ) * Real.log X * Real.log h)) ^ 2 ≤
      ∑ n ∈ (Finset.Icc (Nat.ceil X) (Nat.floor (X + H))).filter Even,
        (rhoMinus a h n : ℝ) * (rhoPlus a h n : ℝ))
    (hF_all : ∀ t σ : ℕ, (t = 2 ∧ σ = 1) ∨ (t = 3 ∧ σ = 3) ∨ (t = 4 ∧ σ = 6) →
      ∀ b0 ∈ signedA a h,
        ∑ b ∈ (signedA a h).filter (fun b => b ≠ b0 ∧ (a : ℤ) ∣ (b - b0)),
          (F_t t ((b - b0).natAbs / a)) ^ σ ≤
        (720 * D * Real.exp (CmaxConst : ℝ) + 2) * (h / ((Nat.totient a : ℝ) * Real.log h))) :
    let K1 : ℝ := 360 * D
    let K2 : ℝ := 720 * D * Real.exp (CmaxConst : ℝ) + 2
    let c7 : ℝ := eps0Const / 2400
    let C8 : ℝ := 184320 * C_sieve * D + 4 * (s : ℝ) * (D / c0)
    let η : ℝ := c7 / (2 * C8)
    let B4 : ℝ := 36 * (512 * C_sieve) *
      (K1 * (D / c0) ^ 3 +
       (2 : ℝ) ^ s * K1 * K2 * (D / c0) ^ 2 +
       (2 : ℝ) ^ (2 * s) * K1 ^ 2 * K2 * (D / c0) +
       (2 : ℝ) ^ (3 * s) * K1 ^ 3 * K2)
    let C9 : ℝ := 8 * B4 + 16 * (2 * (s : ℝ)) ^ 4 * (D / c0) ^ 4
    let c : ℝ := min η (c7 ^ 2 / (4 * C9))
    (((Finset.Icc (Nat.ceil X) (Nat.floor (X + H))).filter (fun n : ℕ =>
      Even n ∧
      (rhoMinus a h n : ℝ) ≥ c * h / ((a : ℝ) * Real.log X * Real.log h) ∧
      (rhoPlus a h n : ℝ) ≥ c * h / ((a : ℝ) * Real.log X * Real.log h))).card : ℝ) ≥ c * H := by
  classical
  intro K1 K2 c7 C8 η B4 C9 c
  set I := Finset.Icc (Nat.ceil X) (Nat.floor (X + H))
  set Ma : ℝ := h / ((a : ℝ) * Real.log X * Real.log h)
  have hH_pos : 0 < H := by linarith
  have hK1_pos : 0 < K1 := by dsimp [K1]; linarith
  have hK2_pos : 0 < K2 := by dsimp [K2]; positivity
  have hc7_pos : 0 < c7 := by dsimp [c7]; have := eps0Const_pos; positivity
  have hC8_pos : 0 < C8 := by dsimp [C8]; have := C_sieve_pos; positivity
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hB4_pos : 0 < B4 := by dsimp [B4]; have := C_sieve_pos; positivity
  have hC9_pos : 0 < C9 := by dsimp [C9]; positivity
  have hMa_pos : 0 < Ma := lt_of_lt_of_le (by positivity) hMa_ge
  have hone_le_Ma : 1 ≤ (D / c0) * Ma := by
    have := mul_le_mul_of_nonneg_left hMa_ge (show 0 ≤ D / c0 by positivity)
    have hrew : (D / c0) * (c0 / D) = 1 := by field_simp [hc0.ne', (show D ≠ 0 by linarith)]
    linarith
  have hMom1 : ∑ n ∈ I, (rhoA a h n : ℝ) ≤ (184320 * C_sieve * D) * H * Ma :=
    first_moment_rhoA_le a ha1 X H h D hD hX16 hh h2a_le_h hH_2h2a hlog_Ha hlog_ha
  have hMom4_raw := fourth_moment_rhoA_le a s ha1 has X H h D K2 hD hK2_pos.le
    hX16 hh h2a_le_h hH_2h2a hlog_Ha hlog_ha hF_all
  have hMom4 : ∑ n ∈ I, ((rhoA a h n : ℝ) ^ 4) ≤ B4 * H * Ma ^ 4 := by
    have hMa1 : Ma ≤ (D / c0) ^ 3 * Ma ^ 4 := by
      have h1 : (1 : ℝ) ≤ ((D / c0) * Ma) ^ 3 := one_le_pow₀ hone_le_Ma
      have hm := mul_le_mul_of_nonneg_right h1 hMa_pos.le
      linarith [show ((D / c0) * Ma) ^ 3 * Ma = (D / c0) ^ 3 * Ma ^ 4 by ring]
    have hMa2 : Ma ^ 2 ≤ (D / c0) ^ 2 * Ma ^ 4 := by
      have h1 : (1 : ℝ) ≤ ((D / c0) * Ma) ^ 2 := one_le_pow₀ hone_le_Ma
      have hm := mul_le_mul_of_nonneg_right h1 (sq_nonneg Ma)
      linarith [show ((D / c0) * Ma) ^ 2 * Ma ^ 2 = (D / c0) ^ 2 * Ma ^ 4 by ring]
    have hMa3 : Ma ^ 3 ≤ (D / c0) * Ma ^ 4 := by
      have hm := mul_le_mul_of_nonneg_right hone_le_Ma (pow_nonneg hMa_pos.le 3)
      linarith [show (D / c0) * Ma * Ma ^ 3 = (D / c0) * Ma ^ 4 by ring]
    have hbrack :
        K1 * Ma + (2 : ℝ) ^ s * K1 * K2 * Ma ^ 2 +
        (2 : ℝ) ^ (2 * s) * K1 ^ 2 * K2 * Ma ^ 3 + (2 : ℝ) ^ (3 * s) * K1 ^ 3 * K2 * Ma ^ 4 ≤
        (K1 * (D / c0) ^ 3 + (2 : ℝ) ^ s * K1 * K2 * (D / c0) ^ 2 +
         (2 : ℝ) ^ (2 * s) * K1 ^ 2 * K2 * (D / c0) + (2 : ℝ) ^ (3 * s) * K1 ^ 3 * K2) * Ma ^ 4 := by
      have ha1' : K1 * Ma ≤ K1 * ((D / c0) ^ 3 * Ma ^ 4) := mul_le_mul_of_nonneg_left hMa1 hK1_pos.le
      have ha2' : (2 : ℝ) ^ s * K1 * K2 * Ma ^ 2 ≤ (2 : ℝ) ^ s * K1 * K2 * ((D / c0) ^ 2 * Ma ^ 4) :=
        mul_le_mul_of_nonneg_left hMa2 (by positivity)
      have ha3' : (2 : ℝ) ^ (2 * s) * K1 ^ 2 * K2 * Ma ^ 3 ≤
          (2 : ℝ) ^ (2 * s) * K1 ^ 2 * K2 * ((D / c0) * Ma ^ 4) :=
        mul_le_mul_of_nonneg_left hMa3 (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbrack
      (show 0 ≤ 36 * (512 * C_sieve) * H by have := C_sieve_pos; positivity)
    refine hMom4_raw.trans (hmul.trans_eq ?_)
    dsimp [B4]; ring
  have hI_card : (I.card : ℝ) ≤ 2 * H := by
    have h1 : I.card ≤ Nat.floor (X + H) + 1 - Nat.ceil X := by
      dsimp [I]; simp
    have h2 : (I.card : ℝ) ≤ H + 2 := by
      by_cases hle : Nat.ceil X ≤ Nat.floor (X + H) + 1
      · have hcast : (I.card : ℝ) ≤ ((Nat.floor (X + H) + 1 : ℕ) : ℝ) - (Nat.ceil X : ℝ) := by
          have := Nat.cast_le (α := ℝ).mpr h1
          rwa [Nat.cast_sub hle] at this
        have hfl : (Nat.floor (X + H) : ℝ) ≤ X + H := Nat.floor_le (by linarith)
        have hcl : X ≤ (Nat.ceil X : ℝ) := Nat.le_ceil X
        push_cast at hcast
        linarith
      · have : I.card = 0 := by omega
        rw [this, Nat.cast_zero]; linarith
    linarith
  let G := (I.filter Even).filter (fun n => η * Ma ≤ (rhoMinus a h n : ℝ) ∧ η * Ma ≤ (rhoPlus a h n : ℝ))
  let Gbad := (I.filter Even).filter (fun n => ¬ (η * Ma ≤ (rhoMinus a h n : ℝ) ∧ η * Ma ≤ (rhoPlus a h n : ℝ)))
  have hsplit_sum :
      ∑ n ∈ I.filter Even, (rhoMinus a h n : ℝ) * (rhoPlus a h n : ℝ) =
      (∑ n ∈ G, (rhoMinus a h n : ℝ) * (rhoPlus a h n : ℝ)) +
      (∑ n ∈ Gbad, (rhoMinus a h n : ℝ) * (rhoPlus a h n : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not (I.filter Even) _ _).symm
  have hBad_sum : ∑ n ∈ Gbad, (rhoMinus a h n : ℝ) * (rhoPlus a h n : ℝ) ≤ (c7 / 2) * H * Ma ^ 2 := by
    have hpt : ∀ n ∈ Gbad,
        (rhoMinus a h n : ℝ) * (rhoPlus a h n : ℝ) ≤ η * Ma * ((rhoA a h n : ℝ) + 2 * (s : ℝ)) := by
      intro n hn
      have hnot := (Finset.mem_filter.mp hn).2
      have hcompN := rhoMinus_add_rhoPlus_le a ha1 h n
      have hcomp : (rhoMinus a h n : ℝ) + (rhoPlus a h n : ℝ) ≤ (rhoA a h n : ℝ) + 2 * (s : ℝ) := by
        have h1 : (rhoMinus a h n : ℝ) + (rhoPlus a h n : ℝ) ≤
            (rhoA a h n : ℝ) + 2 * (a.primeFactors.card : ℝ) := by exact_mod_cast hcompN
        have h2 : (a.primeFactors.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast has
        linarith
      have hm_nn : (0 : ℝ) ≤ (rhoMinus a h n : ℝ) := Nat.cast_nonneg _
      have hp_nn : (0 : ℝ) ≤ (rhoPlus a h n : ℝ) := Nat.cast_nonneg _
      have hηMa_nn : 0 ≤ η * Ma := mul_nonneg hη_pos.le hMa_pos.le
      by_cases h1 : η * Ma ≤ (rhoMinus a h n : ℝ)
      · have h2 : (rhoPlus a h n : ℝ) < η * Ma := lt_of_not_ge fun h2' => hnot ⟨h1, h2'⟩
        nlinarith only [hcomp, hm_nn, hp_nn, h2, hηMa_nn]
      · have h1' : (rhoMinus a h n : ℝ) < η * Ma := lt_of_not_ge h1
        nlinarith only [hcomp, hm_nn, hp_nn, h1', hηMa_nn]
    have h1 : ∑ n ∈ Gbad, (rhoMinus a h n : ℝ) * (rhoPlus a h n : ℝ) ≤
        η * Ma * ∑ n ∈ I, ((rhoA a h n : ℝ) + 2 * (s : ℝ)) := by
      have hsub : Gbad ⊆ I := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      calc _ ≤ ∑ n ∈ Gbad, (η * Ma * ((rhoA a h n : ℝ) + 2 * (s : ℝ))) := Finset.sum_le_sum hpt
        _ = η * Ma * ∑ n ∈ Gbad, ((rhoA a h n : ℝ) + 2 * (s : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ η * Ma * ∑ n ∈ I, ((rhoA a h n : ℝ) + 2 * (s : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
              (by positivity)
    have h2 : ∑ n ∈ I, ((rhoA a h n : ℝ) + 2 * (s : ℝ)) ≤ C8 * H * Ma := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hterm_s : (I.card : ℝ) * (2 * (s : ℝ)) ≤ (4 * (s : ℝ) * (D / c0)) * H * Ma := by
        have ha1' : (I.card : ℝ) * (2 * (s : ℝ)) ≤ (2 * H) * (2 * (s : ℝ)) :=
          mul_le_mul_of_nonneg_right hI_card (by positivity)
        have ha2' : (2 * H) * (2 * (s : ℝ)) ≤ ((2 * H) * (2 * (s : ℝ))) * ((D / c0) * Ma) :=
          le_mul_of_one_le_right (by positivity) hone_le_Ma
        linarith
      dsimp [C8]; linarith
    have h3 : η * Ma * (C8 * H * Ma) = (c7 / 2) * H * Ma ^ 2 := by
      dsimp [η]; field_simp [hC8_pos.ne']
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ η * Ma by positivity)
    linarith
  have hGood_sum : (c7 / 2) * H * Ma ^ 2 ≤ ∑ n ∈ G, (rhoMinus a h n : ℝ) * (rhoPlus a h n : ℝ) := by
    change c7 * H * Ma ^ 2 ≤ _ at hLower
    linarith
  have hCS := sq_sum_le_card_mul_sum_sq (s := G) (f := fun n => (rhoMinus a h n : ℝ) * (rhoPlus a h n : ℝ))
  have hG_4th : ∑ n ∈ G, ((rhoMinus a h n : ℝ) * (rhoPlus a h n : ℝ)) ^ 2 ≤ C9 * H * Ma ^ 4 := by
    have hpt : ∀ n ∈ G, ((rhoMinus a h n : ℝ) * (rhoPlus a h n : ℝ)) ^ 2 ≤
        8 * ((rhoA a h n : ℝ) ^ 4 + (2 * (s : ℝ)) ^ 4) := by
      intro n _
      have hcompN := rhoMinus_add_rhoPlus_le a ha1 h n
      have hcomp : (rhoMinus a h n : ℝ) + (rhoPlus a h n : ℝ) ≤ (rhoA a h n : ℝ) + 2 * (s : ℝ) := by
        have h1 : (rhoMinus a h n : ℝ) + (rhoPlus a h n : ℝ) ≤
            (rhoA a h n : ℝ) + 2 * (a.primeFactors.card : ℝ) := by exact_mod_cast hcompN
        have h2 : (a.primeFactors.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast has
        linarith
      have hprod_le : (rhoMinus a h n : ℝ) * (rhoPlus a h n : ℝ) ≤ ((rhoA a h n : ℝ) + 2 * (s : ℝ)) ^ 2 := by
        have h1 : (rhoMinus a h n : ℝ) ≤ (rhoA a h n : ℝ) + 2 * (s : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ) (rhoPlus a h n)]
        have h2 : (rhoPlus a h n : ℝ) ≤ (rhoA a h n : ℝ) + 2 * (s : ℝ) := by
          linarith [Nat.cast_nonneg (α := ℝ) (rhoMinus a h n)]
        rw [sq]
        exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      have hsq : ((rhoMinus a h n : ℝ) * (rhoPlus a h n : ℝ)) ^ 2 ≤ ((rhoA a h n : ℝ) + 2 * (s : ℝ)) ^ 4 := by
        have h4 : ((rhoA a h n : ℝ) + 2 * (s : ℝ)) ^ 4 = (((rhoA a h n : ℝ) + 2 * (s : ℝ)) ^ 2) ^ 2 := by ring
        rw [h4]
        exact pow_le_pow_left₀ (by positivity) hprod_le 2
      exact hsq.trans (add_pow_four_le (Nat.cast_nonneg _) (by positivity))
    have hsub : G ⊆ I := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have h1 : ∑ n ∈ G, ((rhoMinus a h n : ℝ) * (rhoPlus a h n : ℝ)) ^ 2 ≤
        8 * (∑ n ∈ I, (rhoA a h n : ℝ) ^ 4) + 8 * (I.card : ℝ) * (2 * (s : ℝ)) ^ 4 := by
      calc _ ≤ ∑ n ∈ G, 8 * ((rhoA a h n : ℝ) ^ 4 + (2 * (s : ℝ)) ^ 4) := Finset.sum_le_sum hpt
        _ ≤ ∑ n ∈ I, 8 * ((rhoA a h n : ℝ) ^ 4 + (2 * (s : ℝ)) ^ 4) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = 8 * (∑ n ∈ I, (rhoA a h n : ℝ) ^ 4) + 8 * (I.card : ℝ) * (2 * (s : ℝ)) ^ 4 := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            ring
    have hconst_le : 8 * (I.card : ℝ) * (2 * (s : ℝ)) ^ 4 ≤
        16 * (2 * (s : ℝ)) ^ 4 * (D / c0) ^ 4 * H * Ma ^ 4 := by
      have ha1' : 8 * (I.card : ℝ) * (2 * (s : ℝ)) ^ 4 ≤ 16 * (2 * (s : ℝ)) ^ 4 * H := by
        have := mul_le_mul_of_nonneg_right hI_card (show 0 ≤ 8 * (2 * (s : ℝ)) ^ 4 by positivity)
        linarith
      have ha2' : (1 : ℝ) ≤ ((D / c0) * Ma) ^ 4 := one_le_pow₀ hone_le_Ma
      have ha3' := mul_le_mul_of_nonneg_left ha2' (show 0 ≤ 16 * (2 * (s : ℝ)) ^ 4 * H by positivity)
      linarith [show 16 * (2 * (s : ℝ)) ^ 4 * H * ((D / c0) * Ma) ^ 4 =
        16 * (2 * (s : ℝ)) ^ 4 * (D / c0) ^ 4 * H * Ma ^ 4 by ring]
    dsimp [C9]
    linarith
  have hG_card : (c7 ^ 2 / (4 * C9)) * H ≤ (G.card : ℝ) := by
    have hsq_lo : ((c7 / 2) * H * Ma ^ 2) ^ 2 ≤ (G.card : ℝ) * (C9 * H * Ma ^ 4) := by
      have h1 := pow_le_pow_left₀ (by positivity) hGood_sum 2
      have h2 := mul_le_mul_of_nonneg_left hG_4th (Nat.cast_nonneg G.card)
      exact h1.trans (hCS.trans h2)
    have hden_pos : 0 < C9 * H * Ma ^ 4 := by positivity
    have hrew : ((c7 / 2) * H * Ma ^ 2) ^ 2 = ((c7 ^ 2 / (4 * C9)) * H) * (C9 * H * Ma ^ 4) := by
      field_simp [hC9_pos.ne']; ring
    rw [hrew] at hsq_lo
    exact le_of_mul_le_mul_right hsq_lo hden_pos
  have hG_sub : G ⊆ I.filter (fun n : ℕ =>
      Even n ∧
      (rhoMinus a h n : ℝ) ≥ c * h / ((a : ℝ) * Real.log X * Real.log h) ∧
      (rhoPlus a h n : ℝ) ≥ c * h / ((a : ℝ) * Real.log X * Real.log h)) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnE, hrm, hrp⟩
    rcases Finset.mem_filter.mp hnE with ⟨hnI, hEven⟩
    have hc_le_η : c ≤ η := min_le_left _ _
    have hcMa : c * h / ((a : ℝ) * Real.log X * Real.log h) = c * Ma := by dsimp [Ma]; ring
    rw [hcMa]
    refine Finset.mem_filter.mpr ⟨hnI, hEven, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right hc_le_η hMa_pos.le).trans hrm
    · exact (mul_le_mul_of_nonneg_right hc_le_η hMa_pos.le).trans hrp
  have hc_le_G : c * H ≤ (G.card : ℝ) := by
    have hc_le_rhs : c ≤ c7 ^ 2 / (4 * C9) := min_le_right _ _
    exact (mul_le_mul_of_nonneg_right hc_le_rhs hH_pos.le).trans hG_card
  exact hc_le_G.trans (by exact_mod_cast Finset.card_le_card hG_sub)

-- Main theorem: Proposition 3AH(i) parameterized by SchoenfeldPiHyp and ProgThresholdHyp.
theorem main_theorem (hPi : SchoenfeldPiHyp) (hProg : ProgThresholdHyp) : (by
  classical
  exact
    ∀ (D c0 K : ℝ), 1 < D → 0 < c0 → 0 < K → ∀ (s : ℕ), 1 ≤ s →
    ∃ (c X0 : ℝ), 0 < c ∧
    ∀ (h : ℝ), 3 ≤ h →
    ∀ (a : ℕ), 0 < a → Odd a → a.primeFactors.card ≤ s →
    ∀ (X H : ℝ), X0 ≤ X →
      (a : ℝ) ≤ (Real.log X) ^ K →
      (a : ℝ) ^ (19 / 40 : ℝ) * (2 * X) ^ (21 / 40 : ℝ) ≤ H →
      H ≤ X →
      c0 * (a : ℝ) * Real.log X * Real.log (Real.log X) ≤ h →
      h ≤ (Real.log X) ^ D →
      (((Finset.Icc (Nat.ceil X) (Nat.floor (X + H))).filter (fun n : ℕ =>
        Even n ∧
        (((Finset.Icc 3 (Nat.floor h)).filter (fun p : ℕ =>
          Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (n : ℤ) - (p : ℤ) = (a : ℤ) * (q : ℤ))).card : ℝ) ≥
            c * h / ((a : ℝ) * Real.log X * Real.log h) ∧
        (((Finset.Icc 3 (Nat.floor h)).filter (fun p : ℕ =>
          Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (n : ℤ) + (p : ℤ) = (a : ℤ) * (q : ℤ))).card : ℝ) ≥
            c * h / ((a : ℝ) * Real.log X * Real.log h))).card : ℝ) ≥ c * H) := by
  classical
  obtain ⟨Cprog, hCprog_pos, hExc⟩ := goldbach_exception_count_le hProg
  intro D c0 K hD hc0 hK s hs
  let K1 : ℝ := 360 * D
  let K2 : ℝ := 720 * D * Real.exp (CmaxConst : ℝ) + 2
  let c7 : ℝ := eps0Const / 2400
  let C8 : ℝ := 184320 * C_sieve * D + 4 * (s : ℝ) * (D / c0)
  let η : ℝ := c7 / (2 * C8)
  let B4 : ℝ := 36 * (512 * C_sieve) *
    (K1 * (D / c0) ^ 3 +
     (2 : ℝ) ^ s * K1 * K2 * (D / c0) ^ 2 +
     (2 : ℝ) ^ (2 * s) * K1 ^ 2 * K2 * (D / c0) +
     (2 : ℝ) ^ (3 * s) * K1 ^ 3 * K2)
  let C9 : ℝ := 8 * B4 + 16 * (2 * (s : ℝ)) ^ 4 * (D / c0) ^ 4
  let c : ℝ := min η (c7 ^ 2 / (4 * C9))
  have hc_pos : 0 < c := by
    have hK1_pos : 0 < K1 := by dsimp [K1]; linarith
    have hK2_pos : 0 < K2 := by dsimp [K2]; positivity
    have hc7_pos : 0 < c7 := by dsimp [c7]; have := eps0Const_pos; positivity
    have hC8_pos : 0 < C8 := by dsimp [C8]; have := C_sieve_pos; positivity
    have hη_pos : 0 < η := by dsimp [η]; positivity
    have hB4_pos : 0 < B4 := by dsimp [B4]; have := C_sieve_pos; positivity
    have hC9_pos : 0 < C9 := by dsimp [C9]; positivity
    exact lt_min hη_pos (by positivity)
  have hEv1 : ∀ᶠ X : ℝ in atTop, 16 ≤ X ∧ Real.exp (Real.exp 1) ≤ X :=
    (eventually_ge_atTop (16 : ℝ)).and (eventually_ge_atTop (Real.exp (Real.exp 1)))
  have hEv2 : ∀ᶠ X : ℝ in atTop, 2657 * (Real.log X) ^ K ≤ X ∧ (Real.log X) ^ K ≤ X ^ (1 / 2 : ℝ) := by
    have ha := eventually_mul_log_rpow_le_rpow 2657 K 1 zero_lt_one
    have hb := eventually_mul_log_rpow_le_rpow 1 K (1 / 2 : ℝ) (by norm_num)
    filter_upwards [ha, hb, eventually_gt_atTop (0 : ℝ)] with X h1 h2 _
    rw [Real.rpow_one] at h1
    rw [one_mul] at h2
    exact ⟨h1, h2⟩
  have hEv3 : ∀ᶠ X : ℝ in atTop, 8 * (Real.log X) ^ 2 ≤ X ^ (1 / 80 : ℝ) :=
    eventually_mul_log_pow_le_rpow 8 2 (1 / 80 : ℝ) (by norm_num)
  have hEv4 : ∀ᶠ X : ℝ in atTop, 6 * (Real.log X) ^ D + 2 * (Real.log X) ^ K ≤ X ^ (1 / 4 : ℝ) := by
    have ha := eventually_mul_log_rpow_le_rpow 12 D (1 / 4 : ℝ) (by norm_num)
    have hb := eventually_mul_log_rpow_le_rpow 4 K (1 / 4 : ℝ) (by norm_num)
    filter_upwards [ha, hb] with X h1 h2
    linarith
  have hEv5 : ∀ᶠ X : ℝ in atTop,
      288 / c0 ≤ Real.log (Real.log X) ∧ 1 / c0 ≤ Real.log (Real.log X) ∧
      16 ≤ Real.log X ∧ 3 * (2 : ℝ) ^ KdyadConst ≤ Real.log X := by
    have hll : Tendsto (fun X : ℝ => Real.log (Real.log X)) atTop atTop :=
      Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    have h1 := hll.eventually (eventually_ge_atTop (288 / c0))
    have h2 := hll.eventually (eventually_ge_atTop (1 / c0))
    have h3 := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (16 : ℝ))
    have h4 := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (3 * (2 : ℝ) ^ KdyadConst))
    filter_upwards [h1, h2, h3, h4] with X a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  have hEv6 : ∀ᶠ X : ℝ in atTop,
      2 * Real.exp (15 * (CmaxConst : ℝ)) * (D * Real.log (Real.log X)) ^ (8 * CmaxConst) ≤ (c0 / D) * Real.log X ∧
      8 * Real.exp (2 * (CmaxConst : ℝ)) * D * Real.log (Real.log X) ≤ (Real.log X) ^ (1 / 4 : ℝ) ∧
      8 * (D * Real.log (Real.log X)) ^ 2 ≤ eps0Const * Real.log X ∧
      8 * (KdyadConst : ℝ) * Cprog * ((D + 2) * Real.log (Real.log X)) ^ 3 ≤ eps0Const * (Real.log X) ^ (1 / 2 : ℝ) := by
    have ha : ∀ᶠ L : ℝ in atTop,
        (2 * Real.exp (15 * (CmaxConst : ℝ)) * D ^ (8 * CmaxConst) * (D / c0)) * (Real.log L) ^ (8 * CmaxConst) ≤ L ^ (1 : ℝ) :=
      eventually_mul_log_pow_le_rpow _ (8 * CmaxConst) 1 zero_lt_one
    have hb : ∀ᶠ L : ℝ in atTop,
        (8 * Real.exp (2 * (CmaxConst : ℝ)) * D) * (Real.log L) ^ 1 ≤ L ^ (1 / 4 : ℝ) :=
      eventually_mul_log_pow_le_rpow _ 1 (1 / 4 : ℝ) (by norm_num)
    have hc : ∀ᶠ L : ℝ in atTop,
        (8 * D ^ 2 / eps0Const) * (Real.log L) ^ 2 ≤ L ^ (1 : ℝ) :=
      eventually_mul_log_pow_le_rpow _ 2 1 zero_lt_one
    have hd : ∀ᶠ L : ℝ in atTop,
        (8 * (KdyadConst : ℝ) * Cprog * (D + 2) ^ 3 / eps0Const) * (Real.log L) ^ 3 ≤ L ^ (1 / 2 : ℝ) :=
      eventually_mul_log_pow_le_rpow _ 3 (1 / 2 : ℝ) (by norm_num)
    have hLall := Real.tendsto_log_atTop.eventually (ha.and (hb.and (hc.and hd)))
    filter_upwards [hLall] with X hX
    rcases hX with ⟨h1, h2, h3, h4⟩
    rw [Real.rpow_one] at h1 h3
    rw [pow_one] at h2
    refine ⟨?_, h2, ?_, ?_⟩
    · have hmul : (c0 / D) * ((2 * Real.exp (15 * (CmaxConst : ℝ)) * D ^ (8 * CmaxConst) * (D / c0)) *
          (Real.log (Real.log X)) ^ (8 * CmaxConst)) ≤ (c0 / D) * Real.log X :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have hrew : (c0 / D) * ((2 * Real.exp (15 * (CmaxConst : ℝ)) * D ^ (8 * CmaxConst) * (D / c0)) *
            (Real.log (Real.log X)) ^ (8 * CmaxConst)) =
          2 * Real.exp (15 * (CmaxConst : ℝ)) * (D * Real.log (Real.log X)) ^ (8 * CmaxConst) := by
        rw [mul_pow]; field_simp [hc0.ne', (show D ≠ 0 by linarith)]
      linarith
    · have hmul : eps0Const * ((8 * D ^ 2 / eps0Const) * (Real.log (Real.log X)) ^ 2) ≤
          eps0Const * Real.log X :=
        mul_le_mul_of_nonneg_left h3 eps0Const_pos.le
      have hrew : eps0Const * ((8 * D ^ 2 / eps0Const) * (Real.log (Real.log X)) ^ 2) =
          8 * (D * Real.log (Real.log X)) ^ 2 := by
        rw [mul_pow]; field_simp [eps0Const_pos.ne']
      linarith
    · have hmul : eps0Const * ((8 * (KdyadConst : ℝ) * Cprog * (D + 2) ^ 3 / eps0Const) *
          (Real.log (Real.log X)) ^ 3) ≤ eps0Const * (Real.log X) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left h4 eps0Const_pos.le
      have hrew : eps0Const * ((8 * (KdyadConst : ℝ) * Cprog * (D + 2) ^ 3 / eps0Const) *
            (Real.log (Real.log X)) ^ 3) =
          8 * (KdyadConst : ℝ) * Cprog * ((D + 2) * Real.log (Real.log X)) ^ 3 := by
        rw [mul_pow]; field_simp [eps0Const_pos.ne']
      linarith
  have hEvAll := hEv1.and (hEv2.and (hEv3.and (hEv4.and (hEv5.and hEv6))))
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp hEvAll
  refine ⟨c, X0, hc_pos, ?_⟩
  intro h hh a ha haOdd has X H hX_ge ha_le hH_lo hH_hi hh_lo hh_hi
  obtain ⟨⟨hX16, hXee⟩, ⟨h2657, ha_sqrt⟩, h8L2, h6h2a, ⟨h288_ll, h1c0_ll, hL16, h3powL⟩,
    ⟨hTail1, hTail2, hLog2_eps, hExc_asy⟩⟩ := hX0 X hX_ge
  set L : ℝ := Real.log X
  have ha1 : 1 ≤ a := ha
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hL_ge_e : Real.exp 1 ≤ L := by
    have := Real.log_le_log (Real.exp_pos (Real.exp 1)) hXee
    rwa [Real.log_exp] at this
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hL_ge_e
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos 1) hL_ge_e
    rwa [Real.log_exp] at this
  have hlogh_pos : 0 < Real.log h := Real.log_pos (by linarith)
  have hlogh_ge1 : 1 ≤ Real.log h := by
    have hexp : Real.exp 1 ≤ h := (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hh
    have := Real.log_le_log (Real.exp_pos 1) hexp
    rwa [Real.log_exp] at this
  have hlogh_le : Real.log h ≤ D * Real.log L := by
    have h1 := Real.log_le_log (by linarith) hh_hi
    rwa [Real.log_rpow hL_pos] at h1
  have hXa_ge2657 : 2657 ≤ X / (a : ℝ) := by
    rw [le_div_iff₀ haR]
    have h1 : 2657 * (a : ℝ) ≤ 2657 * L ^ K := mul_le_mul_of_nonneg_left ha_le (by norm_num)
    linarith
  have hXa_ge_sqrt : X ^ (1 / 2 : ℝ) ≤ X / (a : ℝ) := by
    rw [le_div_iff₀ haR]
    have h1 : X ^ (1 / 2 : ℝ) * (a : ℝ) ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left (ha_le.trans ha_sqrt) (by positivity)
    have h2 : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    linarith
  have hHa_rpow : (2 * X / (a : ℝ)) ^ (21 / 40 : ℝ) ≤ H / (a : ℝ) := by
    rw [le_div_iff₀ haR]
    have h1 : (2 * X / (a : ℝ)) ^ (21 / 40 : ℝ) * (a : ℝ) =
        (a : ℝ) ^ (19 / 40 : ℝ) * (2 * X) ^ (21 / 40 : ℝ) := by
      rw [Real.div_rpow (by linarith) haR.le]
      have hapow : (a : ℝ) ^ (19 / 40 : ℝ) * (a : ℝ) ^ (21 / 40 : ℝ) = (a : ℝ) := by
        rw [← Real.rpow_add haR]; norm_num
      field_simp [(Real.rpow_pos_of_pos haR (21 / 40 : ℝ)).ne']
      linarith
    linarith
  have hHa_ge_quarter : X ^ (1 / 4 : ℝ) ≤ H / (a : ℝ) := by
    have h1 : X ^ (1 / 2 : ℝ) ≤ 2 * X / (a : ℝ) := by
      have : X / (a : ℝ) ≤ 2 * X / (a : ℝ) := div_le_div_of_nonneg_right (by linarith) haR.le
      linarith
    have h2 : (X ^ (1 / 2 : ℝ)) ^ (21 / 40 : ℝ) ≤ (2 * X / (a : ℝ)) ^ (21 / 40 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    have h3 : (X ^ (1 / 2 : ℝ)) ^ (21 / 40 : ℝ) = X ^ (21 / 80 : ℝ) := by
      rw [← Real.rpow_mul (by linarith)]; norm_num
    have h4 : X ^ (1 / 4 : ℝ) ≤ X ^ (21 / 80 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith
  have hH_ge_quarter : X ^ (1 / 4 : ℝ) ≤ H := by
    have h1 : H / (a : ℝ) ≤ H := div_le_self (by
      have : 0 < H / (a : ℝ) := lt_of_lt_of_le (by positivity) hHa_ge_quarter
      rw [div_pos_iff_of_pos_right haR] at this; linarith) (by exact_mod_cast ha1)
    linarith
  have hH_6h : 6 * h ≤ H := by
    have h1 : 6 * h ≤ 6 * L ^ D := by linarith
    have h2 : 0 ≤ 2 * L ^ K := by positivity
    linarith
  have hH_pos : 0 < H := by linarith
  have hH_2h2a : 2 * h + 2 * (a : ℝ) ≤ H := by
    have h1 : 2 * h ≤ 6 * L ^ D := by linarith
    have h2 : 2 * (a : ℝ) ≤ 2 * L ^ K := by linarith
    linarith
  have hlog_Ha : L / 4 ≤ Real.log (H / (a : ℝ)) := by
    have h1 := Real.log_le_log (by positivity) hHa_ge_quarter
    rw [Real.log_rpow (by linarith)] at h1
    linarith
  have hha_ge_L : L ≤ h / (a : ℝ) := by
    rw [le_div_iff₀ haR]
    have h1 : 1 ≤ c0 * Real.log L := by
      have := mul_le_mul_of_nonneg_left h1c0_ll hc0.le
      have hrew : c0 * (1 / c0) = 1 := by field_simp [hc0.ne']
      linarith
    have h2 : (a : ℝ) * L ≤ c0 * (a : ℝ) * L * Real.log L := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (a : ℝ) * L by positivity)
      linarith [show (a : ℝ) * L * (c0 * Real.log L) = c0 * (a : ℝ) * L * Real.log L by ring]
    linarith
  have hha_ge16 : 16 ≤ h / (a : ℝ) := hL16.trans hha_ge_L
  have h2a_le_h : 2 * (a : ℝ) ≤ h := by
    have h1 : (2 : ℝ) ≤ h / (a : ℝ) := by linarith
    rwa [le_div_iff₀ haR] at h1
  have h288 : 288 * (a : ℝ) * L ≤ h := by
    have h1 : 288 ≤ c0 * Real.log L := by
      have := mul_le_mul_of_nonneg_left h288_ll hc0.le
      have hrew : c0 * (288 / c0) = 288 := by field_simp [hc0.ne']
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (a : ℝ) * L by positivity)
    linarith [show (a : ℝ) * L * 288 = 288 * (a : ℝ) * L by ring,
      show (a : ℝ) * L * (c0 * Real.log L) = c0 * (a : ℝ) * L * Real.log L by ring]
  have hlog_ha : Real.log h / (2 * D) ≤ Real.log (h / (a : ℝ)) := by
    have h1 : Real.log L ≤ Real.log (h / (a : ℝ)) := Real.log_le_log hL_pos hha_ge_L
    have h2 : Real.log h / (2 * D) ≤ Real.log L / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hMa_ge : c0 / D ≤ h / ((a : ℝ) * L * Real.log h) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have h1 : c0 * ((a : ℝ) * L * Real.log h) ≤ c0 * ((a : ℝ) * L * (D * Real.log L)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogh_le (by positivity)) hc0.le
    have h2 : c0 * ((a : ℝ) * L * (D * Real.log L)) = (c0 * (a : ℝ) * L * Real.log L) * D := by ring
    have h3 : (c0 * (a : ℝ) * L * Real.log L) * D ≤ h * D :=
      mul_le_mul_of_nonneg_right hh_lo (by linarith)
    linarith
  have hQ_bounds := assembly_Q_bounds hPi a ha1 X H hX16 hH_pos hH_hi
    hXa_ge2657 hXa_ge_sqrt hHa_rpow h8L2
  have hEbad := assembly_Ebad Cprog D hCprog_pos hExc a ha1 L h hh
    hL_pos hlogL_ge1 hlogh_pos hlogh_le hha_ge_L hha_ge16 h3powL hLog2_eps hExc_asy
  have hLower := lemma81_lower_bound a ha1 haOdd X H h hX16 (by linarith) hh
    hH_6h h2a_le_h h288 hlog_Ha hQ_bounds.1 hQ_bounds.2 hEbad
  have hF_all := assembly_F_all D c0 hD hc0 a ha1 L h hh
    hL_pos hlogh_pos hlogh_ge1 hlogh_le hha_ge_L hha_ge16 hlog_ha hMa_ge hTail1 hTail2
  exact assembly_paley_zygmund D c0 hD hc0 s a ha1 has X H h hX16 hh h2a_le_h
    hH_6h hH_2h2a hlog_Ha hlog_ha hMa_ge hLower hF_all

end

end KcMultSmallPrime
