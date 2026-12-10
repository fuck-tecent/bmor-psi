import Mathlib
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.MaynardSieveBase

/-!
Admissible prime tuple construction and parameter bounds for Maynard (2015) Theorem 1.1.
-/

open Finset BigOperators

namespace MaynardExpCluster

noncomputable def maynardA (m : ℕ) : ℝ := 4 * (m : ℝ) + 20

noncomputable def maynardK (m : ℕ) : ℕ :=
  Nat.ceil (100 * (maynardA m) ^ 2 * Real.exp (maynardA m))

noncomputable def maynardCcl : ℝ := (10 : ℝ) ^ 18

lemma maynardA_ge_24 {m : ℕ} (hm : 1 ≤ m) : (24 : ℝ) ≤ maynardA m := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  unfold maynardA; linarith

lemma maynardA_le_24m {m : ℕ} (hm : 1 ≤ m) : maynardA m ≤ 24 * (m : ℝ) := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  unfold maynardA; linarith

lemma exp_one_lt_three : Real.exp 1 < 3 := by
  linarith [Real.exp_one_lt_d9]

lemma exp_20_lt : Real.exp 20 < 4 * (10 : ℝ) ^ 9 := by
  have h1 : Real.exp 20 = (Real.exp 1) ^ 20 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  have h2 : (Real.exp 1) ^ 20 < (3 : ℝ) ^ 20 :=
    pow_lt_pow_left₀ exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
  linarith [show (3 : ℝ) ^ 20 < 4 * (10 : ℝ) ^ 9 by norm_num]

lemma exp_24_gt : (10 : ℝ) ^ 10 < Real.exp 24 := by
  have h1 : Real.exp 24 = (Real.exp 1) ^ 24 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  have h2 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (2.7 : ℝ) ^ 24 < (Real.exp 1) ^ 24 :=
    pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
  linarith [show (10 : ℝ) ^ 10 < (2.7 : ℝ) ^ 24 by norm_num]

lemma maynardK_ge_10pow12 {m : ℕ} (hm : 1 ≤ m) : 10 ^ 12 ≤ maynardK m := by
  have hA : (24 : ℝ) ≤ maynardA m := maynardA_ge_24 hm
  have hexp : (10 : ℝ) ^ 10 < Real.exp (maynardA m) :=
    lt_of_lt_of_le exp_24_gt (Real.exp_le_exp.mpr hA)
  have hA2 : (576 : ℝ) ≤ (maynardA m) ^ 2 := by nlinarith
  have hprod : (10 : ℝ) ^ 12 ≤ 100 * (maynardA m) ^ 2 * Real.exp (maynardA m) := by
    nlinarith [Real.exp_pos (maynardA m)]
  have hceil : (10 : ℝ) ^ 12 ≤ (maynardK m : ℝ) := hprod.trans (Nat.le_ceil _)
  exact_mod_cast hceil

lemma maynardK_le_bound {m : ℕ} (hm : 1 ≤ m) :
    (maynardK m : ℝ) ≤ 3 * (10 : ℝ) ^ 14 * ((m : ℝ) ^ 2) * Real.exp (4 * (m : ℝ)) := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hA : maynardA m ≤ 24 * (m : ℝ) := maynardA_le_24m hm
  have hA0 : 0 ≤ maynardA m := by linarith [maynardA_ge_24 hm]
  have hA2 : (maynardA m) ^ 2 ≤ 576 * (m : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ hA0 hA 2
    nlinarith
  have hexp_eq : Real.exp (maynardA m) = Real.exp 20 * Real.exp (4 * (m : ℝ)) := by
    unfold maynardA; rw [add_comm, Real.exp_add]
  have hexp_lt : Real.exp (maynardA m) ≤ 4 * (10 : ℝ) ^ 9 * Real.exp (4 * (m : ℝ)) := by
    rw [hexp_eq]
    exact mul_le_mul_of_nonneg_right exp_20_lt.le (Real.exp_pos _).le
  have hval : 100 * (maynardA m) ^ 2 * Real.exp (maynardA m) ≤
      24 * (10 : ℝ) ^ 13 * ((m : ℝ) ^ 2) * Real.exp (4 * (m : ℝ)) := by
    have h1 : 100 * (maynardA m) ^ 2 ≤ 100 * (576 * (m : ℝ) ^ 2) := by linarith
    have h2 := mul_le_mul h1 hexp_lt (Real.exp_pos _).le (by positivity)
    linarith [show 100 * (576 * (m : ℝ) ^ 2) * (4 * (10 : ℝ) ^ 9 * Real.exp (4 * (m : ℝ))) =
      2304 * (10 : ℝ) ^ 11 * ((m : ℝ) ^ 2) * Real.exp (4 * (m : ℝ)) by ring,
      show (0 : ℝ) ≤ ((m : ℝ) ^ 2) * Real.exp (4 * (m : ℝ)) by positivity]
  have hceil : (maynardK m : ℝ) < 100 * (maynardA m) ^ 2 * Real.exp (maynardA m) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h1le : (1 : ℝ) ≤ (10 : ℝ) ^ 13 * ((m : ℝ) ^ 2) * Real.exp (4 * (m : ℝ)) := by
    have he1 : (1 : ℝ) ≤ Real.exp (4 * (m : ℝ)) := Real.one_le_exp (by positivity)
    have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    nlinarith
  linarith

lemma log_maynardK_le {m : ℕ} (hm : 1 ≤ m) :
    Real.log (maynardK m : ℝ) ≤ 42 * (m : ℝ) := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hKpos : (0 : ℝ) < (maynardK m : ℝ) := by
    have h := maynardK_ge_10pow12 hm
    exact_mod_cast (show 0 < maynardK m by omega)
  have hle := maynardK_le_bound hm
  have hlog : Real.log (maynardK m : ℝ) ≤
      Real.log (3 * (10 : ℝ) ^ 14 * ((m : ℝ) ^ 2) * Real.exp (4 * (m : ℝ))) :=
    Real.log_le_log hKpos hle
  have hsplit : Real.log (3 * (10 : ℝ) ^ 14 * ((m : ℝ) ^ 2) * Real.exp (4 * (m : ℝ))) =
      Real.log (3 * (10 : ℝ) ^ 14) + 2 * Real.log (m : ℝ) + 4 * (m : ℝ) := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    ring
  have hc34 : Real.log (3 * (10 : ℝ) ^ 14) ≤ 36 := by
    have h3 : (3 * (10 : ℝ) ^ 14) ≤ Real.exp 36 := by
      have h1 : Real.exp 36 = (Real.exp 1) ^ 36 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h1]
      have h2 : (2.7 : ℝ) ^ 36 ≤ (Real.exp 1) ^ 36 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 36
      linarith [show (3 * (10 : ℝ) ^ 14) ≤ (2.7 : ℝ) ^ 36 by norm_num]
    exact (Real.log_le_iff_le_exp (by positivity)).mpr h3
  have hlm : Real.log (m : ℝ) ≤ (m : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) by linarith)]
  linarith

lemma diameter_le_Ccl {m : ℕ} (hm : 1 ≤ m) :
    20 * maynardK m * (Nat.ceil (Real.log (maynardK m : ℝ)) + 1) ≤
      Nat.floor (maynardCcl * ((m : ℝ) ^ 3) * Real.exp (4 * (m : ℝ))) := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog_nn : 0 ≤ Real.log (maynardK m : ℝ) := by
    apply Real.log_nonneg
    have h := maynardK_ge_10pow12 hm
    have : (10 : ℝ) ^ 12 ≤ (maynardK m : ℝ) := by exact_mod_cast h
    linarith
  have hceil_lt : (Nat.ceil (Real.log (maynardK m : ℝ)) : ℝ) < Real.log (maynardK m : ℝ) + 1 :=
    Nat.ceil_lt_add_one hlog_nn
  have hL : ((Nat.ceil (Real.log (maynardK m : ℝ)) + 1 : ℕ) : ℝ) ≤ 44 * (m : ℝ) := by
    push_cast
    linarith [log_maynardK_le hm]
  have hK := maynardK_le_bound hm
  have hprod : ((20 * maynardK m * (Nat.ceil (Real.log (maynardK m : ℝ)) + 1) : ℕ) : ℝ) ≤
      maynardCcl * ((m : ℝ) ^ 3) * Real.exp (4 * (m : ℝ)) := by
    push_cast
    have hmul : 20 * (maynardK m : ℝ) * (((Nat.ceil (Real.log (maynardK m : ℝ)) : ℝ) + 1)) ≤
        20 * (3 * (10 : ℝ) ^ 14 * ((m : ℝ) ^ 2) * Real.exp (4 * (m : ℝ))) * (44 * (m : ℝ)) := by
      have hL' : (Nat.ceil (Real.log (maynardK m : ℝ)) : ℝ) + 1 ≤ 44 * (m : ℝ) := by
        simpa using hL
      have h1 : 20 * (maynardK m : ℝ) ≤ 20 * (3 * (10 : ℝ) ^ 14 * ((m : ℝ) ^ 2) * Real.exp (4 * (m : ℝ))) := by
        linarith
      exact mul_le_mul h1 hL' (by positivity) (by positivity)
    have hcoef : 20 * (3 * (10 : ℝ) ^ 14 * ((m : ℝ) ^ 2) * Real.exp (4 * (m : ℝ))) * (44 * (m : ℝ)) ≤
        maynardCcl * ((m : ℝ) ^ 3) * Real.exp (4 * (m : ℝ)) := by
      unfold maynardCcl
      have : (0 : ℝ) ≤ (m : ℝ) ^ 3 * Real.exp (4 * (m : ℝ)) := by positivity
      nlinarith
    linarith
  exact Nat.le_floor hprod

lemma log_le_rpow_scaled {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ (1 / α) * x ^ α := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  have h2 : α * Real.log x ≤ x ^ α := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hα.le)
  rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul, ← one_div] at h3
  exact h3

lemma theta_ge_half_of_schoenfeld
    (hpsi : ∀ x : ℝ, (73.2 : ℝ) ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - x| ≤
        Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi))
    {x : ℝ} (hx : (10 : ℝ) ^ 12 ≤ x) :
    x / 2 ≤ ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hx73 : (73.2 : ℝ) ≤ x := by linarith
  have hdiff := (Conjectures.Goldbach.ExplicitPsiSubTheta x hx2).2
  have hpsib := (abs_le.mp (hpsi x hx73)).1
  -- Bound log x ≤ 8 * x^(1/8)
  have hlog8 : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by
    have h := log_le_rpow_scaled hx0 (show (0 : ℝ) < 1 / 8 by norm_num)
    norm_num at h; exact h
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  -- Bound √x = x^(1/2) ≤ x / 10^6
  have hx_half : Real.sqrt x ≤ x / (10 : ℝ) ^ 6 := by
    have h1 : (10 : ℝ) ^ 6 ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) hx0.le]; norm_num; linarith
    have h2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg x]
  -- Bound x^(1/4) ≥ 1000
  have hx_qtr : (1000 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
    have h1 : ((1000 : ℝ) ^ (4 : ℕ)) ≤ x := by norm_num; linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2; exact h2
  -- Bound √x * (log x)^2 / (8 * π) ≤ x / 10
  have hterm1 : Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) ≤ x / 10 := by
    have hsq : (Real.log x) ^ 2 ≤ 64 * x ^ (1 / 4 : ℝ) := by
      have h1 := pow_le_pow_left₀ hlog_nn hlog8 2
      rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hx0.le] at h1
      norm_num at h1; exact h1
    have hprod : Real.sqrt x * (Real.log x) ^ 2 ≤ 64 * x ^ (3 / 4 : ℝ) := by
      calc Real.sqrt x * (Real.log x) ^ 2
          ≤ x ^ (1 / 2 : ℝ) * (64 * x ^ (1 / 4 : ℝ)) := by
            rw [Real.sqrt_eq_rpow]
            exact mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hx0.le _)
        _ = 64 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ)) := by ring
        _ = 64 * x ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
    have h34 : x ^ (3 / 4 : ℝ) ≤ x / 1000 := by
      rw [le_div_iff₀ (by norm_num)]
      have hmul : x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
        rw [← Real.rpow_add hx0]; norm_num
      have h1 := mul_le_mul_of_nonneg_left hx_qtr (Real.rpow_nonneg hx0.le (3 / 4 : ℝ))
      linarith
    have hpi : (24 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
    rw [div_le_iff₀ (by positivity)]
    have h4 : 64 * x ^ (3 / 4 : ℝ) ≤ x / 10 * 24 := by linarith
    have h5 : x / 10 * 24 ≤ x / 10 * (8 * Real.pi) :=
      mul_le_mul_of_nonneg_left hpi (by positivity)
    linarith
  -- Bound log 4 * √x ≤ x / 10
  have hterm2 : Real.log 4 * Real.sqrt x ≤ x / 10 := by
    have hl4 : Real.log 4 ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
    have h1 := mul_le_mul hl4 hx_half (Real.sqrt_nonneg x) (by norm_num)
    linarith
  -- Bound 2 * x^(1/3) * log x ≤ x / 10
  have hterm3 : 2 * x ^ (1 / 3 : ℝ) * Real.log x ≤ x / 10 := by
    have h1 : 2 * x ^ (1 / 3 : ℝ) * Real.log x ≤ 16 * x ^ (11 / 24 : ℝ) := by
      calc 2 * x ^ (1 / 3 : ℝ) * Real.log x
          ≤ 2 * x ^ (1 / 3 : ℝ) * (8 * x ^ (1 / 8 : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hlog8 (by positivity)
        _ = 16 * (x ^ (1 / 3 : ℝ) * x ^ (1 / 8 : ℝ)) := by ring
        _ = 16 * x ^ (11 / 24 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
    have h11 : x ^ (11 / 24 : ℝ) ≤ Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    linarith
  linarith

lemma exists_admissible_primes_gt
    (hpsi : ∀ x : ℝ, (73.2 : ℝ) ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - x| ≤
        Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi))
    {K : ℕ} (hK : 10 ^ 12 ≤ K) :
    ∃ h : Fin K → ℕ,
      Function.Injective h ∧
      TZPS.Admissible h ∧
      ∀ i : Fin K, (h i).Prime ∧ K < h i ∧
        h i ≤ 20 * K * (Nat.ceil (Real.log (K : ℝ)) + 1) := by
  classical
  set L : ℕ := Nat.ceil (Real.log (K : ℝ)) + 1
  set U : ℕ := 20 * K * L
  have hKr : (10 : ℝ) ^ 12 ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hLpos : 1 ≤ L := by omega
  have hLr : Real.log (K : ℝ) ≤ (L : ℝ) := by
    dsimp only [L]; push_cast; linarith [Nat.le_ceil (Real.log (K : ℝ))]
  have hlogK_le : Real.log (K : ℝ) ≤ 4 * (K : ℝ) ^ (1 / 4 : ℝ) := by
    have h := log_le_rpow_scaled hKpos (show (0 : ℝ) < 1 / 4 by norm_num)
    norm_num at h; exact h
  have hK_qtr : (1000 : ℝ) ≤ (K : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : ((1000 : ℝ) ^ (4 : ℕ)) ≤ (K : ℝ) := by norm_num; linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2; exact h2
  have h20L_le_K : (20 * L : ℝ) ≤ (K : ℝ) := by
    have hL_lt : (L : ℝ) < Real.log (K : ℝ) + 2 := by
      dsimp only [L]; push_cast
      linarith [Nat.ceil_lt_add_one (Real.log_nonneg (show (1 : ℝ) ≤ (K : ℝ) by linarith))]
    have h1 : 20 * (L : ℝ) ≤ 80 * (K : ℝ) ^ (1 / 4 : ℝ) + 40 := by linarith
    have h2 : (K : ℝ) ^ (1 / 4 : ℝ) * (K : ℝ) ^ (3 / 4 : ℝ) = (K : ℝ) := by
      rw [← Real.rpow_add hKpos]; norm_num
    have h34 : (1000 : ℝ) ≤ (K : ℝ) ^ (3 / 4 : ℝ) := by
      have : (K : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    have hprod : 1000 * (K : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) := by
      have := mul_le_mul_of_nonneg_left h34 (Real.rpow_nonneg hKpos.le (1 / 4 : ℝ))
      linarith
    linarith
  have hlogU : Real.log (U : ℝ) ≤ 2 * (L : ℝ) := by
    have hUeq : (U : ℝ) = (K : ℝ) * (20 * (L : ℝ)) := by dsimp only [U]; push_cast; ring
    rw [hUeq, Real.log_mul hKpos.ne' (by positivity)]
    have h1 : Real.log (20 * (L : ℝ)) ≤ Real.log (K : ℝ) :=
      Real.log_le_log (by positivity) h20L_le_K
    linarith
  have hU_ge : (10 : ℝ) ^ 12 ≤ (U : ℝ) := by
    have : K ≤ U := by dsimp only [U]; nlinarith
    exact hKr.trans (by exact_mod_cast this)
  have htheta := theta_ge_half_of_schoenfeld hpsi hU_ge
  rw [Nat.floor_natCast] at htheta
  have htheta_le : ∑ p ∈ (Finset.Icc 1 U).filter Nat.Prime, Real.log (p : ℝ) ≤
      (((Finset.Icc 1 U).filter Nat.Prime).card : ℝ) * Real.log (U : ℝ) := by
    calc ∑ p ∈ (Finset.Icc 1 U).filter Nat.Prime, Real.log (p : ℝ)
        ≤ ∑ _p ∈ (Finset.Icc 1 U).filter Nat.Prime, Real.log (U : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hmem := (Finset.mem_filter.mp hp).1
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hmem).1
          have hpU : (p : ℝ) ≤ (U : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hmem).2
          exact Real.log_le_log (by linarith) hpU
      _ = (((Finset.Icc 1 U).filter Nat.Prime).card : ℝ) * Real.log (U : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hcardU : 2 * K ≤ ((Finset.Icc 1 U).filter Nat.Prime).card := by
    have hlogU_pos : 0 < Real.log (U : ℝ) := Real.log_pos (by linarith)
    have h1 : (U : ℝ) / 2 ≤ (((Finset.Icc 1 U).filter Nat.Prime).card : ℝ) * (2 * (L : ℝ)) := by
      have h2 : (((Finset.Icc 1 U).filter Nat.Prime).card : ℝ) * Real.log (U : ℝ) ≤
          (((Finset.Icc 1 U).filter Nat.Prime).card : ℝ) * (2 * (L : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogU (Nat.cast_nonneg _)
      linarith
    have h2 : ((2 * K : ℕ) : ℝ) * (2 * (L : ℝ)) ≤ (U : ℝ) / 2 := by
      dsimp only [U]; push_cast
      have hKL : (0 : ℝ) ≤ (K : ℝ) * (L : ℝ) := by positivity
      linarith
    have h3 : ((2 * K : ℕ) : ℝ) * (2 * (L : ℝ)) ≤
        (((Finset.Icc 1 U).filter Nat.Prime).card : ℝ) * (2 * (L : ℝ)) := by linarith
    have h4 := le_of_mul_le_mul_right h3 (by positivity : (0 : ℝ) < 2 * (L : ℝ))
    exact_mod_cast h4
  set S := (Finset.Icc (K + 1) U).filter Nat.Prime
  have hKU : K ≤ U := by dsimp only [U]; nlinarith
  have hcardS : K ≤ S.card := by
    have hsub : (Finset.Icc 1 U).filter Nat.Prime ⊆ Finset.Icc 1 K ∪ S := by
      intro p hp
      obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hIcc
      by_cases hle : p ≤ K
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨h1, hle⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, hpr⟩)
    have hle := Finset.card_le_card hsub
    have hun := Finset.card_union_le (Finset.Icc 1 K) S
    have hIccK : (Finset.Icc 1 K).card = K := by simp
    omega
  obtain ⟨emb, hemb⟩ := Function.Embedding.exists_of_card_le_finset (by simpa using hcardS : Fintype.card (Fin K) ≤ S.card)
  refine ⟨emb, emb.injective, ?_, ?_⟩
  · intro p hp
    by_cases hpk : p ≤ K
    · refine ⟨0, fun i hdvd => ?_⟩
      have hiS : emb i ∈ S := hemb ⟨i, rfl⟩
      obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hiS
      have hgt : K < emb i := by have := (Finset.mem_Icc.mp hIcc).1; omega
      have heq : p = emb i := (Nat.prime_dvd_prime_iff_eq hp hpr).mp (by simpa using hdvd)
      omega
    · have hlt : ((Finset.univ : Finset (Fin K)).image (fun i => emb i % p)).card < (Finset.range p).card := by
        rw [Finset.card_range]
        calc ((Finset.univ : Finset (Fin K)).image (fun i => emb i % p)).card
            ≤ (Finset.univ : Finset (Fin K)).card := Finset.card_image_le
          _ = K := by simp
          _ < p := by omega
      obtain ⟨a, ha, hna⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hap : a < p := Finset.mem_range.mp ha
      refine ⟨p - a, fun i hdvd => ?_⟩
      have hz : (p - a + emb i) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have haeq : p - a + emb i + a = p + emb i := by omega
      have hsum : Nat.ModEq p (p - a + emb i + a) (0 + a) := Nat.ModEq.add_right a hz
      rw [haeq] at hsum
      have heq : emb i % p = a := by
        simpa only [Nat.ModEq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt hap] using hsum
      exact hna (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
  · intro i
    have hiS : emb i ∈ S := hemb ⟨i, rfl⟩
    obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hiS
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hIcc
    exact ⟨hpr, by omega, h2⟩

end MaynardExpCluster
