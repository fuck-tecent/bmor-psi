import Conjectures.EmberEdisonNumberTheory.VisioPrimeRoughChowlaTransfer.MertensBounds

/-
SPDX-License-Identifier: Apache-2.0
Support module for the mathematics of Visio-Vanitas, adapted from the sieve
parity toolkit. The upstream namespaces, declarations and proofs are kept
verbatim; only comments, file level resource settings and upstream audit
commands were removed.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/ZArith/AsymptoticThresholds.lean
-/

open scoped BigOperators
open Filter

namespace ZArith

structure PRThresholds (ε : ℝ) (k H : ℕ) : Prop where
  hH4 : 4 ≤ H
  hL100 : 100 ≤ Real.log (H : ℝ)
  hll10 : 10 ≤ Real.log (Real.log (H : ℝ))
  hu100 : 100 ≤ (Real.log (H : ℝ)) ^ (ε / 8)
  hB_ge : 3 * k + 1 ≤ ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊
  hPS_sub_Q1 : 2 * (2 : ℝ) ^ ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊ *
      (Real.log (H : ℝ)) ^ (ε / 8) ≤ (Real.log (H : ℝ)) ^ ((3 : ℝ) / 4)
  hz_lt_W2 : Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4)) <
      ((⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ ^ 2 : ℕ) : ℝ)
  hW2_ge : (H : ℝ) ^ ((1 : ℝ) / 100) ≤ ((⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ ^ 2 : ℕ) : ℝ)
  hlogW2_ge : Real.log (H : ℝ) / 100 ≤ Real.log ((⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ ^ 2 : ℕ) : ℝ)
  hexc : (Real.log (H : ℝ) / (Real.log (H : ℝ)) ^ (ε / 8)) *
      Real.exp (-((Real.log (H : ℝ)) ^ (ε / 8))) ≤ 1
  hsub_cnt : ((3 * k : ℝ) *
      (((⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊ : ℝ) + 1) ^ (3 * k))) ≤
      (Real.log (H : ℝ)) ^ (ε / 8)
  hbrun_tail : 3 * ((3 : ℝ) / 5) ^ (2 * ⌈6 * Real.log (Real.log (H : ℝ))⌉₊) ≤
      3 / (Real.log (H : ℝ)) ^ (6 : ℕ)
  hbrun_err : 2 * (((2 * ⌈6 * Real.log (Real.log (H : ℝ))⌉₊ : ℝ) + 1) *
      (2 * Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4))) ^ (2 * ⌈6 * Real.log (Real.log (H : ℝ))⌉₊)) ≤
      (H : ℝ) ^ ((1 : ℝ) / 100) / (Real.log (H : ℝ)) ^ (6 : ℕ)
  hL_pow_eps : (1 : ℝ) ≤ (Real.log (H : ℝ)) ^ (ε / 8)

private lemma tendsto_log_nat : Tendsto (fun H : ℕ => Real.log (H : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma eventually_pr_bounds (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (hk : 1 ≤ k) :
    ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H ≥ H₀, PRThresholds ε k H := by
  have hlog : Tendsto (fun H : ℕ => Real.log (H : ℝ)) atTop atTop := tendsto_log_nat
  have hloglog : Tendsto (fun H : ℕ => Real.log (Real.log (H : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ∀ᶠ H : ℕ in atTop, 4 ≤ H := eventually_ge_atTop 4
  have h2 : ∀ᶠ H : ℕ in atTop, (100 : ℝ) ≤ Real.log (H : ℝ) :=
    hlog.eventually (eventually_ge_atTop 100)
  have hu_tend : Tendsto (fun H : ℕ => (Real.log (H : ℝ)) ^ (ε / 8)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ε / 8)).comp hlog
  have h3 : ∀ᶠ H : ℕ in atTop, (100 : ℝ) ≤ (Real.log (H : ℝ)) ^ (ε / 8) :=
    hu_tend.eventually (eventually_ge_atTop 100)
  have h4 : ∀ᶠ H : ℕ in atTop,
      3 * k + 1 ≤ ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊ := by
    have hcoeff : 0 < (1 / 2 - ε / 4) / Real.log 2 := div_pos (by linarith) hlog2_pos
    have ht : Tendsto (fun H : ℕ => ((1 / 2 - ε / 4) / Real.log 2) * Real.log (Real.log (H : ℝ)))
        atTop atTop := Tendsto.const_mul_atTop hcoeff hloglog
    filter_upwards [ht.eventually (eventually_ge_atTop ((3 * k + 1 : ℕ) : ℝ))] with H hH
    refine Nat.le_floor ?_
    have heq : (1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2 =
        ((1 / 2 - ε / 4) / Real.log 2) * Real.log (Real.log (H : ℝ)) := by ring
    linarith
  have h5 : ∀ᶠ H : ℕ in atTop,
      2 * (2 : ℝ) ^ ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊ *
        (Real.log (H : ℝ)) ^ (ε / 8) ≤ (Real.log (H : ℝ)) ^ ((3 : ℝ) / 4) := by
    have hpow : Tendsto (fun H : ℕ => (Real.log (H : ℝ)) ^ ((1 : ℝ) / 4 + ε / 8)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < (1 : ℝ) / 4 + ε / 8)).comp hlog
    filter_upwards [h2, hpow.eventually (eventually_ge_atTop 2)] with H hL h2le
    set L := Real.log (H : ℝ)
    have hL_pos : 0 < L := by linarith
    have hB_le : (⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊ : ℝ) ≤
        (1 / 2 - ε / 4) * Real.log L / Real.log 2 :=
      Nat.floor_le (div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) hlog2_pos.le)
    have h2B : (2 : ℝ) ^ ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊ ≤ L ^ (1 / 2 - ε / 4) := by
      calc
        (2 : ℝ) ^ ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊
            = (2 : ℝ) ^ ((⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊ : ℝ)) :=
              (Real.rpow_natCast 2 _).symm
        _ ≤ (2 : ℝ) ^ ((1 / 2 - ε / 4) * Real.log L / Real.log 2) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hB_le
        _ = Real.exp (((1 / 2 - ε / 4) * Real.log L / Real.log 2) * Real.log 2) := by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
        _ = Real.exp ((1 / 2 - ε / 4) * Real.log L) := by
              congr 1; field_simp [hlog2_pos.ne']
        _ = L ^ (1 / 2 - ε / 4) := by
              rw [Real.rpow_def_of_pos hL_pos, mul_comm]
    calc
      2 * (2 : ℝ) ^ ⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊ * L ^ (ε / 8)
          ≤ 2 * L ^ (1 / 2 - ε / 4) * L ^ (ε / 8) := by
            gcongr
      _ = 2 * L ^ (1 / 2 - ε / 8) := by
            rw [mul_assoc, ← Real.rpow_add hL_pos]; congr 2; ring
      _ ≤ L ^ ((1 : ℝ) / 4 + ε / 8) * L ^ (1 / 2 - ε / 8) := by
            gcongr
      _ = L ^ ((3 : ℝ) / 4) := by
            rw [← Real.rpow_add hL_pos]; congr 1; ring
  have h6 : ∀ᶠ H : ℕ in atTop,
      Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4)) <
        ((⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ ^ 2 : ℕ) : ℝ) ∧
      (H : ℝ) ^ ((1 : ℝ) / 100) ≤ ((⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ ^ 2 : ℕ) : ℝ) ∧
      Real.log (H : ℝ) / 100 ≤ Real.log ((⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ ^ 2 : ℕ) : ℝ) := by
    have hH100 : Tendsto (fun H : ℕ => (H : ℝ) ^ ((1 : ℝ) / 100)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop
    have hL14 : Tendsto (fun H : ℕ => (Real.log (H : ℝ)) ^ ((1 : ℝ) / 4)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlog
    filter_upwards [h1, h2, hH100.eventually (eventually_ge_atTop 4),
      hL14.eventually (eventually_ge_atTop 200)] with H hH4 hL100 hHpow hL14_ge
    set L := Real.log (H : ℝ)
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hLpos : 0 < L := by linarith
    have hW_ge : (H : ℝ) ^ ((1 : ℝ) / 100) / 2 ≤ (⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ : ℝ) := by
      have := Nat.sub_one_lt_floor ((H : ℝ) ^ ((1 : ℝ) / 100))
      linarith
    have hW2_ge1 : (H : ℝ) ^ ((1 : ℝ) / 50) / 4 ≤ ((⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ ^ 2 : ℕ) : ℝ) := by
      have hsq : ((H : ℝ) ^ ((1 : ℝ) / 100) / 2) ^ 2 ≤ ((⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hW_ge 2
      have hrp : ((H : ℝ) ^ ((1 : ℝ) / 100)) ^ 2 = (H : ℝ) ^ ((1 : ℝ) / 50) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hHpos.le]; congr 1; norm_num
      have hdiv : ((H : ℝ) ^ ((1 : ℝ) / 100) / 2) ^ 2 = (H : ℝ) ^ ((1 : ℝ) / 50) / 4 := by
        rw [div_pow, hrp]; norm_num
      push_cast
      linarith
    have hW2_ge2 : (H : ℝ) ^ ((1 : ℝ) / 100) ≤ ((⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ ^ 2 : ℕ) : ℝ) := by
      have hmul : (H : ℝ) ^ ((1 : ℝ) / 100) * (H : ℝ) ^ ((1 : ℝ) / 100) = (H : ℝ) ^ ((1 : ℝ) / 50) := by
        rw [← Real.rpow_add hHpos]; congr 1; norm_num
      nlinarith
    have hlogW2 : L / 100 ≤ Real.log ((⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ ^ 2 : ℕ) : ℝ) := by
      have hle := Real.log_le_log (by positivity : 0 < (H : ℝ) ^ ((1 : ℝ) / 100)) hW2_ge2
      rw [Real.log_rpow hHpos] at hle
      linarith
    have hz_lt : Real.exp (L ^ ((3 : ℝ) / 4)) < ((⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ ^ 2 : ℕ) : ℝ) := by
      have hL34 : L ^ ((3 : ℝ) / 4) < L / 100 := by
        have hprod : L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) = L := by
          rw [← Real.rpow_add hLpos]; norm_num
        have hpos34 : 0 < L ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hLpos _
        nlinarith
      calc
        Real.exp (L ^ ((3 : ℝ) / 4)) < Real.exp (L / 100) := Real.exp_lt_exp.mpr hL34
        _ = (H : ℝ) ^ ((1 : ℝ) / 100) := by
              rw [Real.rpow_def_of_pos hHpos]; congr 1; ring
        _ ≤ ((⌊(H : ℝ) ^ ((1 : ℝ) / 100)⌋₊ ^ 2 : ℕ) : ℝ) := hW2_ge2
    exact ⟨hz_lt, hW2_ge2, hlogW2⟩
  have h7 : ∀ᶠ H : ℕ in atTop,
      (Real.log (H : ℝ) / (Real.log (H : ℝ)) ^ (ε / 8)) *
        Real.exp (-((Real.log (H : ℝ)) ^ (ε / 8))) ≤ 1 := by
    have hlim : Tendsto (fun x : ℝ => x ^ (8 / ε) / Real.exp x) atTop (nhds 0) := by
      have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (⌈8 / ε⌉₊)
      refine squeeze_zero_norm' ?_ (by simpa using this)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv, ← Real.exp_neg]
      have hce : (8 / ε : ℝ) ≤ (⌈8 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have hrp : x ^ (8 / ε) ≤ x ^ (⌈8 / ε⌉₊ : ℕ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hx hce
      exact mul_le_mul_of_nonneg_right hrp (Real.exp_pos _).le
    have hcomp : Tendsto (fun H : ℕ => ((Real.log (H : ℝ)) ^ (ε / 8)) ^ (8 / ε) /
        Real.exp ((Real.log (H : ℝ)) ^ (ε / 8))) atTop (nhds 0) :=
      hlim.comp hu_tend
    filter_upwards [h2, h3, hcomp.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))] with H hL hU hle
    set L := Real.log (H : ℝ)
    have hLpos : 0 < L := by linarith
    have hpow : (L ^ (ε / 8)) ^ (8 / ε) = L := by
      rw [← Real.rpow_mul hLpos.le]
      have : (ε / 8) * (8 / ε) = 1 := by field_simp [hε0.ne']
      rw [this, Real.rpow_one]
    rw [hpow, div_eq_mul_inv, ← Real.exp_neg] at hle
    have hdiv : L / L ^ (ε / 8) ≤ L := div_le_self hLpos.le (by linarith)
    calc
      (L / L ^ (ε / 8)) * Real.exp (-(L ^ (ε / 8)))
          ≤ L * Real.exp (-(L ^ (ε / 8))) := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
      _ ≤ 1 := hle
  have h8 : ∀ᶠ H : ℕ in atTop,
      ((3 * k : ℝ) *
        (((⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊ : ℝ) + 1) ^ (3 * k))) ≤
        (Real.log (H : ℝ)) ^ (ε / 8) := by
    have hlo := (isLittleO_log_rpow_atTop (by positivity : 0 < ε / (48 * (k : ℝ)))).bound
      (show (0 : ℝ) < 1 by norm_num)
    have ht : Tendsto (fun H : ℕ => (Real.log (H : ℝ)) ^ (ε / 16)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : 0 < ε / 16)).comp hlog
    filter_upwards [h2, hloglog.eventually (eventually_ge_atTop 2),
      hlog.eventually hlo, ht.eventually (eventually_ge_atTop ((3 * k : ℝ) * (2 / Real.log 2) ^ (3 * k)))] with
      H hL hll hloH htH
    set L := Real.log (H : ℝ)
    have hLpos : 0 < L := by linarith
    have hB_le : (⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊ : ℝ) + 1 ≤
        (2 / Real.log 2) * Real.log L := by
      have hf : (⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊ : ℝ) ≤
          (1 / 2 - ε / 4) * Real.log L / Real.log 2 :=
        Nat.floor_le (div_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - ε / 4) (by linarith : (0 : ℝ) ≤ Real.log L)) hlog2_pos.le)
      have h1 : (1 / 2 - ε / 4) * Real.log L / Real.log 2 ≤ (1 / Real.log 2) * Real.log L := by
        have : (1 / 2 - ε / 4) * Real.log L ≤ 1 * Real.log L := by nlinarith
        exact (div_le_div_of_nonneg_right this hlog2_pos.le).trans_eq (by ring)
      have h2' : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log L := by
        have hlog2_le1 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
        rw [one_div, inv_mul_eq_div, one_le_div hlog2_pos]; linarith
      have hsum2 : (2 / Real.log 2) * Real.log L =
          (1 / Real.log 2) * Real.log L + (1 / Real.log 2) * Real.log L := by ring
      linarith
    have hlogL_le : Real.log L ≤ L ^ (ε / (48 * (k : ℝ))) := by
      simpa [Real.norm_of_nonneg (by linarith : 0 ≤ Real.log L),
        Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _)] using hloH
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hpow_le : (Real.log L) ^ (3 * k) ≤ L ^ (ε / 16) := by
      calc
        (Real.log L) ^ (3 * k) ≤ (L ^ (ε / (48 * (k : ℝ)))) ^ (3 * k) :=
          pow_le_pow_left₀ (by linarith) hlogL_le (3 * k)
        _ = L ^ ((ε / (48 * (k : ℝ))) * (3 * k : ℕ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
        _ = L ^ (ε / 16) := by
          congr 1; push_cast; field_simp [hkpos.ne']; ring
    calc
      (3 * k : ℝ) * (((⌊(1 / 2 - ε / 4) * Real.log L / Real.log 2⌋₊ : ℝ) + 1) ^ (3 * k))
          ≤ (3 * k : ℝ) * (((2 / Real.log 2) * Real.log L) ^ (3 * k)) := by
            gcongr
      _ = ((3 * k : ℝ) * (2 / Real.log 2) ^ (3 * k)) * (Real.log L) ^ (3 * k) := by
            rw [mul_pow]; ring
      _ ≤ L ^ (ε / 16) * L ^ (ε / 16) := by
            gcongr
      _ = L ^ (ε / 8) := by
            rw [← Real.rpow_add hLpos]; congr 1; ring
  have h9 : ∀ᶠ H : ℕ in atTop,
      3 * ((3 : ℝ) / 5) ^ (2 * ⌈6 * Real.log (Real.log (H : ℝ))⌉₊) ≤
        3 / (Real.log (H : ℝ)) ^ (6 : ℕ) := by
    filter_upwards [h2, hloglog.eventually (eventually_ge_atTop 1)] with H hL hll
    set L := Real.log (H : ℝ)
    set r := ⌈6 * Real.log L⌉₊
    have hLpos : 0 < L := by linarith
    have hexp_half : Real.exp ((1 : ℝ) / 2) ≤ 5 / 3 := by
      have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 ≤ (5 / 3 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]
        have h1 : (2 : ℕ) * ((1 : ℝ) / 2) = 1 := by norm_num
        rw [h1]
        have he := Real.exp_one_lt_d9
        linarith
      nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
    have hlog53 : (1 : ℝ) / 2 ≤ Real.log (5 / 3) := by
      have := Real.log_le_log (Real.exp_pos _) hexp_half
      rwa [Real.log_exp] at this
    have hr_ge : 6 * Real.log L ≤ (r : ℝ) := Nat.le_ceil _
    have hexp_arg : (2 * r : ℝ) * Real.log (5 / 3) ≥ 6 * Real.log L := by nlinarith
    have hpow_eq : ((3 : ℝ) / 5) ^ (2 * r) = Real.exp (-(2 * r : ℝ) * Real.log (5 / 3)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]
      congr 1
      have hinv : Real.log ((3 : ℝ) / 5) = -Real.log (5 / 3) := by
        rw [← Real.log_inv]; norm_num
      rw [hinv]; push_cast; ring
    have hle_exp : Real.exp (-(2 * r : ℝ) * Real.log (5 / 3)) ≤ Real.exp (-(6 * Real.log L)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hrhs : Real.exp (-(6 * Real.log L)) = 1 / L ^ (6 : ℕ) := by
      have h6 : 6 * Real.log L = Real.log (L ^ (6 : ℕ)) := by rw [Real.log_pow]; norm_num
      rw [Real.exp_neg, h6, Real.exp_log (pow_pos hLpos 6), one_div]
    rw [hpow_eq, show 3 / L ^ (6 : ℕ) = 3 * (1 / L ^ (6 : ℕ)) by ring]
    exact mul_le_mul_of_nonneg_left (hle_exp.trans_eq hrhs) (by norm_num)
  have h10 : ∀ᶠ H : ℕ in atTop,
      2 * (((2 * ⌈6 * Real.log (Real.log (H : ℝ))⌉₊ : ℝ) + 1) *
        (2 * Real.exp ((Real.log (H : ℝ)) ^ ((3 : ℝ) / 4))) ^ (2 * ⌈6 * Real.log (Real.log (H : ℝ))⌉₊)) ≤
        (H : ℝ) ^ ((1 : ℝ) / 100) / (Real.log (H : ℝ)) ^ (6 : ℕ) := by
    have hlo18 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).bound
      (show (0 : ℝ) < 1 by norm_num)
    have hL18 : Tendsto (fun H : ℕ => (Real.log (H : ℝ)) ^ ((1 : ℝ) / 8)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hlog
    filter_upwards [h1, h2, hloglog.eventually (eventually_ge_atTop 2),
      hlog.eventually hlo18, hL18.eventually (eventually_ge_atTop 10000)] with H hH4 hL100 hll hloH hL18ge
    set L := Real.log (H : ℝ)
    set r := ⌈6 * Real.log L⌉₊
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hLpos : 0 < L := by linarith
    have hr_le : (r : ℝ) ≤ 6 * Real.log L + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have h2r_le : (2 * r : ℝ) ≤ 14 * Real.log L := by linarith
    have hpref : 2 * ((2 * r : ℝ) + 1) ≤ Real.exp (30 * Real.log L) := by
      have := Real.add_one_le_exp (30 * Real.log L)
      linarith
    have hbase : 2 * Real.exp (L ^ ((3 : ℝ) / 4)) ≤ Real.exp (2 * L ^ ((3 : ℝ) / 4)) := by
      have hL34_ge : 2 ≤ L ^ ((3 : ℝ) / 4) := by
        have h1 : (2 : ℝ) ≤ L ^ ((1 : ℝ) / 8) := by linarith
        have h2' : L ^ ((1 : ℝ) / 8) ≤ L ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        linarith
      have h2le : (2 : ℝ) ≤ Real.exp (L ^ ((3 : ℝ) / 4)) := by
        have := Real.add_one_le_exp (L ^ ((3 : ℝ) / 4)); linarith
      calc
        2 * Real.exp (L ^ ((3 : ℝ) / 4))
            ≤ Real.exp (L ^ ((3 : ℝ) / 4)) * Real.exp (L ^ ((3 : ℝ) / 4)) := by gcongr
        _ = Real.exp (2 * L ^ ((3 : ℝ) / 4)) := by rw [← Real.exp_add]; congr 1; ring
    have hpow_bd : (2 * Real.exp (L ^ ((3 : ℝ) / 4))) ^ (2 * r) ≤
        Real.exp (28 * L ^ ((3 : ℝ) / 4) * Real.log L) := by
      calc
        (2 * Real.exp (L ^ ((3 : ℝ) / 4))) ^ (2 * r)
            ≤ (Real.exp (2 * L ^ ((3 : ℝ) / 4))) ^ (2 * r) :=
              pow_le_pow_left₀ (by positivity) hbase (2 * r)
        _ = Real.exp (((2 * r : ℕ) : ℝ) * (2 * L ^ ((3 : ℝ) / 4))) := by
              rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (28 * L ^ ((3 : ℝ) / 4) * Real.log L) := by
              refine Real.exp_le_exp.mpr ?_
              have hnn : 0 ≤ L ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hLpos.le _
              push_cast
              nlinarith
    have hlogL_le : Real.log L ≤ L ^ ((1 : ℝ) / 8) := by
      simpa [Real.norm_of_nonneg (by linarith : 0 ≤ Real.log L),
        Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _)] using hloH
    have hL78 : L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 8) = L ^ ((7 : ℝ) / 8) := by
      rw [← Real.rpow_add hLpos]; congr 1; norm_num
    have hLfull : L ^ ((7 : ℝ) / 8) * L ^ ((1 : ℝ) / 8) = L := by
      rw [← Real.rpow_add hLpos]; norm_num
    have hL18_le78 : L ^ ((1 : ℝ) / 8) ≤ L ^ ((7 : ℝ) / 8) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hpos78 : 0 ≤ L ^ ((7 : ℝ) / 8) := Real.rpow_nonneg hLpos.le _
    have hpos34 : 0 ≤ L ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hLpos.le _
    have hprod_le : L ^ ((3 : ℝ) / 4) * Real.log L ≤ L ^ ((7 : ℝ) / 8) := by
      calc
        L ^ ((3 : ℝ) / 4) * Real.log L ≤ L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_left hlogL_le hpos34
        _ = L ^ ((7 : ℝ) / 8) := hL78
    have hexp_cmp : 30 * Real.log L + 28 * L ^ ((3 : ℝ) / 4) * Real.log L ≤ L / 100 - 6 * Real.log L := by
      have hbig : 10000 * L ^ ((7 : ℝ) / 8) ≤ L := by nlinarith
      linarith
    have hrhs_eq : (H : ℝ) ^ ((1 : ℝ) / 100) / L ^ (6 : ℕ) = Real.exp (L / 100 - 6 * Real.log L) := by
      have h6 : (6 : ℝ) * Real.log L = Real.log (L ^ (6 : ℕ)) := by rw [Real.log_pow]; norm_num
      rw [Real.rpow_def_of_pos hHpos, Real.exp_sub, h6, Real.exp_log (pow_pos hLpos 6)]
      congr 1; dsimp only [L]; ring_nf
    calc
      2 * (((2 * r : ℝ) + 1) * (2 * Real.exp (L ^ ((3 : ℝ) / 4))) ^ (2 * r))
          = (2 * ((2 * r : ℝ) + 1)) * (2 * Real.exp (L ^ ((3 : ℝ) / 4))) ^ (2 * r) := by ring
      _ ≤ Real.exp (30 * Real.log L) * Real.exp (28 * L ^ ((3 : ℝ) / 4) * Real.log L) := by gcongr
      _ = Real.exp (30 * Real.log L + 28 * L ^ ((3 : ℝ) / 4) * Real.log L) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (L / 100 - 6 * Real.log L) := Real.exp_le_exp.mpr hexp_cmp
      _ = (H : ℝ) ^ ((1 : ℝ) / 100) / L ^ (6 : ℕ) := hrhs_eq.symm
  have hall : ∀ᶠ H : ℕ in atTop, PRThresholds ε k H := by
    filter_upwards [h1, h2, hloglog.eventually (eventually_ge_atTop 10), h3, h4, h5, h6, h7, h8, h9, h10] with
      H hH4 hL100 hll10 hu100 hB hPS ⟨hz, hW2, hlogW2⟩ hexc hsub hbt hbe
    exact ⟨hH4, hL100, hll10, hu100, hB, hPS, hz, hW2, hlogW2, hexc, hsub, hbt, hbe, by linarith⟩
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N₀, hN₀⟩ := hall
  exact ⟨max N₀ 4, le_max_right _ _, fun H hH => hN₀ H ((le_max_left _ _).trans hH)⟩

end ZArith
