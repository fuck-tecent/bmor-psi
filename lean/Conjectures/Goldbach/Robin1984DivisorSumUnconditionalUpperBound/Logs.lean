import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Packets

section
/-
Copyright (c) 2026 Jonas Whidden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonas Whidden
-/




namespace Rat

/-- The first `N` terms of the atanh-series lower bound for `log q`. -/
def logSeriesLower (q : Rat) (N : Nat) : Rat :=
  2 * Finset.sum (Finset.range N)
    (fun i => ((q - 1) / (q + 1)) ^ (2 * i + 1) / (2 * i + 1 : Nat))

/-- The atanh-series lower bound plus a geometric majorant for its tail. -/
def logSeriesUpper (q : Rat) (N : Nat) : Rat :=
  logSeriesLower q N +
    2 * ((q - 1) / (q + 1)) ^ (2 * N + 1) /
      (1 - ((q - 1) / (q + 1)) ^ 2)

/-- The rational lower certificate is at most the real logarithm. -/
theorem logSeriesLower_le_log {q : Rat} (hq : 1 ≤ q) (N : Nat) :
    (logSeriesLower q N : Real) ≤ Real.log (q : Real) := by
  have hqR : (1 : Real) ≤ q := by exact_mod_cast hq
  have hDen : (0 : Real) < (q : Real) + 1 := by linarith
  have hz0 : (0 : Real) ≤ ((q : Real) - 1) / ((q : Real) + 1) :=
    div_nonneg (by linarith) hDen.le
  have hz1 : ((q : Real) - 1) / ((q : Real) + 1) < 1 := by
    apply (div_lt_one hDen).mpr
    linarith
  have hRatio :
      (1 + ((q : Real) - 1) / ((q : Real) + 1)) /
        (1 - ((q : Real) - 1) / ((q : Real) + 1)) = (q : Real) := by
    field_simp
    ring
  have h := Real.sum_range_le_log_div hz0 hz1 N
  rw [hRatio] at h
  unfold logSeriesLower
  push_cast
  linarith

/-- The real logarithm is at most the rational upper certificate. -/
theorem log_le_logSeriesUpper {q : Rat} (hq : 1 ≤ q) (N : Nat) :
    Real.log (q : Real) ≤ (logSeriesUpper q N : Real) := by
  have hqR : (1 : Real) ≤ q := by exact_mod_cast hq
  have hDen : (0 : Real) < (q : Real) + 1 := by linarith
  have hz0 : (0 : Real) ≤ ((q : Real) - 1) / ((q : Real) + 1) :=
    div_nonneg (by linarith) hDen.le
  have hz1 : ((q : Real) - 1) / ((q : Real) + 1) < 1 := by
    apply (div_lt_one hDen).mpr
    linarith
  have hRatio :
      (1 + ((q : Real) - 1) / ((q : Real) + 1)) /
        (1 - ((q : Real) - 1) / ((q : Real) + 1)) = (q : Real) := by
    field_simp
    ring
  have h := Real.log_div_le_sum_range_add hz0 hz1 N
  rw [hRatio] at h
  unfold logSeriesUpper logSeriesLower
  push_cast
  rw [mul_div_assoc]
  linarith

end Rat
end
section
namespace Robin1984

/-- Compatibility alias for the generic rational logarithm lower bound. -/
abbrev robinLogLower : Rat -> Nat -> Rat := Rat.logSeriesLower

/-- Compatibility alias for the generic rational logarithm upper bound. -/
abbrev robinLogUpper : Rat -> Nat -> Rat := Rat.logSeriesUpper

/-- Compatibility theorem for the generic rational lower certificate. -/
theorem robinLogLower_le_log {q : Rat} (hq : 1 <= q) (N : Nat) :
    (robinLogLower q N : Real) <= Real.log (q : Real) :=
  Rat.logSeriesLower_le_log hq N

/-- Compatibility theorem for the generic rational upper certificate. -/
theorem log_le_robinLogUpper {q : Rat} (hq : 1 <= q) (N : Nat) :
    Real.log (q : Real) <= (robinLogUpper q N : Real) :=
  Rat.log_le_logSeriesUpper hq N

theorem robin_log_two_precise_bounds :
    And ((693147180559945309 / 1000000000000000000 : Real) <= Real.log 2)
      (Real.log 2 <= (693147180559945310 / 1000000000000000000 : Real)) := by
  have hLow := robinLogLower_le_log (q := 2) (by norm_num) 20
  have hHigh := log_le_robinLogUpper (q := 2) (by norm_num) 20
  norm_num [robinLogLower, robinLogUpper, Rat.logSeriesLower,
    Rat.logSeriesUpper, Finset.sum_range_succ] at hLow hHigh
  constructor <;> linarith

theorem robin_log_bounds_of_dyadic_bracket
    {x : Real} {q r : Rat} (k N : Nat)
    (hq : 1 <= q) (hr : 1 <= r)
    (hLower : (2 : Real)^k * (q : Real) <= x)
    (hUpper : x <= (2 : Real)^k * (r : Real)) :
    And
      ((k : Real) * (693147180559945309 / 1000000000000000000) +
        (robinLogLower q N : Real) <= Real.log x)
      (Real.log x <=
        (k : Real) * (693147180559945310 / 1000000000000000000) +
          (robinLogUpper r N : Real)) := by
  have hqR : (0 : Real) < (q : Real) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : Rat) < 1) hq)
  have hrR : (0 : Real) < (r : Real) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : Rat) < 1) hr)
  have hBase : (0 : Real) < (2 : Real)^k := pow_pos (by norm_num) k
  have hx : 0 < x := (mul_pos hBase hqR).trans_le hLower
  have hL := Real.log_le_log (mul_pos hBase hqR) hLower
  have hU := Real.log_le_log hx hUpper
  rw [Real.log_mul hBase.ne' hqR.ne', Real.log_pow] at hL
  rw [Real.log_mul hBase.ne' hrR.ne', Real.log_pow] at hU
  have hTwoL := mul_le_mul_of_nonneg_left robin_log_two_precise_bounds.1
    (Nat.cast_nonneg k : (0 : Real) <= k)
  have hTwoU := mul_le_mul_of_nonneg_left robin_log_two_precise_bounds.2
    (Nat.cast_nonneg k : (0 : Real) <= k)
  constructor <;>
    linarith [robinLogLower_le_log hq N, log_le_robinLogUpper hr N]

end Robin1984
end
