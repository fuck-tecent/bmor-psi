import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.IntegerRounding

/-
SPDX-License-Identifier: Apache-2.0
Goldbach proof of the reciprocal-square integral bound for one fixed-point segment.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificate.lean
-/

namespace Landau.Port

theorem scaledSub_eq_max (m n : ℕ) :
    ((m - n : ℕ) : ℝ) / scale =
      max 0 ((m : ℝ) / scale - (n : ℝ) / scale) := by
  have hs : (0 : ℝ) < scale := by norm_num [scale]
  by_cases h : n ≤ m
  · have hcast : (n : ℝ) ≤ m := by exact_mod_cast h
    rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (div_le_div_of_nonneg_right hcast hs.le)),
      sub_div]
  · have hle : m ≤ n := by omega
    have hcast : (m : ℝ) ≤ n := by exact_mod_cast hle
    rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero, zero_div,
      max_eq_left (sub_nonpos.mpr (div_le_div_of_nonneg_right hcast hs.le))]

theorem integral_inv_sq_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, (x ^ 2)⁻¹) = a⁻¹ - b⁻¹ := by
  have hne (x : ℝ) (hx : x ∈ Set.uIcc a b) : x ≠ 0 := by
    rw [Set.uIcc_of_le hab] at hx
    exact (ha.trans_le hx.1).ne'
  have hd (x : ℝ) (hx : x ∈ Set.uIcc a b) :
      HasDerivAt (-(fun y : ℝ => y⁻¹)) ((x ^ 2)⁻¹) x := by
    simpa only [neg_neg] using (hasDerivAt_inv (hne x hx)).neg
  have hc : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.uIcc a b) :=
    (continuous_id.pow 2).continuousOn.inv₀ (fun x hx => pow_ne_zero _ (hne x hx))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  change -b⁻¹ - (-a⁻¹) = a⁻¹ - b⁻¹
  ring

theorem weightedReciprocalCell_le (d l r w : ℕ) (hd : 0 < d) (hl : 0 < l) (hr : l ≤ r) :
    ((mulDown (floorScaled d l - ceilScaled d r) w : ℕ) : ℝ) / scale ≤
      ∫ x in ((l : ℝ) / d)..((r : ℝ) / d), ((w : ℝ) / scale) * (x ^ 2)⁻¹ := by
  have hrpos := hl.trans_le hr
  have hfloor : (floorScaled d l : ℝ) / scale ≤ (d : ℝ) / l := by
    have hq := (Rat.cast_le (K := ℝ)).2 (floorScaled_spec d l hl)
    simpa only [Rat.cast_div, Rat.cast_natCast] using hq
  have hceil : (d : ℝ) / r ≤ (ceilScaled d r : ℝ) / scale := by
    have hq := (Rat.cast_le (K := ℝ)).2 (ceilScaled_spec d r hrpos)
    simpa only [Rat.cast_div, Rat.cast_natCast] using hq
  have hr' : (l : ℝ) ≤ r := by exact_mod_cast hr
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hi := integral_inv_sq_eq (div_pos hl' hd')
    (div_le_div_of_nonneg_right hr' hd'.le)
  have hnonneg : 0 ≤ (d : ℝ) / l - (d : ℝ) / r := by
    apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_left hd'.le hl' hr'
  have hbound : ((floorScaled d l - ceilScaled d r : ℕ) : ℝ) / scale
      ≤ (d : ℝ) / l - (d : ℝ) / r := by
    rw [scaledSub_eq_max]
    exact max_le hnonneg (sub_le_sub hfloor hceil)
  have hmul : ((mulDown (floorScaled d l - ceilScaled d r) w : ℕ) : ℝ) / scale ≤
      (((floorScaled d l - ceilScaled d r : ℕ) : ℝ) / scale) * ((w : ℝ) / scale) := by
    have hq := (Rat.cast_le (K := ℝ)).2 (mulDown_spec (floorScaled d l - ceilScaled d r) w)
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_mul] using hq
  rw [intervalIntegral.integral_const_mul, hi, inv_div, inv_div, mul_comm]
  exact hmul.trans (mul_le_mul_of_nonneg_right hbound (by positivity))

end Landau.Port
