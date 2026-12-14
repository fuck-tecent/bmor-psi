import Conjectures.Goldbach.Anon03Single.AsIDefs

/-!
Finite convolution truncation. Reversing the two positive indices gives
the sums up to min W (U / m) and U / m for every complementary factor m.
-/

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
noncomputable section
namespace ASingle.TI

private def roughPrefix (z Y : ℕ) : ℝ := ∑ d ∈ rough z Y 1, (moebius d : ℝ)

private def roughFloor (z W U : ℕ) : ℝ :=
  ∑ d ∈ rough z W 1, (moebius d : ℝ) * ((U / d : ℕ) : ℝ)

private lemma roughFloor_error (z W U : ℕ) :
    |(U : ℝ) * roughD z W 1 - roughFloor z W U| ≤ W := by
  unfold roughD roughFloor
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ rough z W 1, (1 : ℝ) := by
      refine sum_le_sum fun d _ => ?_
      rw [← mul_div_assoc, mul_comm (U : ℝ), mul_div_assoc, ← mul_sub, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr Nat.cast_div_le)]
      have hf := Nat.lt_floor_add_one ((U : ℝ) / d)
      rw [Nat.floor_div_eq_div] at hf
      have hm : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
      refine (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr Nat.cast_div_le)).trans ?_
      rw [one_mul]
      linarith only [hf]
    _ ≤ (W : ℝ) := by
      have hc : (rough z W 1).card ≤ W := by
        refine (card_filter_le _ _).trans_eq ?_
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      simpa only [sum_const, nsmul_eq_mul, mul_one] using (Nat.cast_le (α := ℝ)).mpr hc

private lemma roughFloor_eq (z W U : ℕ) :
    roughFloor z W U = ∑ m ∈ Icc 1 U, roughPrefix z (min W (U / m)) := by
  calc
    _ = ∑ d ∈ rough z W 1, ∑ m ∈ Icc 1 U, if d*m ≤ U then (moebius d : ℝ) else 0 := by
      unfold roughFloor
      refine sum_congr rfl fun d hd => ?_
      have hd1 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
      have ht : (Icc 1 U).filter (fun m => d*m ≤ U) = Icc 1 (U / d) := by
        ext m
        rw [mem_filter, mem_Icc, mem_Icc, mul_comm d, ← Nat.le_div_iff_mul_le hd1]
        have := Nat.div_le_self U d
        omega
      rw [← sum_filter, ht, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_comm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun m hm => ?_
      have hm1 : 0 < m := (mem_Icc.mp hm).1
      have ht : (rough z W 1).filter (fun d => d*m ≤ U) = rough z (min W (U / m)) 1 := by
        ext d
        simp only [rough, mem_filter, mem_Icc, le_min_iff, Nat.le_div_iff_mul_le hm1]
        tauto
      rw [← sum_filter, ht, roughPrefix]

private lemma roughFloor_tail {z W U : ℕ} (hW : 1 ≤ W) (hWU : W ≤ U)
    {D : ℝ} (hD : 0 < D)
    (hp : ∀ Y : ℕ, W ≤ Y → Y ≤ U → |roughPrefix z Y| ≤ (Y:ℝ)/D) :
    |roughFloor z W U - roughFloor z U U| ≤ 2 * (U:ℝ) * Lg U / D := by
  rw [roughFloor_eq, roughFloor_eq, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ m ∈ Icc 1 U, (2 * (U:ℝ) / D) * (1 / (m:ℝ)) := by
      refine sum_le_sum fun m _ => ?_
      have hu := Nat.div_le_self U m
      rw [min_eq_right hu]
      rcases le_total W (U/m) with hm | hm
      · rw [min_eq_left hm]
        have hwm : (W : ℝ) ≤ ((U/m:ℕ):ℝ) := by exact_mod_cast hm
        calc
          _ ≤ |roughPrefix z W| + |roughPrefix z (U/m)| := abs_sub _ _
          _ ≤ (W:ℝ)/D + ((U/m:ℕ):ℝ)/D := add_le_add (hp W le_rfl hWU) (hp _ hm hu)
          _ ≤ ((U:ℝ)/m)/D + ((U:ℝ)/m)/D := by
            have hdiv : ((U/m:ℕ):ℝ) ≤ (U:ℝ)/m := Nat.cast_div_le
            exact add_le_add (div_le_div_of_nonneg_right (hwm.trans hdiv) hD.le)
              (div_le_div_of_nonneg_right hdiv hD.le)
          _ = _ := by ring
      · rw [min_eq_right hm, sub_self, abs_zero]
        positivity
    _ ≤ 2 * (U:ℝ) * Lg U / D := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (ChowlaCore.harmonic_sum_le U (hW.trans hWU))
        (by positivity : 0 ≤ 2 * (U:ℝ) / D)).trans_eq ?_
      unfold Lg
      ring

lemma rough_trunc {z W U : ℕ} (hW : 1 ≤ W) (hWU : W ≤ U) {D : ℝ} (hD : 0 < D)
    (hp : ∀ Y : ℕ, W ≤ Y → Y ≤ U → |∑ d ∈ rough z Y 1, (moebius d : ℝ)| ≤ (Y:ℝ)/D) :
    (U:ℝ) * |roughD z W 1| ≤ (W:ℝ) +
      |∑ d ∈ rough z U 1, (moebius d : ℝ) * ((U/d : ℕ):ℝ)| + 2 * (U:ℝ) * Lg U / D := by
  have h₁ := (abs_sub_abs_le_abs_sub ((U:ℝ)*roughD z W 1) (roughFloor z W U)).trans
    (roughFloor_error z W U)
  have h₂ := (abs_sub_abs_le_abs_sub (roughFloor z W U) (roughFloor z U U)).trans
    (roughFloor_tail (z := z) hW hWU hD hp)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg U)] at h₁
  change _ ≤ (W:ℝ) + |roughFloor z U U| + 2 * (U:ℝ) * Lg U / D
  linarith only [h₁, h₂]

end ASingle.TI
end
