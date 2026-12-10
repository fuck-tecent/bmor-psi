import Mathlib

namespace KcSameLargest

/-- The form of (G1♯) used in Appendix C.5. -/
def StrongAt (Y α : ℝ) : Prop :=
  ∀ q : ℤ, q ≠ 0 → |(q : ℝ)| ≤ Y ^ (49 / 100 : ℝ) →
    ∀ n : ℤ, Y ^ (-51 / 100 : ℝ) < |(q : ℝ) * α - n|

theorem strongAt_of_round (Y α : ℝ)
    (h : ∀ q : ℤ, 1 ≤ q → (q : ℝ) ≤ Y ^ (49 / 100 : ℝ) →
      Y ^ (-51 / 100 : ℝ) < |(q : ℝ) * α - (round ((q : ℝ) * α) : ℝ)|) :
    StrongAt Y α := by
  intro q hq hqY n
  by_cases hpos : 0 < q
  · rw [abs_of_pos (by exact_mod_cast hpos : (0 : ℝ) < q)] at hqY
    exact (h q (by omega) hqY).trans_le (round_le ((q : ℝ) * α) n)
  · have hneg : q < 0 := by omega
    rw [abs_of_neg (by exact_mod_cast hneg : (q : ℝ) < 0)] at hqY
    have htest := (h (-q) (by omega) (by simpa using hqY)).trans_le
      (round_le ((-q : ℤ) * α) (-n))
    push_cast at htest
    convert htest using 1
    rw [show -(q : ℝ) * α - -(n : ℝ) = -((q : ℝ) * α - n) by ring, abs_neg]

/-- A short nonzero second coordinate forces `τ` away from one. -/
theorem sep_from_one (Y φ : ℝ) (e : ℕ) (he : 0 < e) (u j : ℤ) (hu : u ≠ 0)
    (huY : |(u : ℝ)| ≤ Y ^ (49 / 100 : ℝ))
    (hstrong : StrongAt Y ((e : ℝ) * φ)) :
    Y ^ (-51 / 100 : ℝ) / e < |(j : ℝ) + (u : ℝ) * φ - 1| := by
  have heR : 0 < (e : ℝ) := Nat.cast_pos.mpr he
  apply (div_lt_iff₀ heR).mpr
  have htest := hstrong u hu huY ((e : ℤ) * (1 - j))
  push_cast at htest
  convert htest using 1
  rw [show (u : ℝ) * ((e : ℝ) * φ) - (e : ℝ) * (1 - (j : ℝ)) =
      ((j : ℝ) + (u : ℝ) * φ - 1) * (e : ℝ) by ring, abs_mul, abs_of_pos heR]

/-- The ratio in (C.27) for large second coordinate. -/
theorem gcd_ratio_of_large (Y φ : ℝ) (hY : 1 ≤ Y) (e : ℕ) (he : 0 < e)
    (u j : ℤ) (hu : u ≠ 0) (hlarge : (e : ℝ) * Y ^ (17 / 20 : ℝ) < |(u : ℝ)|)
    (hτ : (1 : ℝ) / 16 ≤ (j : ℝ) + (u : ℝ) * φ ∧ (j : ℝ) + (u : ℝ) * φ ≤ 16)
    (hstrong : StrongAt Y ((e : ℝ) * φ)) :
    (Int.gcd u (j - 1) : ℝ) / |(u : ℝ)| ≤ 16 * Y ^ (-1 / 10 : ℝ) := by
  let m := Int.gcd u (j - 1)
  have hm : 0 < m := Int.gcd_pos_of_ne_zero_left _ hu
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have heR : 0 < (e : ℝ) := Nat.cast_pos.mpr he
  have hy0 : 0 < Y := zero_lt_one.trans_le hY
  let q := u / (m : ℤ)
  have hqRel : q * (m : ℤ) = u := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have hq : q ≠ 0 := by intro hz; exact hu (by simpa [hz] using hqRel.symm)
  have hqR : (q : ℝ) * m = (u : ℝ) := by exact_mod_cast hqRel
  have hqabs : |(q : ℝ)| * m = |(u : ℝ)| := by
    rw [← hqR, abs_mul, abs_of_pos hmR]
  change (m : ℝ) / |(u : ℝ)| ≤ _
  by_cases hqLarge : Y ^ (1 / 10 : ℝ) < |(q : ℝ)|
  · have hQ : (m : ℝ) / |(u : ℝ)| = 1 / |(q : ℝ)| := by rw [← hqabs]; field_simp
    rw [hQ]
    have hle := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hy0 (1 / 10)) hqLarge.le
    have heq : 1 / Y ^ (1 / 10 : ℝ) = Y ^ (-1 / 10 : ℝ) := by
      rw [show (-1 / 10 : ℝ) = -(1 / 10 : ℝ) by ring, Real.rpow_neg hy0.le, one_div]
    exact (hle.trans_eq heq).trans (by nlinarith [Real.rpow_nonneg hy0.le (-1 / 10)])
  · have hqSmall : |(q : ℝ)| ≤ Y ^ (49 / 100 : ℝ) :=
      (le_of_not_gt hqLarge).trans (Real.rpow_le_rpow_of_exponent_le hY (by norm_num))
    let a := (e : ℤ) * ((1 - j) / (m : ℤ))
    have hd : (m : ℤ) ∣ 1 - j := by
      simpa only [neg_sub] using (Int.gcd_dvd_right u (j - 1)).neg_right
    have haRel : a * (m : ℤ) = (e : ℤ) * (1 - j) := by
      dsimp [a]
      rw [mul_assoc, Int.ediv_mul_cancel hd]
    have haR : (a : ℝ) * m = (e : ℝ) * (1 - (j : ℝ)) := by exact_mod_cast haRel
    have htest := hstrong q hq hqSmall a
    have hidentity : ((q : ℝ) * ((e : ℝ) * φ) - (a : ℝ)) * m =
        ((j : ℝ) + (u : ℝ) * φ - 1) * (e : ℝ) := by
      linear_combination (e : ℝ) * φ * hqR - haR
    have hAbsEq : |(q : ℝ) * ((e : ℝ) * φ) - (a : ℝ)| * m =
        |(j : ℝ) + (u : ℝ) * φ - 1| * (e : ℝ) := by
      rw [← abs_of_pos hmR, ← abs_mul, hidentity, abs_mul, abs_of_pos heR]
    have hτabs : |(j : ℝ) + (u : ℝ) * φ - 1| ≤ 16 :=
      abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hbound : Y ^ (-51 / 100 : ℝ) * (m : ℝ) ≤ 16 * (e : ℝ) :=
      ((mul_le_mul_of_nonneg_right htest.le hmR.le).trans_eq hAbsEq).trans
        (mul_le_mul_of_nonneg_right hτabs heR.le)
    have hp : Y ^ (-51 / 100 : ℝ) * Y ^ (51 / 100 : ℝ) = 1 := by
      rw [← Real.rpow_add hy0]
      norm_num
    have hmSize : (m : ℝ) ≤ 16 * (e : ℝ) * Y ^ (51 / 100 : ℝ) := by
      calc
        (m : ℝ) = (Y ^ (-51 / 100 : ℝ) * (m : ℝ)) * Y ^ (51 / 100 : ℝ) := by
          calc _ = (m : ℝ) * (Y ^ (-51 / 100 : ℝ) * Y ^ (51 / 100 : ℝ)) := by rw [hp, mul_one]
            _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hbound (by positivity)
    calc
      _ ≤ (16 * (e : ℝ) * Y ^ (51 / 100 : ℝ)) / ((e : ℝ) * Y ^ (17 / 20 : ℝ)) :=
        div_le_div_of_nonneg_right hmSize (by positivity) |>.trans' 
          (div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) hlarge.le)
      _ = 16 * Y ^ (-17 / 50 : ℝ) := by
        calc _ = 16 * (Y ^ (51 / 100 : ℝ) / Y ^ (17 / 20 : ℝ)) := by field_simp
          _ = _ := by rw [← Real.rpow_sub hy0]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hY (by norm_num)) (by norm_num)

end KcSameLargest
