import Mathlib

namespace Landau

theorem pointwise_of_dyadic_exponents (m : ℕ) {x n : ℝ}
    (hm : (m : ℝ) * (1 / 10000) = 1323 / 1000)
    (hx : (2 : ℝ) ^ m < x) (hn : 0 ≤ n) (hnx : n ≤ 2 * x) :
    n ^ (1323 / 1000 : ℝ) < x ^ (13231 / 10000 : ℝ) := by
  have hxpos : 0 < x := (pow_pos (by norm_num : (0 : ℝ) < 2) m).trans hx
  have hgap : (2 : ℝ) ^ (1323 / 1000 : ℝ) < x ^ (1 / 10000 : ℝ) := by
    rw [← hm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    exact Real.rpow_lt_rpow (pow_nonneg (by norm_num) m) hx (by norm_num)
  calc
    n ^ (1323 / 1000 : ℝ) ≤ (2 * x) ^ (1323 / 1000 : ℝ) :=
      Real.rpow_le_rpow hn hnx (by norm_num)
    _ = 2 ^ (1323 / 1000 : ℝ) * x ^ (1323 / 1000 : ℝ) :=
      Real.mul_rpow (by norm_num) hxpos.le
    _ < x ^ (1 / 10000 : ℝ) * x ^ (1323 / 1000 : ℝ) :=
      mul_lt_mul_of_pos_right hgap (Real.rpow_pos_of_pos hxpos _)
    _ = x ^ (13231 / 10000 : ℝ) := by
      rw [← Real.rpow_add hxpos]
      congr 1
      norm_num

end Landau
