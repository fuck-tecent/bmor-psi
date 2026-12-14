import Mathlib

theorem Conjectures.Goldbach.AlgfCubicZcbrtTwoPosNormAndUnit : (by
  classical
  exact (∀ a b c : ℤ, ¬ (a = 0 ∧ b = 0 ∧ c = 0) →
      ((0 : ℝ) < (a : ℝ) + (b : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 3) + (c : ℝ) * (4 : ℝ) ^ ((1 : ℝ) / 3) ↔
        0 < a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c)) ∧
    IsUnit (Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ 3 - 2} : Set (Polynomial ℤ)))
      (1 + Polynomial.X + Polynomial.X ^ 2))) := by
  constructor
  · intro a b c habc
    let t := (2 : ℝ) ^ ((1 : ℝ) / 3)
    let u := (4 : ℝ) ^ ((1 : ℝ) / 3)
    have ht : Irrational t := by
      unfold t
      norm_num1
    have hu : Irrational u := by
      unfold u
      norm_num1
    have ht3 : t ^ 3 = 2 := by
      unfold t
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hu3 : u ^ 3 = 4 := by
      unfold u
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    have htu : t * u = 2 := by
      have hu2 : u = t * t := by
        unfold u t
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2),
          show (2 : ℝ) * 2 = 4 by norm_num]
      rw [hu2, ← ht3]
      ring
    let d := ((a : ℝ) - b * t) ^ 2 + ((a : ℝ) - c * u) ^ 2 +
      ((b : ℝ) * t - c * u) ^ 2
    have hd : 0 < d := by
      have hne : (a : ℝ) ≠ b * t ∨ (a : ℝ) ≠ c * u := by
        by_contra! heq
        have hb : b = 0 := by
          by_contra hb
          exact (ht.intCast_mul hb).ne_int a heq.1.symm
        have hc : c = 0 := by
          by_contra hc
          exact (hu.intCast_mul hc).ne_int a heq.2.symm
        exact habc ⟨by simpa [hb] using heq.1, hb, hc⟩
      unfold d
      refine add_pos_of_pos_of_nonneg ?_ (sq_nonneg _)
      rcases hne with h | h
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
    have hid : ((a : ℝ) + b * t + c * u) * d =
        2 * ((a : ℝ) ^ 3 + 2 * (b : ℝ) ^ 3 + 4 * (c : ℝ) ^ 3 - 6 * a * b * c) := by
      unfold d
      calc
        _ = 2 * ((a : ℝ) ^ 3 + ((b : ℝ) * t) ^ 3 + ((c : ℝ) * u) ^ 3 -
              3 * a * b * c * (t * u)) := by ring
        _ = _ := by
          rw [mul_pow, mul_pow, ht3, hu3, htu]
          ring
    calc
      _ ↔ 0 < ((a : ℝ) + b * t + c * u) * d := (mul_pos_iff_of_pos_right hd).symm
      _ ↔ 0 < (a : ℝ) ^ 3 + 2 * (b : ℝ) ^ 3 + 4 * (c : ℝ) ^ 3 - 6 * a * b * c := by
        rw [hid, mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2)]
      _ ↔ _ := by norm_cast
  · let I := Ideal.span ({Polynomial.X ^ 3 - 2} : Set (Polynomial ℤ))
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk I (Polynomial.X - 1), ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), ← sub_eq_zero, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    have he : (1 + Polynomial.X + Polynomial.X ^ 2) * (Polynomial.X - 1) - 1 =
        (Polynomial.X ^ 3 - 2 : Polynomial ℤ) := by ring
    rw [he]
    exact Ideal.subset_span (Set.mem_singleton _)
