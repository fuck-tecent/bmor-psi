import Conjectures.Goldbach.Anon13Eventual.ApQDefs

namespace AP.Q

theorem sg_zero : sg 0 = 0 := by simp [sg]

theorem sg_one : sg 1 = 1 := by simp [sg]

theorem sg_cases (x : ℝ) : sg x = -1 ∨ sg x = 0 ∨ sg x = 1 := by
  unfold sg
  split_ifs <;> simp

theorem sg_eq_zero (x : ℝ) : sg x = 0 ↔ x = 0 := by
  unfold sg
  split_ifs <;> simp_all

private theorem sign_pos {x : ℝ} (hx : 0 < x) : sg x = 1 := by
  simp [sg, hx, hx.ne']

private theorem sign_neg {x : ℝ} (hx : x < 0) : sg x = -1 := by
  simp [sg, hx.not_gt, hx.ne]

theorem sg_neg (x : ℝ) : sg (-x) = -sg x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [sign_pos (neg_pos.mpr hx), sign_neg hx, neg_neg]
  · simp [sg_zero]
  · rw [sign_neg (neg_lt_zero.mpr hx), sign_pos hx]

theorem sg_mul (x y : ℝ) : sg (x*y) = sg x * sg y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [sign_pos (mul_pos_of_neg_of_neg hx hy), sign_neg hx, sign_neg hy]
      norm_num
    · simp [sg_zero]
    · rw [sign_neg (mul_neg_of_neg_of_pos hx hy), sign_neg hx, sign_pos hy, mul_one]
  · simp [sg_zero]
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [sign_neg (mul_neg_of_pos_of_neg hx hy), sign_pos hx, sign_neg hy, one_mul]
    · simp [sg_zero]
    · rw [sign_pos (mul_pos hx hy), sign_pos hx, sign_pos hy, one_mul]

end AP.Q
