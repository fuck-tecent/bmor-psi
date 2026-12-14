import Mathlib
namespace StrictTriple

private lemma maxBound {a b c : ℝ} (u : ℝ) (ha : a ≤ b) (hc : b ≤ c) :
    b*u ≤ max (a*u) (c*u) := by
  rcases le_total u 0 with neg|pos
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_right ha neg)
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_right hc pos)

theorem first :
    let s : ℝ := 1 - Real.log 2
    ∀ W J₀ J₁ J₂ : ℤ, 0 < W →
      let m : ℤ := 1000000000
      let l : ℤ := 306852819
      let u : ℤ := 306852820
      let R : ℤ := m^2 * J₀ + max (l * m * J₁) (u * m * J₁) +
        max (l^2 * J₂) (u^2 * J₂)
      10000000 * R < 690171 * 144 * W * m^2 →
        ((J₀ : ℝ) + (J₁ : ℝ) * s + (J₂ : ℝ) * s^2) / (144 * (W : ℝ)) < 690171 / 10000000 := by
  intro s W J₀ J₁ J₂ hw m l u R h
  have ls : (306852819:ℝ) ≤ 1000000000*s := by dsimp [s]; linarith [Real.log_two_lt_d9]
  have us : 1000000000*s ≤ (306852820:ℝ) := by dsimp [s]; linarith [Real.log_two_gt_d9]
  have lin := maxBound (J₁:ℝ) (mul_le_mul_of_nonneg_right ls (by norm_num : (0:ℝ) ≤ 1000000000))
    (mul_le_mul_of_nonneg_right us (by norm_num))
  have quad := maxBound (J₂:ℝ) (pow_le_pow_left₀ (by norm_num) ls 2)
    (pow_le_pow_left₀ (by linarith) us 2)
  have cast : (10000000:ℝ) * (R:ℝ) < 690171 * 144 * (W:ℝ) * (m:ℝ)^2 := by exact_mod_cast h
  unfold R l m u at cast
  push_cast at cast
  rw [div_lt_iff₀ (by positivity)]
  norm_num only at lin quad
  linarith only [lin,quad,cast]

end StrictTriple
