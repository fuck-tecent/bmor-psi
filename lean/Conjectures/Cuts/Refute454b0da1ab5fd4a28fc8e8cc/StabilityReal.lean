import Mathlib

/-! Real-variable estimates for the two choices in Fourier stability. -/

namespace TFI.Stability

theorem absorb {A F V m H W Q : ℝ}
    (hQ : 3 ≤ Q) (ha : 0 ≤ A) (hm : m ≤ A)
    (hw : W ^ 2 ≤ Q ^ 2 * m * A)
    (h : A ^ 2 + Q ^ 2 * H ^ 2 - 2 * W * H ≤
      V + 3 * H ^ 2 + F + 2 * A * H) :
    A ^ 2 ≤ V + F + m * A + 12 * (A ^ 2 / Q) := by
  have hp : 0 < Q := by linarith
  have hp' : 0 < Q ^ 2 - 3 := by nlinarith
  have hma : m * A ≤ A ^ 2 := by nlinarith
  have hw' : W ≤ Q * A := by
    have hw'' : W ^ 2 ≤ (Q * A) ^ 2 := by
      nlinarith only [hw, mul_le_mul_of_nonneg_left hma (sq_nonneg Q)]
    exact le_of_sq_le_sq hw'' (by positivity)
  have hq' : 4 + 2 * Q ≤ 12 * ((Q ^ 2 - 3) / Q) := by
    field_simp
    nlinarith
  have he : (W + A) ^ 2 ≤ (Q ^ 2 - 3) * (m * A + 12 * (A ^ 2 / Q)) := by
    have hs : (4 + 2 * Q) * A ^ 2 ≤ (Q ^ 2 - 3) * (12 * (A ^ 2 / Q)) := by
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_right hq' (sq_nonneg A)
        _ = _ := by ring
    linarith only [hs, hw, mul_le_mul_of_nonneg_right hw' ha, hma]
  apply le_of_mul_le_mul_left _ hp'
  linarith only [mul_le_mul_of_nonneg_left h hp'.le, he,
    sq_nonneg ((Q ^ 2 - 3) * H - (W + A))]

private theorem bridge {A V x Q : ℝ} (ha : 0 ≤ A) (hv : 0 ≤ V) (hx : 0 ≤ x)
    (hQ : 0 < Q) (h : A * (A - x) ≤ 3 * V + 100 * (A ^ 2 / Q)) :
    A ≤ x + 3 * Real.sqrt V + 100 * A / Q := by
  have hs := Real.sqrt_nonneg V
  have hp : 0 ≤ 100 * A / Q := by positivity
  by_cases hb : A ≤ Real.sqrt V
  · linarith
  have hA : 0 < A := by linarith
  have hv' : V ≤ A * Real.sqrt V := by nlinarith [Real.sq_sqrt hv]
  have he : A * (100 * A / Q) = 100 * (A ^ 2 / Q) := by ring
  apply le_of_mul_le_mul_left _ hA
  linarith only [h, he, hv']

theorem choices {A F V m d e Q : ℝ}
    (hQ : 0 < Q) (ha : 0 ≤ A) (hv : 0 ≤ V) (hm : 0 ≤ m)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : F ≤ d * A)
    (hf' : F ≤ d ^ 2 + e * (A - d))
    (hmax : m ≤ A - d - e + 4 * A / Q)
    (h : A ^ 2 ≤ V + F + m * A + 12 * (A ^ 2 / Q)) :
    A ≤ d + 3 * Real.sqrt V + 100 * A / Q ∨
    A ≤ m + 3 * Real.sqrt V + 100 * A / Q := by
  have hq : 0 ≤ A ^ 2 / Q := by positivity
  have hmul : (4 * A / Q) * A = 4 * (A ^ 2 / Q) := by ring
  have hk : d * (A - d) ≤ V + 16 * (A ^ 2 / Q) := by
    linarith only [hmul, h, hf', mul_nonneg hd he, mul_le_mul_of_nonneg_right hmax ha]
  by_cases hb : A ≤ 2 * d
  · left
    apply bridge ha hv hd hQ
    nlinarith only [hk, hv, hq, sq_nonneg (A - 2 * d), mul_le_mul_of_nonneg_right hb ha]
  · right
    apply bridge ha hv hm hQ
    have ht : d * A ≤ 2 * d * (A - d) := by
      nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge hb) hd]
    linarith only [h, hk, hf, ht, hq]

end TFI.Stability
