import Conjectures.Tfc.Tf081.SmallLogDeriv

namespace TF85
open Real

private theorem small_log {x : ℝ} (hx : 0 < x) (h : x ≤ 2) :
    x * log x ^ 2 ≤ 4 := by
  rcases le_total x 1 with h₁|h₁
  · have he := log_le_sub_one_of_pos (inv_pos.mpr (sqrt_pos_of_pos hx))
    rw [log_inv, log_sqrt hx.le] at he
    have hl : -log x ≤ 2 / √x := by
      rw [div_eq_mul_inv]
      linarith
    have hs := pow_le_pow_left₀ (neg_nonneg.mpr (log_nonpos hx.le h₁)) hl 2
    rw [neg_sq, div_pow, sq_sqrt hx.le, le_div_iff₀ hx] at hs
    linarith
  have h₂ : log x ≤ 1 := by linarith [log_le_sub_one_of_pos hx]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nonneg h₁) h₂ 2) hx.le]

theorem logBound {u v y : ℝ} (hu : 0≤u) (hv : 0≤v) (hy : |y| ≤ u+v) :
    |y*v| + |y*v*log y| + |y*v*(log y)^2| ≤
      100 * (u^2 + v^2 + (u*log u)^2 + (v*log v)^2) := by
  let m := max u v
  have hv' : v ≤ m := le_max_right _ _
  have hu' : u ≤ m := le_max_left _ _
  have hm : 0 ≤ m := hu.trans hu'
  have hc : m^2+(m*log m)^2 ≤ u^2+v^2+(u*log u)^2+(v*log v)^2 := by
    unfold m
    rcases le_total u v with h|h
    · rw [max_eq_right h]
      nlinarith [sq_nonneg (u*log u)]
    rw [max_eq_left h]
    nlinarith [sq_nonneg (v*log v)]
  rcases eq_or_ne y 0 with rfl|hn
  · simp only [zero_mul,abs_zero,zero_add]
    positivity
  have hp := abs_pos.mpr hn
  have hmp : 0 < m := by linarith
  have hq : |y| / m ≤ 2 := (div_le_iff₀ hmp).mpr (by linarith)
  have hs := small_log (div_pos hp hmp) hq
  rw [log_div hp.ne' hmp.ne',log_abs,div_mul_eq_mul_div,div_le_iff₀ hmp] at hs
  have hy' : |y| *v ≤ 2*m^2 := by nlinarith [mul_le_mul (show |y| ≤ 2*m by linarith) hv' hv (by positivity)]
  have hlog : |y| *v*log y^2 ≤ 8*m^2 + 4*(m*log m)^2 := by
    have he := mul_le_mul_of_nonneg_left
      (show log y^2 ≤ 2*(log y-log m)^2 + 2*log m^2 by nlinarith [sq_nonneg (log y-2*log m)])
      (mul_nonneg hp.le hv)
    nlinarith only [he,mul_le_mul_of_nonneg_right hs hv,mul_le_mul_of_nonneg_left hv' hm,
      mul_le_mul_of_nonneg_right hy' (sq_nonneg (log m))]
  simp only [abs_mul,abs_of_nonneg hv,abs_of_nonneg (sq_nonneg (log y))]
  have ht := mul_le_mul_of_nonneg_left (show |log y| ≤ 1 + log y^2 by
    nlinarith [sq_nonneg (|log y|-1),sq_abs (log y)]) (mul_nonneg hp.le hv)
  nlinarith only [ht,hlog,hy',hc,sq_nonneg m,sq_nonneg (m*log m)]

end TF85
