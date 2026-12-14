import Conjectures.Tfc.Tf082SmoothTests.Estimates
namespace TF081
theorem momentYoung {e t x : ℝ} (ht : 0<t) (ht' : t≤1) (hx : 0<x) :
    t*(x^(-e/2)-x^(t*e/2))^2 ≤ 2*(t*(x^(-e/2))^2+(x^(t*e/2))^2-(1+t)) := by
  have h : 1+t ≤ t*x^(-e/2)+x^(t*e/2) := by
    rw [Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hx]
    linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log x*(-e/2))) ht.le,
      Real.add_one_le_exp (Real.log x*(t*e/2))]
  have hs := pow_le_pow_left₀ (by positivity) h 2
  have hh : t*(x^(-e/2)-x^(t*e/2))^2 ≤
      (1+t)*(t*(x^(-e/2))^2+(x^(t*e/2))^2-(1+t)) := by linarith only [hs]
  have hn := nonneg_of_mul_nonneg_right ((show 0 ≤ t*(x^(-e/2)-x^(t*e/2))^2 by positivity).trans hh)
    (show 0 < 1+t by positivity)
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) hn)
end TF081
