import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RigNormBasic

namespace TFI.Rig

private theorem estimate_first {q y s t r v : ℝ}
    (hy : 10^6 ≤ y) (hyq : y ^ 2 = q)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) (hrq : 1000 * q * r ≤ 1)
    (hc : s ^ 2 + (t-1)^2 ≤ 1 + (q+8)*r)
    (hv : v ≤ y*r+(4+2*t)*s+y*s^2)
    (hL : 7/5 * (y*s) ≤ 4*t+v) :
    t ≤ 3 ∧ v ≤ 1/250 ∧ y*s ≤ 3*t+q*r/1000 ∧
    (2*y+2)*s^2 ≤ y*s/1000 := by
  have hy0 : 0 ≤ y := by linarith
  have hq : 10^12 ≤ q := by nlinarith
  have hr8 : 8*r ≤ q*r := mul_le_mul_of_nonneg_right (by linarith) hr
  have hc' : s ^ 2 + (t-1)^2 ≤ 1 + 2/1000 := by linarith
  have ht' : t ≤ 3 := by nlinarith [sq_nonneg s]
  have hs' : s ≤ 101/100 := by nlinarith [sq_nonneg (t-1)]
  have hyr : y*r ≤ q*r/1000 := by
    have h : 1000*y ≤ q := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h hr]
  have hys : 0 ≤ y*s := mul_nonneg hy0 hs
  have hvs : v ≤ y*r + 10*s + y*s^2 := by
    linarith only [hv, mul_le_mul_of_nonneg_right ht' hs]
  have hy' : 10^6*s ≤ y*s := mul_le_mul_of_nonneg_right hy hs
  have hx : y*s ≤ 32 := by
    linarith only [hL, hvs, ht', hyr, hrq, hy', mul_le_mul_of_nonneg_left hs' hys]
  have hsmall : v ≤ y*r + y*s/10000 := by
    linarith only [hvs, hy', hys, mul_le_mul_of_nonneg_right hx hs]
  refine ⟨ht', ?_, ?_, ?_⟩
  · linarith only [hsmall, hyr, hrq, hx]
  · linarith only [hsmall, hyr, hL, ht, mul_nonneg hy0 hr]
  · linarith only [hy', hs, hs', mul_le_mul_of_nonneg_right hx hs,
      mul_le_mul_of_nonneg_right hs' hs]

private theorem estimate_last {q x t r : ℝ}
    (hq : 10^12 ≤ q) (hr : 0 ≤ r)
    (hx : x ≤ 3*t+q*r/1000)
    (hw : t ≤ 2*r ∨ 12*t ≤ (2*q+8)*(2*r) + 3*x + 2*t*(1/100) + x/1000 + 2*q*r) :
    x ≤ 11*q*r := by
  have hqr : 10^12*r ≤ q*r := mul_le_mul_of_nonneg_right hq hr
  rcases hw with h|h <;> linarith only [hx, h, hr, hqr]

theorem scale_bound {q y s t r v : ℝ}
    (hy : 10^6 ≤ y) (hyq : y ^ 2 = q)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hrq : 1000 * q * r ≤ 1)
    (hc : s ^ 2 + (t-1)^2 ≤ 1 + (q+8)*r)
    (hv : v ≤ y*r+(4+2*|t|)*s+y*s^2)
    (hL : 7/5 * (y*s) ≤ 4*|t|+v)
    (hw : |t| ≤ 3 → v ≤ 1/250 → |t| ≤ 2*r ∨
      12*|t| ≤ (2*q+8)*(2*r) + 3*y*s + 2*|t| * (1/100) + (2*y+2)*s^2 + 2*q*r) :
    s ^ 2 ≤ 121*q*r^2 := by
  have hq : 10^12 ≤ q := by nlinarith
  have hc' : s ^ 2 + (|t|-1)^2 ≤ 1 + (q+8)*r := by
    linarith only [hc, sq_abs t, le_abs_self t]
  obtain ⟨ht, hv', hx, hx'⟩ := estimate_first hy hyq hs (abs_nonneg t) hr hrq hc' hv hL
  have h := estimate_last hq hr hx
    ((hw ht hv').imp_right fun h => by linarith only [h, hx'])
  have hh := sq_le_sq₀ (mul_nonneg (by linarith : 0 ≤ y) hs)
    (mul_nonneg (by linarith : 0 ≤ 11*q) hr) |>.2 h
  rw [mul_pow, hyq] at hh
  apply le_of_mul_le_mul_left _ (by linarith : 0 < q)
  linarith only [hh]

end TFI.Rig
