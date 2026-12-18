import Conjectures.Cuts.Refute20a9f61063251284452456cd.PhaseNeg
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Orbit

noncomputable section
namespace Shift20
open Shift18 Filter Set

namespace Lock
private theorem e_add (x y : ℝ) : e (x+y) = e x*e y := by
  unfold e
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem e_mul_inverse (x : ℝ) : e (-x)*e x = 1 := by
  rw [← e_add, neg_add_cancel]
  simp [e]

private theorem phase_lip {x y : ℝ} (h : |x-y| ≤ 1) : ‖e x-e y‖ ≤ 2*|x-y| := by
  have hq : ‖(Complex.I*((x-y:ℝ):ℂ))‖ = |x-y| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have he : e x-e y = (e (x-y)-1)*e y := by
    rw [sub_mul, one_mul, ← e_add, sub_add_cancel]
  rw [he, norm_mul, e_norm, mul_one]
  exact (Complex.norm_exp_sub_one_le (x := Complex.I*((x-y:ℝ):ℂ)) (by rwa [hq])).trans_eq (by rw [hq])

private theorem reflected_real {G : ℂ → ℂ} (hG : SM23.IsLogGamma G) {x : ℝ} (hx : x < 0) :
    star (Z (x:ℂ)) = e (2*(SM23.th G (x:ℂ)).re) * Z (x:ℂ) := by
  have h := zeta_reflect_neg hG (z := (x:ℂ)) (by simpa) (by norm_num)
  have hth : (((SM23.th G (x:ℂ)).re:ℝ):ℂ) = SM23.th G (x:ℂ) := by
    apply Complex.ext <;> simp [SM23.th_ofReal_im G hG]
  change star (Z (x:ℂ)) = _ at *
  rw [h, e, Complex.ofReal_mul, Complex.ofReal_ofNat, hth]
  ring_nf

private theorem square_error {G : ℂ → ℂ} (hG : SM23.IsLogGamma G) {x p B H : ℝ}
    {K : ℕ} (hx : x<0) (hZ : ‖F K (x:ℂ)-Z (x:ℂ)‖ ≤ B)
    (hP : |p-(SM23.th G (x:ℂ)).re| ≤ H) (hH : 2*H ≤ 1) :
    ‖F K (x:ℂ)^2-e (-2*p)*(rho K x:ℂ)‖ ≤
      2*B*‖F K (x:ℂ)‖ + 4*H*rho K x := by
  let f := F K (x:ℂ)
  let w := Z (x:ℂ)
  let t := (SM23.th G (x:ℂ)).re
  have hz : star w = e (2*t)*w := reflected_real hG hx
  have hpabs : |2*t-2*p| ≤ 2*H := by
    rw [show 2*t-2*p = 2*(t-p) by ring, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hP (by norm_num)
  have hs := phase_lip (hpabs.trans hH)
  have hq : ‖e (2*t)*f-star f‖ ≤ 2*B := by
    have he : e (2*t)*f-star f = e (2*t)*(f-w)+star (w-f) := by
      rw [star_sub, hz]; ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, e_norm, one_mul, norm_star, norm_sub_rev w f]
    linarith
  have ht : ‖e (2*p)*f-star f‖ ≤ 2*B+4*H*‖f‖ := by
    rw [show e (2*p)*f-star f = (e (2*p)-e (2*t))*f+(e (2*t)*f-star f) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_sub_rev (e (2*p)) (e (2*t))]
    have h := mul_le_mul_of_nonneg_right (hs.trans (by linarith : 2*|2*t-2*p|≤4*H)) (norm_nonneg f)
    linarith
  have hc : f*star f = (rho K x:ℂ) := by
    unfold rho
    rw [Complex.ofReal_pow, mul_comm]
    exact Complex.conj_mul' f
  have hr : f^2-e (-2*p)*(rho K x:ℂ) = e (-2*p)*f*(e (2*p)*f-star f) := by
    rw [← hc, mul_sub]
    have hh : e (-2*p)*e (2*p) = 1 := by
      simpa only [neg_mul] using e_mul_inverse (2*p)
    rw [show e (-2*p)*f*(e (2*p)*f) = (e (-2*p)*e (2*p))*f^2 by ring, hh, one_mul]
    ring
  change ‖f^2-e (-2*p)*(rho K x:ℂ)‖ ≤ 2*B*‖f‖+4*H*rho K x
  rw [hr, norm_mul, norm_mul, e_norm, one_mul]
  exact (mul_le_mul_of_nonneg_left ht (norm_nonneg f)).trans_eq (by unfold rho f; ring)


def signal (K : ℕ) (y d v φ h : ℝ) : ℂ :=
  (g (h+d):ℂ) * (e (2*v*(y+h) - φ) * F K ((y+h:ℝ):ℂ)^2)

theorem signal_norm (K : ℕ) (y d v φ h : ℝ) :
    ‖signal K y d v φ h‖ = g (h+d) * rho K (y+h) := by
  rw [signal,norm_mul,norm_mul,norm_pow,e_norm,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (g_range _).1,rho]

theorem weight_core {h d : ℝ} (hh : |h| ≤ 1/20) (hd : |d| ≤ 1/20) :
    99/100 ≤ g (h+d) := by
  have hu : |h+d| ≤ 1/10 := (abs_add_le _ _).trans (by linarith)
  have hp := a_pos
  rw [g_inside (hu.trans (by linarith [a_bounds.1]))]
  let t := Real.pi*((h+d)/a)/2
  have ht : |t| ≤ 1/10 := by
    dsimp [t]
    rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_div,abs_of_pos hp,
      abs_of_pos (by norm_num : (0:ℝ) < 2),←mul_div_assoc,div_div,
      div_le_iff₀ (by positivity)]
    nlinarith [a_bounds.1,Real.pi_lt_four,Real.pi_pos]
  have hl : 1-t^2/2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
  have ht' := sq_le_sq.mpr (ht.trans (le_abs_self _))
  change 99/100 ≤ Real.cos t ^ 2
  nlinarith [sq_nonneg (Real.cos t-199/200)]

private theorem real_twist {z : ℂ} {t r : ℝ} (hr : 0 ≤ r) (ht : |t| ≤ 1/10)
    (he : ‖z - e t * (r:ℂ)‖ ≤ 1/1000 + (5/1000)*r) :
    (98/100)*r - 1/1000 ≤ z.re := by
  have h := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    e,mul_comm Complex.I,Complex.exp_ofReal_mul_I_re] at h
  have ht' := sq_le_sq.mpr (ht.trans (le_abs_self _))
  have hc : 199/200 ≤ Real.cos t := by
    linarith [show 1-t^2/2 ≤ Real.cos t from Real.one_sub_sq_div_two_le_cos]
  linarith [(abs_le.mp h).1,mul_le_mul_of_nonneg_right hc hr]

theorem core (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) {K : ℕ} {y d v h : ℝ}
    (hx : y+h < 0) (hd : |d| ≤ 1/20) (hh : |h| ≤ 1/20)
    (hv : |2*v-2*b (-y)| ≤ 2)
    (hz : ‖F K ((y+h:ℝ):ℂ)-Z ((y+h:ℝ):ℂ)‖ ≤ 1/1000)
    (ht : ‖SM23.th G ((y+h:ℝ):ℂ) - (SM23.th G y + (b (-y):ℂ)*h)‖ ≤ 1/1000) :
    (97/100)*rho K (y+h) - 1/1000 ≤
      (signal K y d v (2*v*y-2*(SM23.th G y).re) h).re := by
  let P := (SM23.th G y).re + b (-y)*h
  let φ := 2*v*y-2*(SM23.th G y).re
  let q := 2*v*(y+h)-φ
  let t := (2*v-2*b (-y))*h
  have hP : |P-(SM23.th G ((y+h:ℝ):ℂ)).re| ≤ 1/1000 := by
    have hw := (Complex.abs_re_le_norm _).trans ht
    rw [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,abs_sub_comm] at hw
    exact hw
  have herr := square_error hG hx hz hP (by norm_num)
  have he : e q * e (-2*P) = e t := by
    rw [←e_add]
    congr 1
    unfold q φ P t
    ring
  have hv' : |t| ≤ 1/10 := by
    rw [show t = (2*v-2*b (-y))*h from rfl,abs_mul]
    exact (mul_le_mul hv hh (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hu := real_twist (z := e q * F K ((y+h:ℝ):ℂ)^2)
    (show 0 ≤ rho K (y+h) from sq_nonneg _) hv' (by
      rw [← he,mul_assoc,← mul_sub,norm_mul,e_norm,one_mul]
      refine herr.trans ?_
      unfold rho
      nlinarith [sq_nonneg (‖F K ((y+h:ℝ):ℂ)‖-1)])
  have hw := weight_core hh hd
  have hm := mul_le_mul_of_nonneg_left hu (g_range (h+d)).1
  change _ ≤ ((g (h+d):ℂ) * (e q * F K ((y+h:ℝ):ℂ)^2)).re
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  refine le_trans ?_ hm
  have hr : 0 ≤ rho K (y+h) := sq_nonneg _
  linarith [mul_le_mul_of_nonneg_right hw hr,(g_range (h+d)).2]

end Lock
end Shift20
