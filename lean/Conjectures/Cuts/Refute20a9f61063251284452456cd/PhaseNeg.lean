import Conjectures.Cuts.Refute20a9f61063251284452456cd.LowZeta
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.PhaseShift
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.View

open Filter
open scoped Topology

namespace Shift20

open Shift18

theorem b_neg (y : ℝ) : Shift18.b (-y) = Shift18.b y := by
  unfold Shift18.b
  rw [neg_div, Real.log_neg_eq_log]

theorem theta_neg (G : ℂ → ℂ) (z : ℂ) : SM23.th G (-z) = -SM23.th G z := by
  unfold SM23.th
  rw [show (1:ℂ)/4+Complex.I*(-z)/2 = 1/4-Complex.I*z/2 by ring,
    show (1:ℂ)/4-Complex.I*(-z)/2 = 1/4+Complex.I*z/2 by ring]
  ring

theorem theta_deriv_even (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) (z : ℂ)
    (hi : |z.im| ≤ 1/4) : deriv (SM23.th G) (-z) = deriv (SM23.th G) z := by
  rw [(theta_hasDeriv G hG (-z) (by simpa using hi)).deriv,
    (theta_hasDeriv G hG z hi).deriv,
    show (1:ℂ)/4+Complex.I*(-z)/2 = 1/4-Complex.I*z/2 by ring,
    show (1:ℂ)/4-Complex.I*(-z)/2 = 1/4+Complex.I*z/2 by ring]
  ring

theorem theta_deriv_neg {G : ℂ → ℂ} (hG : SM23.IsLogGamma G) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 10 ≤ -z.re → |z.im| ≤ 1/4 →
      ‖deriv (SM23.th G) z - (Shift18.b (-z.re):ℂ)‖ ≤ C / (-z.re) := by
  obtain ⟨C,hC,h⟩ := Shift18.theta_deriv hG
  refine ⟨C,hC,fun z hz hi => ?_⟩
  have H := h (-z) (by simpa using hz) (by simpa using hi)
  rw [theta_deriv_even G hG z hi] at H
  simpa only [Complex.neg_re, Shift18.b] using H

theorem zeta_reflect_neg {G : ℂ → ℂ} (hG : SM23.IsLogGamma G) {z : ℂ}
    (hz : z.re < 0) (hi : |z.im| < 1/2) :
    star (Z (star z)) = Complex.exp (2*Complex.I*SM23.th G z) * Z z := by
  have H := Shift18.zeta_reflect hG (z := -z) (by simpa using neg_pos.mpr hz)
    (by simpa using hi)
  rw [star_neg, Z_neg, star_star, theta_neg,
    show -z = -star (star z) by simp, Z_neg] at H
  rw [H, ← mul_assoc, ← Complex.exp_add]
  rw [show 2*Complex.I*SM23.th G z + 2*Complex.I*(-SM23.th G z) = 0 by ring, Complex.exp_zero, one_mul]

theorem low_shift (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) (d : ℝ) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ K : ℕ in atTop, ∀ (y : ℝ) (w : ℂ),
    d*(K:ℝ) ≤ -y → |w.re| ≤ 7 → |w.im| ≤ 2/Real.log K →
    ‖SM23.th G ((y:ℂ)+w) - (SM23.th G y + (Shift18.b (-y):ℂ)*w)‖ ≤ ε := by
  obtain ⟨C, hC, hD⟩ := Shift18.theta_deriv hG
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hn
  filter_upwards [hlog.eventually_ge_atTop (8:ℝ),
    hn.eventually_ge_atTop ((60+50*(C+25)/ε)/d)] with K hK hcast
  change 8 ≤ Real.log (K:ℝ) at hK
  intro y w hy hre him
  have h₀ : 60+50*(C+25)/ε ≤ -y := ((div_le_iff₀ hd).mp hcast).trans (by simpa [mul_comm] using hy)
  have hy' : 60 ≤ -y := by linarith [show 0 ≤ 50*(C+25)/ε by positivity]
  have him' : |w.im| ≤ 1/4 := him.trans ((div_le_iff₀ (by linarith : 0 < Real.log K)).2 (by linarith))
  have hw : ‖-w‖ ≤ 50 := by
    rw [norm_neg]
    linarith [Complex.norm_le_abs_re_add_abs_im w]
  have hv := increment_bound hG hD hC.le hy' hw (by simpa using him')
  change ‖SM23.th G (((-y:ℝ):ℂ)+ -w) - (SM23.th G ((-y:ℝ):ℂ) +
    (Shift18.b (-y):ℂ)*(-w))‖ ≤ _ at hv
  rw [Complex.ofReal_neg, ← neg_add, theta_neg, theta_neg, mul_neg, ← neg_add, ← neg_sub, norm_neg] at hv
  have hh : ‖SM23.th G ((y:ℂ)+w) - (SM23.th G y + (Shift18.b (-y):ℂ)*w)‖ ≤
      50*(C+25)/(-y-50) := by
    convert hv using 1
    congr 1
    ring
  refine hh.trans ?_
  apply (div_le_iff₀ (by linarith : 0 < -y-50)).2
  have he := (div_le_iff₀ hε).mp (show 50*(C+25)/ε ≤ -y-50 by linarith)
  simpa [mul_comm] using he

theorem phase_approx_window (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ K : ℕ in Filter.atTop, ∀ y : ℝ,
      -(624/100:ℝ)*K ≤ y → y ≤ -(615/100:ℝ)*K →
      ∀ h : ℝ, |h| ≤ 7 →
      ‖SM23.th G ((y+h:ℝ):ℂ) - (SM23.th G y + (Shift18.b (-y):ℂ)*h)‖ ≤ ε := by
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [low_shift G hG 6 (by norm_num) ε hε, hLog.eventually_ge_atTop (1:ℝ)] with K H hK
  change 1 ≤ Real.log (K:ℝ) at hK
  intro y _ hy h hh
  have hy' : (6:ℝ)*K ≤ -y := by linarith [show (0:ℝ) ≤ K by positivity]
  simpa using H y (h:ℂ) hy' (by simpa) (by simp; positivity)

end Shift20
