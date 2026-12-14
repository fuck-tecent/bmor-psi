import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Tail
import Conjectures.Goldbach.C1SmoothMellinTransfer.Mellin

open Finset Filter Topology MeasureTheory Real GoldbachR581
open scoped Classical
noncomputable section
namespace SmoothCOne


def nl (m : ℕ) (w : ℝ → ℝ) (L : ℝ) (z : ℂ) :=
  laplaceTransform (tri m w L) z / (rt L:ℂ)

variable {H L : ℝ} {m N : ℕ} {w : ℝ → ℝ}

lemma nl_shift (hL : 0 < L) (m : ℕ) (w : ℝ → ℝ) (z : ℂ) :
    nl m w L z = (∫ x : ℝ, (bandAmp m w L x:ℂ) *
      Complex.exp ((z-1/2)*((x:ℂ)+L))) / (den m w:ℂ) := by
  rw [nl,laplaceTransform,← integral_add_right_eq_self _ L,← integral_div,← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [tri_add m w hL,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_exp,rt,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_div,
    Complex.ofReal_div,Complex.ofReal_ofNat]
  have h : Complex.exp (-((x:ℂ)/2))*Complex.exp (z*((x:ℂ)+L)) =
      Complex.exp ((z-1/2)*((x:ℂ)+L))*Complex.exp ((L:ℂ)/2) := by
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1;ring
  apply (div_eq_iff (Complex.exp_ne_zero _)).mpr
  linear_combination ((bandAmp m w L x:ℂ)/(den m w:ℂ))*h

lemma nl_crit (hN : 0 < N) (hL : 0 < L) (eL : log (N:ℝ) = L)
    (m : ℕ) (w : ℝ → ℝ) (t : ℝ) :
    nl m w L (crit t) = oscill N t *
      (ft (liftC (bandAmp m w L)) (-t) / (den m w:ℂ)) := by
  rw [nl_shift hL,osc_eq hN,eL,ft,← mul_div_assoc,← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [liftC,ph,Complex.ofReal_mul,Complex.ofReal_neg]
  rw [mul_left_comm,← Complex.exp_add]
  congr 2
  unfold crit
  ring

lemma nl_pole (hL : 0 < L) (m : ℕ) (w : ℝ → ℝ) :
    nl m w L 1 = (↑(∫ x : ℝ, rt L * exp (x/2) * bandAmp m w L x):ℂ) / (den m w:ℂ) := by
  rw [nl_shift hL,← integral_complex_ofReal]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [rt,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_ofNat]
  rw [← Complex.exp_add,mul_comm]
  congr 2
  ring

lemma Shape.nl_err (s : Shape w m H) (hN : 0 < N) (eL : log (N:ℝ) = H^200) (t : ℝ) :
    ‖nl m w (H^200) (crit t) - oscill N t*mel m w t‖ ≤ 1/H^9000 := by
  have hp := s.pos
  rw [nl_crit hN (by positivity) eL,mel_eq,← mul_sub,← sub_div,norm_mul,
    osc_norm hN,one_mul]
  exact s.band_err _

lemma Shape.bden_int (s : Shape w m H) (L : ℝ) :
    Integrable (fun x => rt L*exp (x/2)*bandAmp m w L x) := by
  have hc := (s.valid.amp_smooth m).continuous
  have hv := (veil_smooth L).continuous
  unfold bandAmp
  refine (s.den_int.const_mul (rt L)).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_pos (rt_pos _) (exp_pos _)).le
    (mul_nonneg (veil_nn ..) (amp_nn ..))),← mul_assoc (rt L) (exp (x/2)) (amp m w x)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (amp_nn ..) (veil_le ..))
    (mul_pos (rt_pos _) (exp_pos _)).le

set_option maxRecDepth 4096 in
lemma Shape.pole_err (s : Shape w m H) :
    ‖nl m w (H^200) 1 - (rt (H^200):ℂ)‖ ≤ 1/H^9000 := by
  have hp := s.pos
  have he (L : ℝ) : rt L = (∫ x, rt L*exp (x/2)*amp m w x) / den m w := by
    simp_rw [mul_assoc (rt L)]
    rw [integral_const_mul]
    exact (mul_div_cancel_right₀ _ s.den_pos.ne').symm
  rw [nl_pole (by positivity),congrArg Complex.ofReal (he (H^200)),Complex.ofReal_div,← sub_div]
  apply s.wash
  have hi : Integrable (fun x => rt (H^200)*exp (x/2)*amp m w x) := by
    simp_rw [mul_assoc (rt (H^200))]
    exact s.den_int.const_mul _
  rw [← Complex.ofReal_sub,← integral_sub (s.bden_int _) hi,← integral_complex_ofReal]
  apply norm_integral_le_of_norm_le (small_int.const_mul _)
  filter_upwards with x
  rw [Complex.norm_real, Real.norm_eq_abs,← mul_sub]
  exact (s.gap_point x).2

end SmoothCOne
