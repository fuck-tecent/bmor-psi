import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Trim

open Finset Filter Topology MeasureTheory Real
open scoped Classical
noncomputable section
namespace SmoothCOne


def rt (L : ℝ) := exp (L/2)

lemma rt_pos (L : ℝ) : 0 < rt L := exp_pos _
lemma rt_sq (L : ℝ) : rt L ^ 2 = exp L := by
  rw [rt,sq,← Real.exp_add,add_halves]

variable {H L : ℝ} {m : ℕ} {w : ℝ → ℝ}

set_option maxRecDepth 4096 in
lemma Big.rt_large (b : Big H) : H^10000 ≤ rt (H^200) :=
  b.exp_large.trans (Real.exp_le_exp.mpr (by linarith [show 0 < H^200 by have := b.pos;positivity]))

set_option maxRecDepth 4096 in
lemma Shape.gap_point (s : Shape w m H) (x : ℝ) :
    |bandAmp m w (H^200) x - amp m w x| ≤ H^2*(1/H^10000)*small x ∧
    |rt (H^200)*exp (x/2)*(bandAmp m w (H^200) x - amp m w x)| ≤
      H^2*(1/H^10000)*small x := by
  have hp := s.pos
  have hl : 0 < H^200 := by positivity
  have hx := small_pos x
  by_cases h1 : -(7*H^200/8) ≤ x ∧ x ≤ 1023*H^200
  · unfold bandAmp
    rw [veil_one hl h1.1 h1.2,one_mul,sub_self,mul_zero,abs_zero]
    exact ⟨by positivity,by positivity⟩
  have hw : |bandAmp m w (H^200) x - amp m w x| ≤ H^2*env (2*β) x := by
    have ha := amp_nn m w x
    have hb := veil_nn (H^200) x
    unfold bandAmp
    rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_of_le_one_left ha (veil_le ..)))]
    exact LE.le.trans (by linarith [mul_nonneg hb ha]) (s.amp_le x)
  have hl1 : -(2*β)*|x| ≤ -(H^200/10000)+ -(1/200)*|x| ∧
      H^200/2+x/2+ -(2*β)*|x| ≤ -(H^200/10000)+ -(1/200)*|x| := by
    unfold β
    rcases not_and_or.mp h1 with hh|hh
    · rw [abs_of_neg (by linarith : x<0)]; constructor <;> linarith
    · rw [abs_of_pos (by linarith : 0<x)]; constructor <;> linarith
  have hb : exp (-(H^200/10000)+ -(1/200)*|x|) ≤ 1/H^10000*small x := by
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right s.exp_small hx.le
  rw [mul_assoc _ (1/H^10000),abs_mul,abs_of_pos
    (mul_pos (rt_pos _) (exp_pos _))]
  constructor
  · exact hw.trans (mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr hl1.1).trans hb) (by positivity))
  · refine (mul_le_mul_of_nonneg_left hw (mul_pos (rt_pos _) (exp_pos _)).le).trans ?_
    rw [mul_left_comm,rt,env,← Real.exp_add,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hl1.2).trans hb) (by positivity)

lemma Shape.wash (s : Shape w m H) {z : ℂ}
    (hz : ‖z‖ ≤ ∫ x : ℝ, H^2*(1/H^10000)*small x) :
    ‖z / (den m w:ℂ)‖ ≤ 1/H^9000 := by
  have hp := s.pos
  rw [integral_const_mul] at hz
  have hc := hz.trans (mul_le_mul_of_nonneg_left s.mass (by positivity))
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos s.den_pos,div_eq_mul_one_div]
  refine (mul_le_mul hc s.rec_bd (one_div_pos.mpr s.den_pos).le (by positivity)).trans ?_
  rw [show H^2*(1/H^10000)*H*H^17 = 1/H^9980 by field_simp]
  exact s.inv (by decide)

lemma Shape.band_err (s : Shape w m H) (t : ℝ) :
    ‖(ft (liftC (bandAmp m w (H^200))) t - ft (liftC (amp m w)) t) /
      (den m w:ℂ)‖ ≤ 1/H^9000 := by
  have h1 := ft_int (f:=liftC (bandAmp m w (H^200))) (s.band_int _).ofReal t
  have h2 := ft_int (f:=liftC (amp m w)) s.amp_int.ofReal t
  apply s.wash
  rw [ft,ft,← integral_sub h1 h2]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono (h1.sub h2).norm (small_int.const_mul _) (fun x => ?_)
  simp only [liftC,← sub_mul,norm_mul,ph_norm,mul_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact (s.gap_point x).1

end SmoothCOne
