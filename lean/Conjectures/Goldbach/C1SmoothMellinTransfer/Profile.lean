import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Fourier
import Conjectures.Goldbach.FixedEvenBesselWindowNegativeMultipleMargin.BesselWindow

open Finset Filter Topology MeasureTheory Real FixedEvenBesselMargin
open scoped Classical
noncomputable section
namespace SmoothCOne


def base (t : ℝ) := Real.exp (-Real.cosh (6*t))
def g (y : ℝ) := (ft (liftC base) y).re / (2*π)
def β : ℝ := 77/300
def env (b t : ℝ) := Real.exp (-b*|t|)

lemma env_int {b : ℝ} (hb : 0 < b) : Integrable (env b) :=
  integrable_exp_neg_mul_abs hb

lemma env_pos (b t : ℝ) : 0 < env b t := Real.exp_pos _
lemma env_le {b : ℝ} (hb : 0 ≤ b) (t : ℝ) : env b t ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (abs_nonneg _))

lemma base_even (u : ℝ) : base (-u) = base u := by simp [base]
lemma base_int : Integrable base := by
  have hh := (integrable_exp_neg_mul_cosh (show (0:ℝ)<1 by norm_num)).comp_mul_left'
    (show (3:ℝ) ≠ 0 by norm_num)
  unfold base
  simpa only [neg_one_mul,← mul_assoc,show (2:ℝ)*3=6 by norm_num] using hh

lemma g_scale (y : ℝ) : g y = gWin 0 (y/3) / 3 := by
  let F := fun t : ℝ => (Real.exp (-Real.cosh (2*t)) : ℂ) * ph (t*(y/3))
  have hh : ft (liftC base) y = (3:ℝ)⁻¹ • ∫ t : ℝ, F t := by
    rw [← abs_of_pos (by norm_num : 0 < (3:ℝ)⁻¹),← Measure.integral_comp_mul_left]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [F,liftC,base,show 2*(3*t) = 6*t by ring,show 3*t*(y/3)=t*y by ring]
  rw [g,hh,Complex.smul_re,gWin]
  simp only [F,ph,neg_zero,Real.exp_zero,neg_one_mul,smul_eq_mul]
  ring

lemma g0 : 0 < g 0 := by
  rw [g_scale,zero_div]
  exact div_pos (gWin_zero_pos _) (by norm_num)

lemma g_cont : Continuous g := by
  simp_rw [show g = fun y => gWin 0 (y/3) / 3 from funext g_scale]
  exact ((continuous_gWin 0).comp (continuous_id.div_const _)).div_const _

lemma g_decay : ∃ C : ℝ, 0 < C ∧ ∀ y, |g y| ≤ C * env β y := by
  obtain ⟨C,hC,h⟩ := gWin_abs_le_exp_decay 0
  refine ⟨C/3,by positivity,fun y => ?_⟩
  have hh := h (y/3)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<3),
    show -(77/100:ℝ) * (|y|/3) = -β * |y| by unfold β; ring] at hh
  rw [g_scale,abs_div,abs_of_pos (by norm_num : (0:ℝ)<3),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hh (by norm_num)

lemma g_int : Integrable g := by
  obtain ⟨C,_,h⟩ := g_decay
  exact ((env_int (show 0 < β by unfold β; norm_num)).const_mul C).mono'
    g_cont.aestronglyMeasurable (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact h y)

lemma ft_base (t : ℝ) : ft (liftC base) t = (2*π:ℝ) * liftC g t := by
  rw [liftC,g,Complex.ofReal_div,ft_of_even base base_even]
  have hp : (↑(2*π:ℝ):ℂ) ≠ 0 := by exact_mod_cast (show (2*π:ℝ) ≠ 0 by positivity)
  field_simp

lemma ft_g (t : ℝ) : ft (liftC g) t = base t := by
  have hf : ft (liftC base) = fun t => ((↑(2*π:ℝ)):ℂ) * liftC g t := funext ft_base
  have hb : Integrable (ft (liftC base)) := by
    rw [hf]
    exact (g_int.ofReal).const_mul _
  have hc : Continuous (liftC base) := by unfold liftC base;fun_prop
  have hi := inv (f:=liftC base) base_int.ofReal hc hb (-t)
  rw [hf,ft_const,neg_neg,show liftC base (-t) = base t by simp [liftC,base_even]] at hi
  exact mul_left_cancel₀ (by exact_mod_cast (show (2*π:ℝ) ≠ 0 by positivity)) hi

end SmoothCOne
