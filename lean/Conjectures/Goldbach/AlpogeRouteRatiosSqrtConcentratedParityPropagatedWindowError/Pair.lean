import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace WindowPropagation
open MeasureTheory Set
open scoped ComplexConjugate
noncomputable section

def polar (x y : ℂ) : ℝ := ‖x+y‖^2-‖x-y‖^2

lemma polar_eq (x y : ℂ) : polar x y = 4*(x*conj y).re := by
  simp only [polar, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma polar_error (x y x' y' : ℂ) (a b : ℝ) (hx : ‖x'-x‖ ≤ a) (hy : ‖y'-y‖ ≤ b) :
    |polar x' y'-polar x y| ≤ 4*(b*‖x‖+a*‖y‖+a*b) := by
  let d := x'-x
  let e := y'-y
  have h : x'*conj y'-x*conj y = x*conj e + d*conj y + d*conj e := by
    dsimp [d,e]; rw [map_sub]; ring
  rw [polar_eq, polar_eq, ← mul_sub, ← Complex.sub_re, h, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ‖x*conj e+d*conj y+d*conj e‖ := Complex.abs_re_le_norm _
    _ ≤ (‖x*conj e‖+‖d*conj y‖)+‖d*conj e‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      simp only [norm_mul, Complex.norm_conj]
      have h1 := mul_le_mul_of_nonneg_left hy (norm_nonneg x)
      have h2 := mul_le_mul_of_nonneg_right hx (norm_nonneg y)
      have h3 := mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
      dsimp [d,e]
      linarith

def window : Set ℝ := Icc (-1) 1
def tent (t : ℝ) : ℝ := 1-|t|
lemma tent_cont : Continuous tent := continuous_const.sub continuous_abs
lemma tent_nn {t : ℝ} (ht : t ∈ window) : 0 ≤ tent t :=
  sub_nonneg.mpr (abs_le.mpr ht)
lemma tent_mass : (∫ t in window, tent t) = 1 := by
  rw [window, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=0)
    (tent_cont.intervalIntegrable _ _) (tent_cont.intervalIntegrable _ _)]
  have h1 : (∫ t in (-1:ℝ)..0, tent t) = ∫ t in (-1:ℝ)..0, (1+t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    simp [tent, abs_of_nonpos ht.2]
  have h2 : (∫ t in (0:ℝ)..1, tent t) = ∫ t in (0:ℝ)..1, (1-t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    simp [tent, abs_of_nonneg ht.1]
  rw [h1,h2,intervalIntegral.integral_add,intervalIntegral.integral_sub] <;>
    first | norm_num [integral_id] | exact continuous_const.intervalIntegrable _ _ | exact continuous_id.intervalIntegrable _ _

lemma reflect (f : ℝ → ℝ) : (∫ t in window, f (-t)) = ∫ t in window, f t := by
  simp only [window, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  rw [intervalIntegral.integral_comp_neg]; norm_num

end
end WindowPropagation


