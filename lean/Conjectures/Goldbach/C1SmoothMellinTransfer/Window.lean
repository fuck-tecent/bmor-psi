import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Kernel
import Conjectures.Goldbach.C1SmoothMellinTransfer.Convolve

open Finset Filter Topology MeasureTheory Real
open scoped ContDiff
open scoped Classical
noncomputable section
namespace SmoothCOne


def Valid (w : ℝ → ℝ) : Prop := ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
  Function.support w ⊆ Set.Ioo (42/100 : ℝ) (58/100) ∧ (∫ x : ℝ, (w x)^2) = 1

def input (w : ℝ → ℝ) (s : ℝ) := exp (s/4)*w (exp s)

def V (m : ℕ) (w : ℝ → ℝ) (y : ℝ) :=
  ∫ s : ℝ, g (y-s)/g 0 * (sinc (5*(y-s)))^m *
    ((m : ℝ)/(4*π))*sinc ((m : ℝ)*(y-s)/4) *
    exp (s/4)*w (exp s)

def U (m : ℕ) (w : ℝ → ℝ) :=
  let A := fun x : ℝ => (x ^ (-(1/2) : ℝ)) * (V m w (log x))^2
  fun x => A x / (∫ y in Set.Ioi (0 : ℝ), A y)

lemma V_conv (m : ℕ) (w : ℝ → ℝ) (y : ℝ) :
    V m w y = coeff m * conv (input w) (kern m) y := by
  rw [V,conv,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [input,kern,smear,row,coeff]
  rw [div_mul_eq_mul_div (m:ℝ) 4]
  ring

variable {w : ℝ → ℝ}

lemma Valid.smooth (h : Valid w) : ContDiff ℝ ∞ (input w) := by
  have hw := h.1
  unfold input
  fun_prop

lemma Valid.supp (h : Valid w) :
    Function.support (input w) ⊆ Set.Icc (log (42/100)) (log (58/100)) := by
  intro s hs
  have hn : w (exp s) ≠ 0 := by
    intro hh
    exact hs (by simp [input,hh])
  obtain ⟨ha,hb⟩ := h.2.2.1 hn
  exact ⟨(Real.log_le_iff_le_exp (by norm_num)).mpr ha.le,
    (Real.le_log_iff_exp_le (by norm_num)).mpr hb.le⟩

lemma Valid.compact (h : Valid w) : HasCompactSupport (input w) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc h.supp

lemma Valid.int (h : Valid w) : Integrable (input w) :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.compact

lemma Valid.fint (h : Valid w) : Integrable (ft (liftC (input w))) :=
  ft_int_smooth h.smooth h.compact

lemma Valid.nonzero (h : Valid w) : ∃ t, 0 < ‖ft (liftC (input w)) t‖ := by
  by_contra! hn
  have hh : ft (liftC (input w)) = 0 := by ext1 t;exact norm_le_zero_iff.mp (hn t)
  have hw (y : ℝ) : w y = 0 := by
    by_contra hne
    have hp : 0 < y := lt_trans (by norm_num : (0:ℝ)<42/100) (h.2.2.1 hne).1
    have hi := inv (f:=liftC (input w)) h.int.ofReal
      (Complex.continuous_ofReal.comp h.smooth.continuous) h.fint (Real.log y)
    rw [hh] at hi
    simp only [ft,Pi.zero_apply,zero_mul,integral_zero,liftC,input,Real.exp_log hp] at hi
    have hne' : exp (Real.log y /4) * w y ≠ 0 := mul_ne_zero (Real.exp_pos _).ne' hne
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      (Complex.ofReal_ne_zero.mpr hne')) hi.symm
  have hnorm := h.2.2.2
  simp [hw] at hnorm

lemma Valid.v_smooth (h : Valid w) (m : ℕ) : ContDiff ℝ ∞ (V m w) := by
  rw [show V m w = fun y => coeff m * conv (input w) (kern m) y from funext (V_conv m w)]
  exact contDiff_const.mul (conv_smooth h.compact h.smooth (kern_int m))

lemma Valid.v_int (h : Valid w) (m : ℕ) : Integrable (V m w) := by
  rw [show V m w = fun y => coeff m * conv (input w) (kern m) y from funext (V_conv m w)]
  exact (conv_int h.int (kern_int m)).const_mul _

lemma Valid.v_ft (h : Valid w) (m : ℕ) (t : ℝ) :
    ft (liftC (V m w)) t = (coeff m:ℂ) *
      (ft (liftC (input w)) t * ft (liftC (kern m)) t) := by
  have he : liftC (V m w) = fun y => (coeff m:ℂ)*liftC (conv (input w) (kern m)) y := by
    ext1 y;rw [liftC,V_conv,Complex.ofReal_mul];rfl
  rw [he,ft_const,ft_conv h.int h.smooth.continuous (kern_int m) (kern_cont m)]

end SmoothCOne
