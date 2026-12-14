import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Shape

open Finset Filter Topology MeasureTheory Real
open scoped ContDiff
open scoped Classical
noncomputable section
namespace SmoothCOne


def den (m : ℕ) (w : ℝ → ℝ) := ∫ x, exp (x/2)*amp m w x

def ulog (m : ℕ) (w : ℝ → ℝ) (x : ℝ) := exp (-(x/2))*amp m w x / den m w

lemma U_exp (m : ℕ) (w : ℝ → ℝ) (x : ℝ) : U m w (exp x) = ulog m w x := by
  unfold U ulog den amp
  dsimp
  rw [← integral_comp_exp,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,
    show x * -(1/2) = -(x/2) by ring]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,
    ← mul_assoc,← Real.exp_add,show t + t * -(1/2) = t/2 by ring]

variable {H : ℝ} {m : ℕ} {w : ℝ → ℝ}

lemma Valid.ulog_smooth (v : Valid w) (m : ℕ) : ContDiff ℝ ∞ (ulog m w) := by
  have ha := v.amp_smooth m
  unfold ulog
  fun_prop

lemma Shape.weighted (s : Shape w m H) (x a : ℝ) :
    exp a * amp m w x ≤ H^2 * exp (a - 2*β*|x|) := by
  refine (mul_le_mul_of_nonneg_left (s.amp_le x) (exp_pos a).le).trans_eq ?_
  rw [env,mul_left_comm,← Real.exp_add]
  ring_nf

lemma Shape.den_int (s : Shape w m H) : Integrable (fun x => exp (x/2)*amp m w x) := by
  have ha := (s.valid.amp_smooth m).continuous
  refine (small_int.const_mul (H^2)).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (exp_pos _).le (amp_nn ..))]
  refine (s.weighted x _).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (sq_nonneg _))
  unfold β
  linarith [le_abs_self x, abs_nonneg x]

lemma Shape.mass_point (s : Shape w m H) (x : ℝ) :
    |V m w x| ≤ H^15 * (exp (x/2)*amp m w x) + (1/H^3)*small x := by
  have hp := s.pos
  have he := small_pos x
  by_cases h : |V m w x| ≤ (1/H^3)*small x
  · exact h.trans (le_add_of_nonneg_left
      (mul_nonneg (by positivity) (mul_nonneg (exp_pos _).le (amp_nn ..))))
  have h1 := le_of_not_ge h
  have hm := h1.trans (s.sp x)
  rw [one_div,inv_mul_le_iff₀ (by positivity),← mul_assoc,← pow_succ] at hm
  have ha : exp (|x|/4) ≤ H^4 := by
    apply le_of_mul_le_mul_right _ (env_pos β x)
    refine LE.le.trans ?_ hm
    unfold small env β
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
  have hf : 1 ≤ H^12 * (exp (x/2)*small x) := by
    have hi : exp (|x|/4)^3 ≤ H^12 := by
      simpa only [← pow_mul] using pow_le_pow_left₀ (exp_pos _).le ha 3
    refine LE.le.trans ?_ (mul_le_mul_of_nonneg_right hi (by positivity))
    unfold small env
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.one_le_exp_iff]
    push_cast
    linarith [neg_abs_le x,abs_nonneg x]
  have ht : 1 ≤ H^15 * (exp (x/2)*|V m w x|) := by
    refine hf.trans (LE.le.trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h1 (exp_pos _).le) (by positivity)))
    field_simp
  refine LE.le.trans ?_ (le_add_of_nonneg_right (by positivity))
  convert mul_le_mul_of_nonneg_right ht (abs_nonneg (V m w x)) using 1
  · exact (one_mul _).symm
  · rw [amp,← sq_abs];ring

lemma Shape.den_lb (s : Shape w m H) : 1/H^17 ≤ den m w := by
  have hp := s.pos
  have h := integral_mono (s.valid.v_int m).abs
    ((s.den_int.const_mul (H^15)).add (small_int.const_mul (1/H^3))) s.mass_point
  simp only [Pi.add_apply] at h
  rw [integral_add (s.den_int.const_mul _) (small_int.const_mul _),
    integral_const_mul,integral_const_mul,← massC_real] at h
  have hl := s.lb.trans (h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left s.mass (by positivity))))
  change 1/H ≤ H^15*den m w + 1/H^3*H at hl
  suffices 1/H^2 ≤ H^15*den m w by
    apply le_of_mul_le_mul_left _ (pow_pos hp 15)
    exact LE.le.trans (by field_simp;exact le_rfl : H^15*(1/H^17) ≤ 1/H^2) this
  have h1 : 1/H^2 + 1/H^2 ≤ 1/H := by
    simpa using s.invsum (i:=2) (j:=2) (k:=1) (by decide) (by decide)
  rw [show 1/H^3*H = 1/H^2 by field_simp] at hl
  exact le_of_add_le_add_right (h1.trans hl)

lemma Shape.den_pos (s : Shape w m H) : 0 < den m w :=
  lt_of_lt_of_le (one_div_pos.mpr (pow_pos s.pos _)) s.den_lb

lemma Shape.rec_bd (s : Shape w m H) : 1/den m w ≤ H^17 := by
  simpa using one_div_le_one_div_of_le (one_div_pos.mpr (pow_pos s.pos _)) s.den_lb

end SmoothCOne
