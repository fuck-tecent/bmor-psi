import Mathlib

/- The limiting coefficients follow (1.3) of 001-actual-loglayer-t0. -/
namespace TF47
noncomputable section

def law (x : ℝ) := (Real.sqrt x+x^2)/2
def prim (x : ℝ) := x^((3:ℝ)/2)/3+x^3/6
def pin (t : ℝ) :=
  if t ≤ Real.log (4/3) then ((1+Real.sqrt (4*Real.exp (-t)-3))/2)^2 else 1/4
def pout (t : ℝ) :=
  if t ≤ Real.log (4/3) then ((1-Real.sqrt (4*Real.exp (-t)-3))/2)^2 else 1/4

private lemma tailSqrt {t : ℝ} (h : ¬ t ≤ Real.log (4/3)) :
    Real.sqrt (4*Real.exp (-t)-3) = 0 := by
  have ht := Real.exp_lt_exp.mpr (neg_lt_neg (lt_of_not_ge h))
  rw [Real.exp_neg (Real.log _),Real.exp_log (by norm_num : (0:ℝ)<4/3)] at ht
  exact Real.sqrt_eq_zero_of_nonpos (by norm_num at ht; linarith)

lemma pin_eq (t : ℝ) : pin t = ((1+Real.sqrt (4*Real.exp (-t)-3))/2)^2 := by
  unfold pin
  split
  · rfl
  · rename_i h; rw [tailSqrt h]; norm_num

lemma pout_eq (t : ℝ) : pout t = ((1-Real.sqrt (4*Real.exp (-t)-3))/2)^2 := by
  unfold pout
  split
  · rfl
  · rename_i h; rw [tailSqrt h]; norm_num

theorem pin_cont : Continuous pin := by
  rw [funext pin_eq]
  fun_prop

theorem pout_cont : Continuous pout := by
  rw [funext pout_eq]
  fun_prop

lemma law_sq {x : ℝ} (hx : 0 ≤ x) : law (x^2) = (x+x^4)/2 := by
  rw [law,Real.sqrt_sq hx]; ring

lemma prim_sq {x : ℝ} (hx : 0 ≤ x) : prim (x^2) = x^3/3+x^6/6 := by
  rw [prim, ← Real.rpow_natCast x 2,← Real.rpow_mul hx]
  norm_num
  ring

end
end TF47
