import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEnvelope
/- Kernel estimate adapted from SqrtDirectParityExterior.Box.W_bound, which follows SqrtActualTail.W_bound at 3f4d88d4. -/
open Complex Set MeasureTheory
namespace AnchorExterior
noncomputable section
def point (η y : ℝ) : ℂ := ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I

theorem point_re (η y : ℝ) : (point η y).re = 1/2+η := by
  simp [point,Complex.mul_re]

theorem point_im (η y : ℝ) : (point η y).im = y := by
  simp [point,Complex.mul_im]

def sinc (x : ℝ) : ℝ :=
  if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))

def damp (x : ℝ) : ℂ := ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)

def W (s t : ℂ) : ℂ := Complex.Gamma (s+1/2)*Complex.Gamma (t+1/2) /
    Complex.Gamma (s+t+1)*mellin damp (s+t+1)

def k : ℝ := 5/4

theorem k_pos : 0 < k := by norm_num [k]

def amp (η : ℝ) := Real.exp 20 * (20:ℝ)^(-2-2*η)

theorem amp_pos (η : ℝ) : 0 < amp η := by unfold amp; positivity

theorem square_root_bound (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (1+2*Real.pi*x) ≤ 1+4*x := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) hx, sq_nonneg x]

theorem exp_bound (u v : ℝ) :
    Real.exp (-(Real.pi/2)*(|u|+|v|)+Real.arctan (Real.pi/10)*|u+v|) ≤
      Real.exp (-k*|u|)*Real.exp (-k*|v|) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ha : 0 ≤ Real.arctan (Real.pi/10) := Real.arctan_nonneg.mpr (by positivity)
  have hθ := Real.arctan_le_self (show 0 ≤ Real.pi/10 by positivity)
  have hd : k ≤ Real.pi/2-Real.arctan (Real.pi/10) := by
    unfold k
    linarith [Real.pi_gt_d2]
  nlinarith [mul_nonneg ha (sub_nonneg.mpr (abs_add_le u v)),
    mul_nonneg (sub_nonneg.mpr hd) (add_nonneg (abs_nonneg u) (abs_nonneg v))]

theorem W_bound (η u v : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1/16) :
    ‖W (point η u) (point η v)‖ ≤ amp η *
      ((1+|u|)*(1+4*|u|))*((1+|v|)*(1+4*|v|))*
      (Real.exp (-k*|u|)*Real.exp (-k*|v|)) := by
  have h := Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEnvelope (point η u) (point η v)
    (by rw [point_re]; linarith) (by rw [point_re]; linarith)
    (by rw [point_re]; linarith) (by rw [point_re]; linarith)
  change ‖W _ _‖ ≤ _ at h
  have hr : -((point η u+point η v).re+1) = -2-2*η := by simp only [Complex.add_re,point_re]; ring
  rw [hr,Complex.add_im,point_im,point_im] at h
  have hh (x : ℝ) : Real.sqrt (1+|x|^2) * Real.sqrt (1+2*Real.pi*|x|) ≤
      (1+|x|)*(1+4*|x|) := by
    apply mul_le_mul _ (square_root_bound _ (abs_nonneg _)) (Real.sqrt_nonneg _) (by positivity)
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg x]
  apply h.trans
  apply mul_le_mul _ (exp_bound u v) (Real.exp_pos _).le (by positivity [amp_pos η])
  apply mul_le_mul _ (hh v) (by positivity) (by positivity [amp_pos η])
  exact mul_le_mul_of_nonneg_left (hh u) (amp_pos _).le

end
end AnchorExterior
