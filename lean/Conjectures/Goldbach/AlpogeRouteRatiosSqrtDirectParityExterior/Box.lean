import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEnvelope
import Conjectures.Goldbach.AlpogeRouteRatiosExplicitLogDerivativeTail.PolyTail
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirectParityExterior.Series

/- The Mellin envelope estimate follows SqrtActualTail.W_bound at 3f4d88d4. The two-strip integral uses BLogTail.outside_bound (PolyTail.lean, ca836ea2). -/
open Complex Set MeasureTheory
namespace SqrtDirectExterior
noncomputable section
def point (η y : ℝ) : ℂ := ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I

private theorem point_re (η y : ℝ) : (point η y).re = 1/2+η := by
  simp [point,Complex.mul_re]

private theorem point_im (η y : ℝ) : (point η y).im = y := by
  simp [point,Complex.mul_im]

def sinc (x : ℝ) : ℝ :=
  if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))

def damp (x : ℝ) : ℂ := ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)

private def W (s t : ℂ) : ℂ := Complex.Gamma (s+1/2)*Complex.Gamma (t+1/2) /
    Complex.Gamma (s+t+1)*mellin damp (s+t+1)

private def k : ℝ := 5/4

private theorem k_pos : 0 < k := by norm_num [k]

private def amp (η : ℝ) := Real.exp 20 * (20:ℝ)^(-2-2*η)

private theorem amp_pos (η : ℝ) : 0 < amp η := by unfold amp; positivity

private theorem square_root_bound (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (1+2*Real.pi*x) ≤ 1+4*x := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) hx, sq_nonneg x]

private theorem exp_bound (u v : ℝ) :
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

private theorem W_bound (η u v : ℝ) (hη : 0 < η) (hη₁ : η ≤ 1/16) :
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

def integrand (η : ℝ) (q : ℕ) (p : ℝ×ℝ) : ℝ :=
  ‖W (point η p.1) (point η p.2)*delta q*(∑' n, term q (point η p.1+point η p.2) n)‖

theorem outside_est {η : ℝ} (he : 0<η) (he' : η≤1/16) (q : ℕ) {T : ℝ} (hT : 0≤T) :
    (∫ p in BLogTail.outside T, integrand η q p) ≤
      (16*(Real.exp 20*(20:ℝ)^(-2-2*η))/η^3)*
      (8*Real.exp (-(5/4:ℝ)*T)*BLogTail.tailA (5/4) 1 0*BLogTail.tailA (5/4) 1 T) := by
  let C := 16*amp η/η^3
  have hC : 0 ≤ C := by dsimp only [C]; positivity [amp_pos η]
  have hpoly (x : ℝ) : (1+|x|)*(1+4*|x|) ≤ 2*BLogTail.poly 1 |x| := by
    unfold BLogTail.poly
    nlinarith only [abs_nonneg x]
  have dom (p : ℝ×ℝ) : integrand η q p ≤ C*BLogTail.product k 1 p := by
    have hz : (point η p.1 + point η p.2).re = 1+2*η := by rw [Complex.add_re,point_re,point_re]; ring
    have hw := W_bound η p.1 p.2 he he'
    unfold integrand
    rw [norm_mul,norm_mul]
    calc
      _ ≤ ((amp η * ((1+|p.1|)*(1+4*|p.1|)) * ((1+|p.2|)*(1+4*|p.2|)) *
          (Real.exp (-k*|p.1|)*Real.exp (-k*|p.2|)))) * 2 * (2/η^3) := by
        have hAmp := amp_pos η
        exact mul_le_mul (mul_le_mul hw (delta_bound q) (norm_nonneg _) (by positivity))
          (series_bound he q hz) (norm_nonneg _) (by positivity)
      _ ≤ ((amp η * (2*BLogTail.poly 1 |p.1|) * (2*BLogTail.poly 1 |p.2|)) *
          (Real.exp (-k*|p.1|)*Real.exp (-k*|p.2|))) * 2 * (2/η^3) := by
        have hA := amp_pos η
        have hP₁ := BLogTail.poly_nonneg (show (0:ℝ) ≤ 1 by norm_num) (abs_nonneg p.1)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hpoly p.1) hA.le) (hpoly p.2)
          (by positivity) (by positivity)
      _ = _ := by unfold C BLogTail.product BLogTail.profile; ring
  have hp := BLogTail.product_integrable (k:=k) (L:=1) k_pos (by norm_num)
  calc
    _ ≤ ∫ p in BLogTail.outside T, C*BLogTail.product k 1 p := integral_mono_of_nonneg
      (.of_forall fun p => norm_nonneg _) (hp.const_mul C).integrableOn (.of_forall dom)
    _ = C*(∫ p in BLogTail.outside T, BLogTail.product k 1 p) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (BLogTail.outside_bound k_pos (by norm_num) hT) hC
end
end SqrtDirectExterior
