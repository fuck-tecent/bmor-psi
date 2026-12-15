import Conjectures.Goldbach.Anon16Fermat5p19.PrimeScore

namespace Fermat519.Analytic
open Real
open Fermat519.Strip

private theorem tanh_ratioP (z : ℝ) :
    tanh z = (1-exp (-(2*z)))/(1+exp (-(2*z))) := by
  have ha : exp z * exp (-(2*z)) = exp (-z) := by rw [← exp_add]; congr 1; ring
  rw [Real.tanh_eq, ← ha]
  field_simp

theorem primeMultiplier {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 13*log 2) :
    (99/100:ℝ)*(2/(1+exp x)) ≤
      exp (-(1001/1000*x))*(1+tanh ((1001/1000-1/2)*x)) := by
  have hl : 13*log 2 < 10 := by linarith [Real.log_two_lt_d9]
  have hE : (99/100:ℝ) ≤ exp (-((1/1000)*x)) := by
    linarith [add_one_le_exp (-((1/1000)*x))]
  have hD : exp (-(2*((1001/1000-1/2)*x))) ≤ exp (-x) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have ha : 1+tanh ((1001/1000-1/2)*x) =
       2/(1+exp (-(2*((1001/1000-1/2)*x)))) := by
    rw [tanh_ratioP]; field_simp; ring
  have hb : 2/(1+exp x) = exp (-x)*(2/(1+exp (-x))) := by
    rw [Real.exp_neg]
    have h := Real.exp_pos x
    field_simp <;> ring
  have hc : exp (-(1001/1000*x)) = exp (-x)*exp (-((1/1000)*x)) := by
    rw [← exp_add]; congr 1; ring
  rw [ha,hb,hc]
  have h1 : exp (-x)*(99/100:ℝ) ≤ exp (-x)*exp (-((1/1000)*x)) :=
    mul_le_mul_of_nonneg_left hE (exp_pos _).le
  have h2 : 2/(1+exp (-x)) ≤ 2/(1+exp (-(2*((1001/1000-1/2)*x)))) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc
    _ = (exp (-x)*(99/100:ℝ))*(2/(1+exp (-x))) := by ring
    _ ≤ _ := mul_le_mul h1 h2 (by positivity) (by positivity)

end Fermat519.Analytic
