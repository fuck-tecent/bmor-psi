import Mathlib
namespace GroundTilt
open MeasureTheory
set_option maxRecDepth 10000 in
theorem moment_gap {X : Type*} [MeasurableSpace X] (μ : Measure X) (v y : X → ℝ)
    (hv : ∀ x, 0 ≤ v x) (hi : Integrable v μ)
    (hi3 : Integrable (fun x => v x*(y x)^3) μ)
    (hi4 : Integrable (fun x => v x*(y x)^4) μ)
    (hm : (∫ x,v x ∂μ) = 1/2)
    (hx : (41/100 : ℝ) ≤ 5 * ∫ x,v x*(y x)^3 ∂μ) :
    let cap : ℝ := 277719101830822407068413473217364339758390514616179200088/(2:ℝ)^192
    250*Real.pi^2*(∫ x,v x*(y x)^4 ∂μ)-250*Real.pi^2*cap > Real.pi^2/72 := by
  intro cap
  let t : ℝ := 11/20
  have hh (x : X) : 4*t*(v x*y x^3) ≤ 3*(v x*y x^4)+t^4*v x := by
    have h := mul_nonneg (mul_nonneg (hv x) (sq_nonneg (y x-t)))
      (add_nonneg (sq_nonneg (y x+t)) (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) (sq_nonneg (y x))))
    nlinarith only [h]
  have h := integral_mono (hi3.const_mul (4*t)) ((hi4.const_mul 3).add (hi.const_mul (t^4))) hh
  simp only [Pi.add_apply] at h
  rw [integral_add (hi4.const_mul 3) (hi.const_mul (t^4))] at h
  simp only [integral_const_mul,hm] at h
  have hcap : cap+1/18000 < (4*t*(41/500)-t^4/2)/3 := by norm_num [cap,t]
  have hr : cap+1/18000 < ∫ x,v x*y x^4 ∂μ := by dsimp [t] at *; linarith
  have hmul := mul_lt_mul_of_pos_left hr (show 0 < 250*Real.pi^2 by positivity)
  linarith
end GroundTilt
