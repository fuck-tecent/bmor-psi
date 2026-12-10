import Conjectures.Goldbach.AlpogeRouteRatiosExplicitReflectedExterior
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEnvelope

open Set Filter MeasureTheory Complex ReflectedExteriorW
namespace SqrtReflected
noncomputable section

def W (s t : ℂ) : ℂ :=
  Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
    Complex.Gamma (s+t+1) * mellin weight (s+t+1)

theorem shifted (s t : ℂ) : W s t = rawW (s+1/2) (t+1/2) := by
  unfold W rawW
  rw [show s+1/2+(t+1/2)=s+t+1 by ring]

/-- 用指数衰减中多出的 1/64 吸收平方根因子。 -/
private theorem envelope_factor {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (1+x^2)*Real.sqrt (1+2*Real.pi*x) ≤ (1+x)*(12*Real.exp (x/64)) := by
  apply mul_le_mul _ _ (Real.sqrt_nonneg _) (by positivity)
  · apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith⟩
  · calc
      Real.sqrt (1+2*Real.pi*x) ≤ 12*(1+x/64) := by
        apply Real.sqrt_le_iff.mpr
        refine ⟨by positivity, ?_⟩
        nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le hx, sq_nonneg (x-50)]
      _ ≤ _ := by linarith [Real.add_one_le_exp (x/64)]

theorem bound (η u v : ℝ) (hη : 0 < η) (htop : η ≤ 1/16) :
    ‖W (point η u) (point η v)‖ ≤
      144 * (Real.exp 20 * (20:ℝ)^(-2-2*η)) * (1+|u|)*(1+|v|) *
        Real.exp (-(5/4)*(|u|+|v|)) := by
  let s := point η u
  let t := point η v
  have hline (y : ℝ) : 1/2 ≤ (point η y).re ∧ (point η y).re ≤ 3/2 := by rw [point_re]; constructor <;> linarith
  have h := Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEnvelope s t
    (hline u).1 (hline u).2 (hline v).1 (hline v).2
  dsimp only at h
  have hSinc (x : ℝ) :
      (if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))) =
        Real.sinc (Real.pi*(x-1)) := by
    by_cases hx : x=1
    · simp [hx]
    · rw [ite_eq_right hx,Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx))]
  simp_rw [hSinc] at h
  change ‖W s t‖ ≤ _ at h
  have hre : -((s+t).re+1) = -2-2*η := by simp only [s,t,Complex.add_re,point_re]; ring
  simp only [hre,s,t,Complex.add_im,point_im] at h
  let M := Real.exp 20 * (20:ℝ)^(-2-2*η)
  let D := -(Real.pi/2)*(|u|+|v|)+Real.arctan (Real.pi/10)*|u+v|
  have hM : 0≤M := by unfold M; positivity
  have hD : |u|/64+|v|/64+D ≤ -(5/4)*(|u|+|v|) := by
    unfold D
    have hθ := Real.arctan_nonneg.mpr (by positivity : 0≤Real.pi/10)
    have h₁ := mul_le_mul_of_nonneg_left (abs_add_le u v) hθ
    have h₂ := mul_le_mul_of_nonneg_right ReflectedExteriorConstants.exp_gap (add_nonneg (abs_nonneg u) (abs_nonneg v))
    linarith only [h₁,h₂]
  have hpair := mul_le_mul (envelope_factor (abs_nonneg u)) (envelope_factor (abs_nonneg v))
    (by positivity) (by positivity)
  calc
    _ ≤ _ := h
    _ ≤ M * (((1+|u|)*(12*Real.exp (|u|/64)))*((1+|v|)*(12*Real.exp (|v|/64)))) * Real.exp D := by
      simpa only [M,D,mul_assoc] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpair hM) (Real.exp_pos D).le
    _ = 144*M*(1+|u|)*(1+|v|)*Real.exp (|u|/64+|v|/64+D) := by rw [Real.exp_add (|u|/64+|v|/64) D,Real.exp_add (|u|/64) (|v|/64)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hD) (by positivity)
end
end SqrtReflected
