import Mathlib

namespace TF085
open MeasureTheory

private lemma scalar_log {x y L J c : ℝ} (hx : x = Real.exp (c+L)) (hy : y = Real.exp (c+J)) :
    x*y*(L-J) ≤ x*(x-y) := by
  have hx' : 0<x := hx.symm ▸ Real.exp_pos _
  have hy' : 0<y := hy.symm ▸ Real.exp_pos _
  have h := Real.log_le_sub_one_of_pos (div_pos hx' hy')
  rw [Real.log_div hx'.ne' hy'.ne',show Real.log x = c+L by rw [hx,Real.log_exp],
      show Real.log y = c+J by rw [hy,Real.log_exp]] at h
  have hb : y*(L-J) ≤ x-y := by
    have ht := (le_div_iff₀ hy').mp (show L-J+1 ≤ x/y by linarith)
    linarith
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb hx'.le

private lemma secant_bound {x y L J c d z : ℝ}
    (hx : x = Real.exp (c+L)) (hy : y = Real.exp (c+J)) (he : x-y=d*z) :
    |(x^2*L-y^2*J)-(d*(z*(x*L+y*J)) + (x^2-y^2)/2)| ≤ d^2*z^2 := by
  rw [← mul_pow,← he]
  have hu := scalar_log hx hy
  have hl := scalar_log hy hx
  rw [← mul_assoc d,← he]
  apply abs_le.mpr
  constructor <;> nlinarith only [hu,hl,sq_nonneg (x-y)]

lemma secant_moments {A B H L J : ℝ → ℝ} {δ : ℝ} (hd : 0 < δ)
    (hA : MemLp A 2 volume) (hB : MemLp B 2 volume) (hH : MemLp H 2 volume)
    (hAL : MemLp (fun t => A t*L t) 2 volume)
    (hBJ : MemLp (fun t => B t*J t) 2 volume)
    (hAn : (∫ t, (A t)^2) = 1) (hBn : (∫ t, (B t)^2) = 1)
    (hEn : (∫ t, (A t)^2*L t) = 0) (hFn : (∫ t, (B t)^2*J t) = 0)
    (hN : (∫ t, (H t)^2) = 1)
    (hD : ∀ t, A t-B t=δ*H t) (c : ℝ → ℝ)
    (hAe : ∀ t, A t=Real.exp (c t+L t)) (hBe : ∀ t, B t=Real.exp (c t+J t)) :
    (∫ t, H t*(A t+B t)) = 0 ∧ |∫ t, H t*(A t*L t+B t*J t)| ≤ δ := by
  have hAB := hA.integrable_sq.sub hB.integrable_sq
  have h0 : (∫ t, (A t)^2-(B t)^2) = 0 := by
    rw [integral_sub hA.integrable_sq hB.integrable_sq,hAn,hBn,sub_self]
  constructor
  · have h (t) : (A t)^2-(B t)^2 = δ*(H t*(A t+B t)) := by
      rw [← mul_assoc,← hD];ring
    simp only [h,integral_const_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hd.ne'
  have int {f g : ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp (fun t => f t*g t) 2 volume) :
      Integrable (fun t => f t^2*g t) volume := by
    simp only [sq,mul_assoc];exact hf.integrable_mul hg
  have iA := int hA hAL
  have iB := int hB hBJ
  have iH : Integrable (fun t => δ*(H t*(A t*L t+B t*J t))) volume :=
    (hH.integrable_mul (hAL.add hBJ)).const_mul _
  have iD : Integrable (fun t => (A t^2-B t^2)/2) volume := hAB.div_const _
  have hl := abs_integral_le_integral_abs (μ := volume)
    (f := fun t => (A t^2*L t-B t^2*J t) - (δ*(H t*(A t*L t+B t*J t)) + (A t^2-B t^2)/2))
  have hh := hl.trans (integral_mono ((iA.sub iB).sub (iH.add iD)).abs
    (hH.integrable_sq.const_mul (δ^2)) (fun t => secant_bound (hAe t) (hBe t) (hD t)))
  erw [integral_sub (iA.sub iB) (iH.add iD), integral_sub iA iB, integral_add iH iD,
    integral_div,h0,hEn,hFn,integral_const_mul,integral_const_mul,hN,sub_zero,zero_div,add_zero] at hh
  rw [zero_sub,abs_neg,abs_mul,abs_of_pos hd,mul_one,sq] at hh
  exact (mul_le_mul_iff_right₀ hd).mp hh

end TF085
