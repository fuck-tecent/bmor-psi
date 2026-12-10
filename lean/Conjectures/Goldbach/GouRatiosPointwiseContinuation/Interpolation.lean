import Mathlib
open scoped Topology
open Set Complex
namespace GouInterpolation
noncomputable section

set_option maxHeartbeats 800000 in
theorem polynomial_gaussian_bound (D y : ℝ) (hD : 0 ≤ D) :
    (1 + |y|) ^ D * Real.exp (-y^2) ≤ Real.exp (D^2/4) := by
  have hy : 0 < 1 + |y| := by positivity
  have hl : Real.log (1 + |y|) ≤ |y| := by
    simpa using Real.log_le_sub_one_of_pos hy
  rw [Real.rpow_def_of_pos hy, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_right hl hD
  have hs := sq_nonneg (|y| - D/2)
  nlinarith [sq_abs y]

def damp (F : ℂ → ℂ) (z : ℂ) : ℂ := Complex.exp (z^2) * F z

set_option maxHeartbeats 800000 in
theorem damp_bounded {F : ℂ → ℂ} {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hf : ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 (1/8), ‖F z‖ ≤ A*(1+|z.im|)^D) :
    BddAbove ((norm ∘ damp F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 (1/8)) := by
  refine ⟨A * Real.exp (1/64) * Real.exp (D^2/4), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz' : 0 ≤ z.re ∧ z.re ≤ 1/8 := hz
  have hzr : z.re^2 ≤ 1/64 := by nlinarith
  change ‖damp F z‖ ≤ _
  rw [damp, norm_mul, Complex.norm_exp]
  have hre : (z^2).re = z.re^2-z.im^2 := by simp [pow_two, Complex.mul_re]
  rw [hre]
  calc Real.exp (z.re^2-z.im^2) * ‖F z‖ ≤ Real.exp (z.re^2-z.im^2) * (A*(1+|z.im|)^D) :=
      mul_le_mul_of_nonneg_left (hf z hz) (Real.exp_pos _).le
    _ = A * Real.exp (z.re^2) * ((1+|z.im|)^D * Real.exp (-z.im^2)) := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    _ ≤ A * Real.exp (1/64) * Real.exp (D^2/4) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hzr) hA)
        (polynomial_gaussian_bound D z.im hD) (by positivity) (by positivity)

set_option maxHeartbeats 800000 in
theorem power_interpolation {F : ℂ → ℂ} {q C ω ε d : ℝ}
    (hq : 0 < q) (hC : 0 < C) (hd0 : 0 ≤ d) (hd8 : d ≤ 1/8)
    (han : DiffContOnCl ℂ (damp F) (Complex.HadamardThreeLines.verticalStrip 0 (1/8)))
    (hbound : BddAbove ((norm ∘ damp F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 (1/8)))
    (hleft : ∀ z : ℂ, z.re=0 → ‖damp F z‖ ≤ C*q^(-ω+ε))
    (hright : ∀ z : ℂ, z.re=1/8 → ‖damp F z‖ ≤ C*q^(2+ε)) :
    ‖F d‖ ≤ C*q^(-ω+8*d*(2+ω)+ε) := by
  have hdmem : (d:ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 (1/8) := ⟨hd0,hd8⟩
  have hi := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (by norm_num : (0:ℝ)<1/8) hdmem han hbound hleft hright
  have ht : (d-0)/(1/8-0) = 8*d := by ring
  simp only [Complex.ofReal_re, sub_zero, div_div, div_one, one_div] at hi
  have hiden : (C*q^(-ω+ε))^(1-8*d) * (C*q^(2+ε))^(8*d) =
      C*q^(-ω+8*d*(2+ω)+ε) := by
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hq.le _),
      Real.mul_rpow hC.le (Real.rpow_nonneg hq.le _),
      ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le]
    calc
      _ = (C^(1-8*d)*C^(8*d)) * (q^((-ω+ε)*(1-8*d))*q^((2+ε)*(8*d))) := by ring
      _ = _ := by rw [← Real.rpow_add hC, ← Real.rpow_add hq]; ring_nf; simp; ring
  have hi' : ‖damp F (d:ℂ)‖ ≤ C*q^(-ω+8*d*(2+ω)+ε) := by
    have he : d / (8:ℝ)⁻¹ = 8*d := by ring
    rw [he, hiden] at hi
    exact hi
  apply le_trans ?_ hi'
  rw [damp, norm_mul, Complex.norm_exp]
  have hr : ((d:ℂ)^2).re = d^2 := by simp [pow_two]
  rw [hr]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (sq_nonneg d))

set_option maxHeartbeats 800000 in
theorem power_interpolation_general {F : ℂ → ℂ} {q C ω ε d M : ℝ}
    (hq : 0 < q) (hC : 0 < C) (hd0 : 0 ≤ d) (hd8 : d ≤ 1/8)
    (han : DiffContOnCl ℂ (damp F) (Complex.HadamardThreeLines.verticalStrip 0 (1/8)))
    (hbound : BddAbove ((norm ∘ damp F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 (1/8)))
    (hleft : ∀ z : ℂ, z.re=0 → ‖damp F z‖ ≤ C*q^(-ω+ε))
    (hright : ∀ z : ℂ, z.re=1/8 → ‖damp F z‖ ≤ C*q^(M+ε)) :
    ‖F d‖ ≤ C*q^(-ω+8*d*(M+ω)+ε) := by
  have hdmem : (d:ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 (1/8) := ⟨hd0,hd8⟩
  have hi := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (by norm_num : (0:ℝ)<1/8) hdmem han hbound hleft hright
  have ht : (d-0)/(1/8-0) = 8*d := by ring
  simp only [Complex.ofReal_re, sub_zero, div_div, div_one, one_div] at hi
  have hiden : (C*q^(-ω+ε))^(1-8*d) * (C*q^(M+ε))^(8*d) =
      C*q^(-ω+8*d*(M+ω)+ε) := by
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hq.le _),
      Real.mul_rpow hC.le (Real.rpow_nonneg hq.le _),
      ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le]
    calc
      _ = (C^(1-8*d)*C^(8*d)) * (q^((-ω+ε)*(1-8*d))*q^((M+ε)*(8*d))) := by ring
      _ = _ := by rw [← Real.rpow_add hC, ← Real.rpow_add hq]; ring_nf; simp; ring
  have hi' : ‖damp F (d:ℂ)‖ ≤ C*q^(-ω+8*d*(M+ω)+ε) := by
    have he : d / (8:ℝ)⁻¹ = 8*d := by ring
    rw [he, hiden] at hi
    exact hi
  apply le_trans ?_ hi'
  rw [damp, norm_mul, Complex.norm_exp]
  have hr : ((d:ℂ)^2).re = d^2 := by simp [pow_two]
  rw [hr]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (sq_nonneg d))

end
end GouInterpolation
