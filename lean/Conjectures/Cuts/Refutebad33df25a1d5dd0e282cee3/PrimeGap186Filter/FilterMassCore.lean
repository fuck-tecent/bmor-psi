import Mathlib
import Conjectures.Cuts.Refutebad33df25a1d5dd0e282cee3.PrimeGap186Filter.FilterBernoulliCore

section
namespace Physical186.Coarse
open Finset Polynomial
noncomputable section

def massKernel : ℂ[X] :=
  2*X * ∑ i ∈ range 20, (((1+X)^2*C (4⁻¹:ℂ))^(39-i) *
    (-(1-X)^2*C (4⁻¹:ℂ))^i * (Nat.choose 39 i:ℂ[X]))

private theorem unit_mul_sq {z : ℂ} (hz : ‖z‖=1) :
    (1+z)^2 = z*((‖1+z‖^2:ℝ):ℂ) := by
  have hn : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    norm_num
  rw [Complex.sq_norm,← Complex.mul_conj,map_add,map_one]
  linear_combination -(1+z) * hn

private theorem pointFactors {z : ℂ} (hz : ‖z‖=1) :
    (1+z)^2*(4:ℂ)⁻¹ = z * ((‖1+z‖^2/4:ℝ):ℂ) ∧
    -(1-z)^2*(4:ℂ)⁻¹ = z * ((‖1-z‖^2/4:ℝ):ℂ) := by
  constructor
  · rw [unit_mul_sq hz]
    push_cast
    ring
  · rw [sub_eq_add_neg,unit_mul_sq (z := -z) (by rwa [norm_neg])]
    push_cast
    ring

theorem massKernel_eval {z : ℂ} (hz : ‖z‖=1) :
    massKernel.eval z / z^40 / 2 = (massFilter z:ℂ) := by
  have hne : z ≠ 0 := by intro h; simp [h] at hz
  have he : massKernel.eval z = 2*z^40*(massFilter z:ℂ) := by
    rw [massKernel,eval_mul,eval_mul,eval_X,eval_ofNat,eval_finsetSum]
    unfold massFilter bern
    rw [Complex.ofReal_sum,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [eval_mul,eval_pow,eval_add,eval_one,eval_X,eval_C,eval_neg,eval_sub,
      eval_natCast,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow]
    rw [(pointFactors hz).1,(pointFactors hz).2,mul_pow,mul_pow]
    have h : 40 = 1+((39-i)+i) := by have := mem_range.mp hi;omega
    rw [h,pow_add,pow_add z (39-i)]
    ring
  rw [he]
  field_simp

end
end Physical186.Coarse
end

