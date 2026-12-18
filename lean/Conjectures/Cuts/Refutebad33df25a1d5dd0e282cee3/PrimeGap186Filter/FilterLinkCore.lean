import Mathlib
import Conjectures.Cuts.Refutebad33df25a1d5dd0e282cee3.PrimeGap186Filter.FilterNumeratorCore

section
namespace Physical186.Coarse
open Finset FilterCheck
open Polynomial hiding map_mul map_pow
noncomputable section

theorem kernelNumer_eval (z : ℂ) :
    (kernelNumerPoly.map (Int.castRingHom ℂ)).eval z = polynomial z kernelList := by
  rw [kernelNumerPoly,Polynomial.map_sum,eval_finsetSum,polynomial_sum]
  change (∑ i ∈ range 81, _) = ∑ i ∈ range 81, _
  apply Finset.sum_congr rfl
  intro i h
  rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,map_X,eval_mul,eval_C,eval_pow,eval_X]
  rfl

theorem massKernel_eq :
    massKernel = C ((2:ℂ)⁻¹)^74 * kernelNumerPoly.map (Int.castRingHom ℂ) := by
  apply Polynomial.funext
  intro z
  have h : z * (∑ i ∈ range 20, ((1+z)^2)^(39-i)*(-(1-z)^2)^i*(Nat.choose 39 i:ℂ))
      = 8 * polynomial z kernelList := by
    have he := congrArg (polynomial z) checked
    rw [polynomial_append_zero,polynomial,Int.cast_zero,zero_add,polynomial_maskRows,polynomial_scale] at he
    norm_num only [Int.cast_ofNat] at he
    exact he
  rw [eval_mul,eval_pow,eval_C,kernelNumer_eval,massKernel,eval_mul,eval_mul,eval_X,eval_ofNat,eval_finsetSum]
  have he (i : ℕ) (hi : i ∈ range 20) :
      eval z (((1+X)^2*C (4⁻¹:ℂ))^(39-i) *
        (-(1-X)^2*C (4⁻¹:ℂ))^i * (Nat.choose 39 i:ℂ[X])) =
      ((4:ℂ)⁻¹)^39 * (((1+z)^2)^(39-i)*(-(1-z)^2)^i*(Nat.choose 39 i:ℂ)) := by
    simp only [eval_mul,eval_pow,eval_add,eval_sub,eval_X,eval_C,eval_neg,eval_one,
      eval_natCast,mul_pow]
    have h4 : ((4:ℂ)⁻¹)^39=((4:ℂ)⁻¹)^(39-i)*((4:ℂ)⁻¹)^i := by
      rw [← pow_add,show 39-i+i=39 by have := mem_range.mp hi;omega]
    rw [h4]
    ring
  rw [Finset.sum_congr rfl he,← Finset.mul_sum]
  rw [mul_mul_mul_comm (2:ℂ) z ((4:ℂ)⁻¹^39),h]
  ring

theorem massKernel4_eq :
    massKernel4 = C ((2:ℂ)⁻¹)^296 * kernelNumerPoly4.map (Int.castRingHom ℂ) := by
  simp only [massKernel4,kernelNumerPoly4,massKernel_eq,Polynomial.map_mul,Polynomial.map_expand,
    map_mul,map_pow,expand_C]
  ring
end
end Physical186.Coarse
end

