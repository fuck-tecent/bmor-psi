import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

open MeasureTheory Set
namespace SqrtCumulative
noncomputable section

def M (x : ℝ) : ℝ := (2/3)*x*Real.sqrt x

theorem contM : Continuous M := by unfold M; fun_prop

theorem rpow_three {x : ℝ} (hx : 0 ≤ x) : x^(3/2 : ℝ) = x*Real.sqrt x := by
  rw [show (3/2:ℝ) = 1/2+1 by norm_num,Real.rpow_add_one' hx (by norm_num),←Real.sqrt_eq_rpow]
  ring

theorem rpow_five {x : ℝ} (hx : 0 ≤ x) : x^(5/2 : ℝ) = x^2*Real.sqrt x := by
  rw [show (5/2:ℝ) = 3/2+1 by norm_num,Real.rpow_add_one' hx (by norm_num),rpow_three hx]
  ring

theorem sqrt_integral {t : ℝ} (ht : 0 ≤ t) : (∫ x in 0..t, Real.sqrt x) = M t := by
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num))]
  norm_num [show (1/2:ℝ)+1=3/2 by norm_num,Real.zero_rpow, rpow_three ht, M]
  <;> ring

theorem pow_integral {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in 0..t, x*Real.sqrt x) = (2/5)*t^(5/2:ℝ) := by
  have h := intervalIntegral.integral_congr (a:=0) (b:=t)
    (f:=fun x => x*Real.sqrt x) (g:=fun x => x^(3/2:ℝ))
    (μ:=volume) (fun x hx => (rpow_three ((uIcc_of_le ht ▸ hx : x ∈ Icc 0 t).1)).symm)
  rw [h,integral_rpow (Or.inl (by norm_num)),show (3/2:ℝ)+1=5/2 by norm_num,
    Real.zero_rpow (by norm_num : (5/2:ℝ)≠0)]
  ring

theorem main_integral {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in 0..t, M x) = (4/15)*t^(5/2:ℝ) := by
  simp only [M,mul_assoc,intervalIntegral.integral_const_mul,pow_integral ht]
  ring

theorem outer_moment {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in 0..t, x*Real.sqrt (t-x)) = (4/15)*t^(5/2:ℝ) := by
  have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=t)
    (fun x : ℝ => (t-x)*Real.sqrt x) t
  simp only [sub_sub_cancel,sub_self,sub_zero] at h
  rw [h]
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous (fun x : ℝ => t*Real.sqrt x)).intervalIntegrable 0 t)
    ((by fun_prop : Continuous (fun x : ℝ => x*Real.sqrt x)).intervalIntegrable 0 t),
    intervalIntegral.integral_const_mul,sqrt_integral ht,pow_integral ht,rpow_five ht,M]
  ring

private def archRoot (t x : ℝ) : ℝ := Real.sqrt x * Real.sqrt (t-x)

private theorem semicircle {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in 0..t, archRoot t x) = Real.pi/8*t^2 := by
  rcases ht.eq_or_lt with ht0 | ht
  · subst t; simp
  have c := intervalIntegral.integral_comp_mul_sub (a:=0) (b:=t)
    (fun y : ℝ => Real.sqrt (1-y^2)) (show (2/t : ℝ) ≠ 0 by positivity) 1
  have hz : (2/t)*0-1 = -1 := by ring
  have hx : (2/t)*t-1 = 1 := by field_simp; ring
  rw [hz,hx,integral_sqrt_one_sub_sq,smul_eq_mul] at c
  calc
    _ = ∫ x in 0..t, (t/2)*Real.sqrt (1-((2/t)*x-1)^2) := by
      apply intervalIntegral.integral_congr
      intro x hx'
      rw [uIcc_of_le ht.le] at hx'
      have h₀ := hx'.1
      have h₁ := sub_nonneg.mpr hx'.2
      have hid : 1-((2/t)*x-1)^2 = 4*x*(t-x)/t^2 := by field_simp; ring
      change archRoot t x = (t/2)*Real.sqrt (1-((2/t)*x-1)^2)
      rw [hid]
      apply (sq_eq_sq₀ (by unfold archRoot; positivity) (by positivity)).mp
      rw [archRoot,mul_pow,mul_pow,Real.sq_sqrt h₀,Real.sq_sqrt h₁,
        Real.sq_sqrt (by positivity)]
      field_simp
      <;> ring
    _ = _ := by rw [intervalIntegral.integral_const_mul,c]; field_simp; ring

theorem beta_moment {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in 0..t, Real.sqrt (t-x)*M x) = Real.pi/24*t^3 := by
  let a := archRoot t
  have ha : Continuous a := by change Continuous (fun x : ℝ => Real.sqrt x * Real.sqrt (t-x)); fun_prop
  have hsym := intervalIntegral.integral_comp_sub_left (a:=0) (b:=t) (fun x : ℝ => x * a x) t
  simp only [sub_self,sub_zero] at hsym
  have he (x : ℝ) : a (t-x) = a x := by dsimp [a,archRoot]; rw [sub_sub_cancel,mul_comm]
  simp only [he,sub_mul] at hsym
  rw [intervalIntegral.integral_sub (f:=fun x : ℝ => t*a x) (g:=fun x : ℝ => x*a x) ((ha.const_mul t).intervalIntegrable 0 t)
    ((continuous_id.mul ha).intervalIntegrable 0 t),intervalIntegral.integral_const_mul] at hsym
  have hh : (∫ x in 0..t, a x) = Real.pi/8*t^2 := semicircle ht
  rw [hh] at hsym
  calc
    _ = ∫ x in 0..t, (2/3)*(x*a x) := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp [a,archRoot,M]; ring
    _ = _ := by rw [intervalIntegral.integral_const_mul]; linarith only [hsym]

end
end SqrtCumulative

