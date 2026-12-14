import Conjectures.Tfc.Tf044.Beta
import Conjectures.Tfc.Tf044.RieszCalc

open MeasureTheory Set Filter Real TfcTf000
namespace TF44
variable {N : ℕ} {α : ℝ}

private theorem rowSpace {a b k : ℝ} (hn : 1 ≤ N) (hk : 0<k)
    (he : a+b = (N:ℝ)/2+k) (x : Space N) (hx : x≠0) (t : ℝ) (ht : 0<t) :
    (∫ y, row a b x t y) =
      Real.pi^((N:ℝ)/2)*Gamma k/Gamma ((N:ℝ)/2+k)*‖x‖^(-2*k)*
      (t^(a-k-1)*(1+t)^(-(a+b-2*k))) := by
  let A := t/(1+t)^2*‖x‖^2
  let z := (1+t)⁻¹ • x
  have hp := norm_pos_iff.mpr hx
  have hA : 0<A := by unfold A; positivity
  have H := (beta hn hA hk).2
  have eq : (fun y => row a b x t y) = fun y =>
      t^(a-1)*(1+t)^(-(a+b))*(A+‖y-z‖^2)^(-((N:ℝ)/2+k)) := by
    funext y
    unfold row A z
    rw [rowShift x y ht,mul_rpow (by positivity) (by positivity),he,mul_assoc]
  rw [eq,integral_const_mul,integral_sub_right_eq_self
    (fun y : Space N => (A+‖y‖^2)^(-((N:ℝ)/2+k))) z,H]
  exact rowSimplify a b k _ ht hp

private theorem convolution (hn : 1 ≤ N) (ha : 0<α) (hu : α<(N:ℝ)/2)
    (x : Space N) (hx : x≠0) :
    (∫ y, rieszKernel N α (x-y)*‖y‖^(-((N:ℝ)/2))) =
      2^(-α)*Gamma (((N:ℝ)/2-α)/2)/Gamma (((N:ℝ)/2+α)/2)*‖x‖^(α-(N:ℝ)/2) := by
  have : NeZero N := ⟨by omega⟩
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  let a := (N:ℝ)/4
  let b := ((N:ℝ)-α)/2
  let k := ((N:ℝ)/2-α)/2
  let u := α/2
  have hk : 0 < k := by unfold k; linarith
  have hb : 0 < b := by unfold b; linarith
  have hA : 0 < a := by unfold a; positivity
  have hU : 0 < u := by unfold u; positivity
  have he : a+b=(N:ℝ)/2+k := by unfold a b k; ring
  have h1 : a-k=u := by unfold a k u; ring
  have h2 : a+b-2*k=u+a := by unfold a b k u; ring
  have hh := rowSpace (a:=a) (b:=b) hn hk he x hx
  rw [h1,h2] at hh
  have hp := norm_pos_iff.mpr hx
  have gp := Gamma_pos_of_pos hk
  have gq := Gamma_pos_of_pos (add_pos (half_pos hn') hk)
  have H := rowFubini (D:=Real.pi^((N:ℝ)/2)*Gamma k/Gamma ((N:ℝ)/2+k)*‖x‖^(-2*k)) x hU hA (by positivity) hh
  rw [integral_congr_ae (rowTime hn ha hu x),integral_const_mul] at H
  have heq : (fun y => rieszKernel N α (x-y)*‖y‖^(-((N:ℝ)/2))) =ᵐ[volume]
      fun y => rieszConstant N α*(‖x-y‖^(α-(N:ℝ))*‖y‖^(-((N:ℝ)/2))) := by
    filter_upwards [(volume : Measure (Space N)).ae_ne x] with y hy
    simp only [rieszKernel,rieszKernelWithOrigin,ite_eq_right (sub_ne_zero.mpr (Ne.symm hy)),
      mul_assoc]
  rw [integral_congr_ae heq,integral_const_mul]
  have hx' := (eq_div_iff (ProbabilityTheory.beta_pos hA hb).ne').mpr
    ((mul_comm _ _).trans H)
  rw [hx',show -2*k=α-(N:ℝ)/2 by unfold k; ring,
    show ((N:ℝ)/2+α)/2=u+a by unfold u a; ring]
  change Gamma b/(Real.pi^((N:ℝ)/2)*2^α*Gamma u)*_ = 2^(-α)*Gamma k/Gamma (u+a)*_
  have g1 := Gamma_pos_of_pos hA
  have g2 := Gamma_pos_of_pos hb
  have g3 := Gamma_pos_of_pos hU
  have g4 := Gamma_pos_of_pos (add_pos hU hA)
  unfold ProbabilityTheory.beta
  rw [he,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  field_simp

theorem riesz (hn : 1 ≤ N) (ha : 0<α) (hu : α<(N:ℝ)/2) (x : Space N) (hx : x≠0) :
    Integrable (fun y => rieszKernel N α (x-y)*‖y‖^(-((N:ℝ)/2))) volume ∧
    (∫ y, rieszKernel N α (x-y)*‖y‖^(-((N:ℝ)/2))) =
      2^(-α)*Gamma (((N:ℝ)/2-α)/2)/Gamma (((N:ℝ)/2+α)/2)*‖x‖^(α-(N:ℝ)/2) := by
  have h := convolution hn ha hu x hx
  refine ⟨?_,h⟩
  by_contra bad
  have hg := Gamma_pos_of_pos (half_pos (sub_pos.mpr hu))
  have hh := Gamma_pos_of_pos (half_pos (add_pos (ha.trans hu) ha))
  have hp := norm_pos_iff.mpr hx
  rw [integral_undef bad] at h
  exact (ne_of_lt (by positivity)) h

end TF44
