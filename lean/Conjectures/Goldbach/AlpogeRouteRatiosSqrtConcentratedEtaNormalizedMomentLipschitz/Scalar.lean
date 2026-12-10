import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFiniteZeroLaplaceDensity.Basic

namespace EtaMoment
open MeasureTheory Set
noncomputable section
def t (η u : ℝ) := 1-Real.exp (-(5/2-η)*u)
def den (u : ℝ) := 1-Real.exp (-2*u)
def bg (a u : ℝ) := Real.exp (-(1/2+a)*u)/den u

theorem den_pos {u : ℝ} (hu : 0<u) : 0<den u :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

theorem amp_point {u η a k : ℝ} (hu : 0<u) (ha : 0≤a) (he : 0<η) (he' : η≤1/16)
    (z : ℂ) (hz : ‖z‖≤k) : ‖(t η u:ℂ)*(z+(bg a u:ℂ))‖ ≤ k+5/4 := by
  have hn : 0≤t η u := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (by linarith : 0≤5/2-η) hu.le]))
  have ht : t η u≤1 := by unfold t; linarith [Real.exp_pos (-(5/2-η)*u)]
  have hbg : 0≤bg a u := div_nonneg (Real.exp_pos _).le (den_pos hu).le
  have hd := (ZeroLaplace.density_le (b:=0) (d:=5/2-η) hu (by linarith) (by linarith)).2
  have ht' : t η u / den u ≤ 5/4 := by simpa [ZeroLaplace.density,t,den] using hd
  have h1 : Real.exp (-(1/2+a)*u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha hu.le])
  have hb : t η u * bg a u ≤ 5/4 := by
    calc
      _ = (t η u / den u) * Real.exp (-(1/2+a)*u) := by unfold bg;ring
      _ ≤ t η u / den u := mul_le_of_le_one_right (div_nonneg hn (den_pos hu).le) h1
      _ ≤ _ := ht'
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
  have hsum := norm_add_le z (bg a u:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hbg] at hsum
  exact (mul_le_mul_of_nonneg_left hsum hn).trans (by
    rw [mul_add]; linarith [mul_le_of_le_one_left (norm_nonneg z) ht])

theorem ordered {η ξ u : ℝ} (hu : 0<u) (h : η≤ξ) (hξ : ξ≤1/16) :
    |t η u-t ξ u| ≤ u*Real.exp (-2*u)*|η-ξ| := by
  have hid : Real.exp (-(5/2-η)*u) = Real.exp (-(5/2-ξ)*u)*Real.exp (-((ξ-η)*u)) := by
    rw [← Real.exp_add];congr 1;ring
  have h0 : 0≤(ξ-η)*u := mul_nonneg (sub_nonneg.mpr h) hu.le
  have h1 : Real.exp (-((ξ-η)*u))≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 1-Real.exp (-((ξ-η)*u)) ≤ (ξ-η)*u := by linarith [Real.add_one_le_exp (-((ξ-η)*u))]
  have h3 : Real.exp (-(5/2-ξ)*u) ≤ Real.exp (-2*u) := Real.exp_le_exp.mpr (by
    nlinarith only [mul_nonneg (show 0≤(5/2-ξ)-2 by linarith) hu.le])
  have heq : t η u-t ξ u = Real.exp (-(5/2-ξ)*u)*(1-Real.exp (-((ξ-η)*u))) := by
    unfold t;rw [hid];ring
  rw [heq,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h1)),abs_of_nonpos (sub_nonpos.mpr h)]
  exact (mul_le_mul h3 h2 (sub_nonneg.mpr h1) (Real.exp_pos _).le).trans_eq (by ring)

theorem diff_point {u η ξ a k : ℝ} (hu : 0<u) (ha : 0≤a) (he : η≤1/16) (hx : ξ≤1/16)
    (z : ℂ) (hz : ‖z‖≤k) :
    ‖((t η u:ℂ)-(t ξ u:ℂ))*(z+(bg a u:ℂ))‖ ≤
      ((k+1)*(u*Real.exp (-2*u))+(1/2)*Real.exp (-2*u))*|η-ξ| := by
  have ht : |t η u-t ξ u| ≤ u*Real.exp (-2*u)*|η-ξ| := by
    rcases le_total η ξ with h|h
    · exact ordered hu h hx
    · simpa only [abs_sub_comm (t ξ u), abs_sub_comm ξ] using ordered hu h he
  have hdu : u≤(u+1/2)*den u := by
    have h := Real.add_one_le_exp (2*u)
    have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (-2*u)).le
    rw [← Real.exp_add,show 2*u+ -2*u = 0 by ring,Real.exp_zero] at hh
    unfold den;linarith
  have hbg : 0≤bg a u := div_nonneg (Real.exp_pos _).le (den_pos hu).le
  have h1 : Real.exp (-(1/2+a)*u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha hu.le])
  have hb : u * bg a u ≤ u+1/2 := by
    rw [bg,← mul_div_assoc,div_le_iff₀ (den_pos hu)]
    exact (mul_le_of_le_one_right hu.le h1).trans hdu
  have hs := norm_add_le z (bg a u:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hbg] at hs
  rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hsum : u*(‖z‖+bg a u) ≤ (k+1)*u+1/2 := by
    linarith [mul_le_mul_of_nonneg_left hz hu.le]
  calc
    _ ≤ (u*Real.exp (-2*u)*|η-ξ|)*(‖z‖+bg a u) := mul_le_mul ht hs (norm_nonneg _) (by positivity)
    _ = (u*(‖z‖+bg a u))*(Real.exp (-2*u)*|η-ξ|) := by ring
    _ ≤ ((k+1)*u+1/2)*(Real.exp (-2*u)*|η-ξ|) := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by ring
end
end EtaMoment
