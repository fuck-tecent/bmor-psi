import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLogDerivativeAnchorExterior.Moment
import Mathlib

open AnchorExteriorMoment
namespace ConcentratedExterior
noncomputable section

abbrev rate : ℝ := 9/20
abbrev coeff : ℝ × ℝ := (16,1)
def height (q : ℝ) := 80*Real.log (2*q)+440
def scale (q η : ℝ) := q*(Real.log (2*q)/η)^2*(2:ℝ)^122

private lemma tail_le (x : ℝ) (hx : 0 ≤ x) :
    tailA rate coeff x ≤ (2:ℝ)^12*(1+x)^3 := by
  norm_num [tailA,rate,coeff]
  nlinarith only [hx,sq_nonneg x,pow_nonneg hx 3]

private lemma decay (R : ℝ) (hR : 1 ≤ R) :
    Real.exp (-rate*(80*Real.log R+440)) ≤ 1/((2:ℝ)^280*R^36) := by
  have hp : 0 < R := by linarith
  have hn (x : ℝ) (hx : 0<x) (n : ℕ) : Real.exp ((n:ℝ)*Real.log x) = x^n := by
    rw [Real.exp_nat_mul,Real.exp_log hx]
  calc
    _ ≤ Real.exp (-(280*Real.log 2 + 36*Real.log R)) := Real.exp_le_exp.mpr (by
      dsimp [rate];linarith only [Real.log_two_lt_d9])
    _ = _ := by
      rw [Real.exp_neg,Real.exp_add,show Real.exp (280*Real.log 2)=(2:ℝ)^280 from hn 2 (by norm_num) 280,
        show Real.exp (36*Real.log R)=R^36 from hn R hp 36,one_div]

set_option maxRecDepth 6000 in
theorem tail_budget (q η : ℝ) (hq : 3 ≤ q) (he : 0 < η) :
    scale q η * (8*Real.exp (-rate*height q)*tailA rate coeff 0*tailA rate coeff (height q)) ≤
      1/((2:ℝ)^90*q^2*η^2) := by
  let R := 2*q
  have hR : 1 ≤ R := by dsimp [R];linarith
  have hp : 0 < R := by linarith
  have hq0 : 0 < q := by linarith
  have hL : 0 ≤ Real.log R := Real.log_nonneg hR
  have hLR : Real.log R ≤ R := (Real.log_le_sub_one_of_pos hp).trans (by linarith)
  have hH : 0 ≤ height q := by change 0 ≤ 80*Real.log R+440;linarith
  have hh : 1+height q ≤ 1024*R := by change 1+(80*Real.log R+440) ≤ 1024*R;linarith
  have ht0 : tailA rate coeff 0 ≤ 2^12 := by simpa using tail_le 0 le_rfl
  have ht : tailA rate coeff (height q) ≤ 2^12*(1024*R)^3 :=
    (tail_le _ hH).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 3) (by norm_num))
  have hn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ tailA rate coeff t := by
    unfold tailA; dsimp [rate,coeff]; positivity
  have hqR : q ≤ R := by dsimp [R];linarith
  have hqp : q^2 ≤ R^30 := (pow_le_pow_left₀ hq0.le hqR 2).trans
    (pow_le_pow_right₀ hR (by omega))
  unfold scale
  change q*(Real.log R/η)^2*2^122*(8*_ * _ * _) ≤ _
  calc
    _ ≤ R*(R/η)^2*2^122*(8*(1/((2:ℝ)^280*R^36))*2^12*(2^12*(1024*R)^3)) := by
      have hdec := decay R hR
      change Real.exp (-rate*height q) ≤ _ at hdec
      have h0 := hn 0 le_rfl
      have h1 := hn _ hH
      gcongr
    _ ≤ _ := by
      field_simp
      nlinarith only [hqp, pow_nonneg hp.le 30]
end
end ConcentratedExterior
