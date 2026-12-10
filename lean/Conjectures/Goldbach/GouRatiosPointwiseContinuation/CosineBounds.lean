import Mathlib
open scoped Topology
open Complex Set
namespace GouCosineBounds
noncomputable section

theorem cos_real_part (z:ℂ) : (Complex.cos z).re=Real.cos z.re*Real.cosh z.im := by
  rw [Complex.cos,Complex.div_ofNat_re,Complex.add_re,Complex.exp_re,Complex.exp_re]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im,
    mul_zero,mul_one,zero_sub,sub_zero,add_zero,Real.cos_neg,neg_neg]
  rw [Real.cosh_eq]
  ring

theorem cos_norm_upper (z:ℂ) : ‖Complex.cos z‖≤Real.exp |z.im| := by
  rw [Complex.cos,norm_div]
  simp only [show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  apply (norm_add_le _ _).trans
  rw [Complex.norm_exp,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.neg_im,mul_zero,mul_one,zero_sub,neg_neg]
  have h1:=Real.exp_le_exp.mpr (neg_le_abs z.im)
  have h2:=Real.exp_le_exp.mpr (le_abs_self z.im)
  linarith

theorem cos_norm_lower (z:ℂ) : |Real.cos z.re| *Real.exp |z.im|/2≤‖Complex.cos z‖ := by
  have hc : Real.exp |z.im|/2≤Real.cosh z.im := by
    rw [← Real.cosh_abs,Real.cosh_eq]
    have hh:=Real.exp_pos (-|z.im|)
    linarith
  calc
    _ = |Real.cos z.re| *(Real.exp |z.im|/2) := by ring
    _ ≤ |Real.cos z.re| *Real.cosh z.im := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
    _ = |(Complex.cos z).re| := by rw [cos_real_part,abs_mul,abs_of_pos (Real.cosh_pos _)]
    _ ≤ _ := Complex.abs_re_le_norm _

theorem real_cos_ne {η u:ℝ} (hη:0<η) (hu0:1+η≤u) (hu1:u≤2-η) :
    Real.cos (Real.pi*u/2)≠0 := by
  apply ne_of_lt
  apply Real.cos_neg_of_pi_div_two_lt_of_lt <;> nlinarith [Real.pi_pos]

theorem cos_inverse_bound (η:ℝ) (hη:0<η) : ∃ K:ℝ, 0<K ∧ ∀ z:ℂ,
    1+η≤z.re → z.re≤2-η →
    ‖(Complex.cos ((Real.pi:ℂ)*z/2))⁻¹‖≤K*Real.exp (-(Real.pi/2)*|z.im|) := by
  have hc : ContinuousOn (fun u:ℝ=>(Real.cos (Real.pi*u/2))⁻¹) (Icc (1+η) (2-η)) := by
    intro u hu
    exact ((by fun_prop : ContinuousAt (fun v:ℝ=>Real.cos (Real.pi*v/2)) u).inv₀
      (real_cos_ne hη hu.1 hu.2)).continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let L : ℝ := max 1 M
  have hL : 0<L := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨2*L,by positivity,?_⟩
  intro z hz0 hz1
  let v : ℂ := (Real.pi:ℂ)*z/2
  have vre : v.re=Real.pi*z.re/2 := by simp [v,Complex.mul_re]
  have vim : |v.im|=Real.pi/2*|z.im| := by simp [v,Complex.mul_im,abs_div,abs_mul,abs_of_pos Real.pi_pos]; ring
  have hrpos : 0 < |Real.cos v.re| := abs_pos.mpr (by rw [vre]; exact real_cos_ne hη hz0 hz1)
  have hri : |Real.cos v.re|⁻¹≤L := by
    have hh:=hM z.re ⟨hz0,hz1⟩
    rw [Real.norm_eq_abs,abs_inv] at hh
    rw [vre]
    exact hh.trans (le_max_right _ _)
  have hlo := cos_norm_lower v
  have hnorm : 0<‖Complex.cos v‖ := lt_of_lt_of_le (by positivity) hlo
  change ‖(Complex.cos v)⁻¹‖≤_
  rw [norm_inv,inv_eq_one_div,div_le_iff₀ hnorm]
  have hprod : 1≤|Real.cos v.re| *L := by
    have hh:=mul_le_mul_of_nonneg_left hri hrpos.le
    rw [mul_inv_cancel₀ hrpos.ne'] at hh
    exact hh
  have he : Real.exp |v.im| *Real.exp (-(Real.pi/2)*|z.im|)=1 := by
    rw [vim,← Real.exp_add]
    convert Real.exp_zero using 2 <;> ring
  have hh:=mul_le_mul_of_nonneg_left hlo (show 0≤2*L*Real.exp (-(Real.pi/2)*|z.im|) by positivity)
  have hid : 2*L*Real.exp (-(Real.pi/2)*|z.im|)*(|Real.cos v.re| *Real.exp |v.im|/2)=|Real.cos v.re| *L := by
    calc
      _ = |Real.cos v.re| *L*(Real.exp |v.im| *Real.exp (-(Real.pi/2)*|z.im|)) := by ring
      _ = _ := by rw [he,mul_one]
  rw [hid] at hh
  nlinarith

end
end GouCosineBounds
